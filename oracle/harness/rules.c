/*
 * SPDX-License-Identifier: GPL-2.0-or-later
 *
 * Oracle harness for the conditions of rules on the date and time: calls Pacemaker's own functions
 * from libcrmcommon (lib/common/rules.c, lib/common/strings.c) and libpe_status (lib/pengine/utils.c)
 * and prints the answers in the format of pcmk-model ({"ok": ...} per line).
 *
 * One request per line on standard input. Texts are "null" or hex-encoded ("x<hex>"), <time> is as in
 * dates.h, and <time?> is "-" or "+ <time>":
 *
 *   date <clock> <now: time> <next: time?> <operation> <start> <end> <duration> <date_spec>
 *                                pcmk__evaluate_date_expression() on a node <clock> seconds ahead of
 *                                UTC; <duration> is "-" or "+" and 7 texts, <date_spec> "-" or "+"
 *                                and 11 texts, in the order of the arrays below
 *   range <text>                 pcmk__parse_ll_range(text)
 *   recheck <now: time> <next: time?> <recheck_by>
 *                                pe__update_recheck_time(), called as pe__unpack_dataset_nvpairs() does
 *
 * The difftest driver (difftest/rules.py) translates pcmk-model's JSON requests into these lines.
 */

#include "dates.h"

#include <crm/common/results.h>
#include <crm/common/scheduler.h>
#include <crm/pengine/status.h>

#include <libxml/tree.h>

// Internal functions, which the installed headers do not declare
extern int pcmk__evaluate_date_expression(const xmlNode *date_expression, const crm_time_t *now,
                                          crm_time_t *next_change);
extern int pcmk__parse_ll_range(const char *srcstring, long long *start, long long *end);
extern void pe__update_recheck_time(time_t recheck, pcmk_scheduler_t *scheduler, const char *reason);

static const char *const duration_attrs[] = {
    "years", "months", "weeks", "days", "hours", "minutes", "seconds", NULL
};
static const char *const date_spec_attrs[] = {
    "years", "months", "monthdays", "hours", "minutes", "seconds", "yeardays", "weekyears",
    "weeks", "weekdays", "moon", NULL
};

/* Read "-" (0) or "+" (1); -1 for anything else. */
static int
next_present(void)
{
    const char *tok = strtok(NULL, " ");

    if ((tok != NULL) && (strcmp(tok, "-") == 0)) {
        return 0;
    }
    return ((tok != NULL) && (strcmp(tok, "+") == 0))? 1 : -1;
}

/* Read a text and set the attribute to it, unless it is null. */
static int
next_attr(xmlNode *xml, const char *name)
{
    const char *value = NULL;

    if (harness_parse_str(strtok(NULL, " "), &value) != 0) {
        return -1;
    }
    if (value != NULL) {
        xmlSetProp(xml, (const xmlChar *) name, (const xmlChar *) value);
    }
    return 0;
}

/* Read an element that may not be there, and add it to parent. */
static int
next_element(xmlNode *parent, const char *name, const char *const *attrs)
{
    int present = next_present();
    xmlNode *xml = NULL;

    if (present <= 0) {
        return present;
    }
    xml = xmlNewChild(parent, NULL, (const xmlChar *) name, NULL);
    xmlSetProp(xml, (const xmlChar *) "id", (const xmlChar *) name);
    for (; *attrs != NULL; attrs++) {
        if (next_attr(xml, *attrs) != 0) {
            return -1;
        }
    }
    return 0;
}

static const char *
outcome(int rc)
{
    switch (rc) {
        case pcmk_rc_ok:            return "ok";
        case pcmk_rc_within_range:  return "within";
        case pcmk_rc_before_range:  return "before";
        case pcmk_rc_after_range:   return "after";
        case pcmk_rc_undetermined:  return "undetermined";
        default:                    return "another return code";
    }
}

static void
handle_date(xmlNode *xml)
{
    crm_time_t now, next;
    int clock, has_next;

    memset(&next, 0, sizeof(next));
    xmlSetProp(xml, (const xmlChar *) "id", (const xmlChar *) "expression");
    if ((next_int(&clock) != 0) || (next_time(&now) != 0) || ((has_next = next_present()) < 0)
        || (has_next && (next_time(&next) != 0))
        || (next_attr(xml, "operation") != 0) || (next_attr(xml, "start") != 0)
        || (next_attr(xml, "end") != 0) || (next_element(xml, "duration", duration_attrs) != 0)
        || (next_element(xml, "date_spec", date_spec_attrs) != 0) || !no_more_tokens()) {
        harness_reply_error("usage: date <clock> <now> <next> <operation> <start> <end> "
                            "<duration> <date_spec>");
        return;
    }
    set_clock(clock);
    printf("{\"ok\":{\"outcome\":\"%s\",\"next\":",
           outcome(pcmk__evaluate_date_expression(xml, &now, &next)));
    print_time(crm_time_is_defined(&next)? &next : NULL);
    puts("}}");
}

static void
handle_recheck(pcmk_scheduler_t *scheduler)
{
    crm_time_t now, next;
    int has_next, recheck_by;

    if ((next_time(&now) != 0) || ((has_next = next_present()) < 0)
        || (has_next && (next_time(&next) != 0)) || (next_int(&recheck_by) != 0)
        || !no_more_tokens()) {
        harness_reply_error("usage: recheck <now> <next> <recheck_by>");
        return;
    }
    scheduler->now = &now;
    scheduler->recheck_by = recheck_by;
    if (has_next) {
        pe__update_recheck_time((time_t) crm_time_get_seconds_since_epoch(&next), scheduler, "test");
    }
    printf("{\"ok\":%lld}\n", (long long) scheduler->recheck_by);
    scheduler->now = NULL;
}

static void
handle(char *req, pcmk_scheduler_t *scheduler)
{
    const char *op = strtok(req, " ");
    const char *text = NULL;

    if (op == NULL) {
        harness_reply_error("empty request");

    } else if (strcmp(op, "date") == 0) {
        xmlDoc *doc = xmlNewDoc((const xmlChar *) "1.0");
        xmlNode *xml = xmlNewDocNode(doc, NULL, (const xmlChar *) "date_expression", NULL);

        xmlDocSetRootElement(doc, xml);
        handle_date(xml);
        xmlFreeDoc(doc);

    } else if (strcmp(op, "range") == 0) {
        long long low, high;

        if ((harness_parse_str(strtok(NULL, " "), &text) != 0) || (text == NULL)
            || !no_more_tokens()) {
            harness_reply_error("usage: range <text>");
        } else if (pcmk__parse_ll_range(text, &low, &high) != pcmk_rc_ok) {
            puts("{\"ok\":null}");
        } else {
            printf("{\"ok\":{\"low\":%lld,\"high\":%lld}}\n", low, high);
        }

    } else if (strcmp(op, "recheck") == 0) {
        handle_recheck(scheduler);

    } else {
        harness_reply_error("unknown operation");
    }
}

int
main(int argc, char **argv)
{
    char *line = NULL;
    size_t cap = 0;
    ssize_t n;
    pcmk_scheduler_t *scheduler = NULL;

    harness_init(argc, argv);
    check_layout();
    scheduler = pe_new_working_set();
    if (scheduler == NULL) {
        fputs("rules: no scheduler data\n", stderr);
        return 1;
    }
    while ((n = harness_read_line(&line, &cap)) >= 0) {
        if (n == 0) {
            continue;
        }
        if (strlen(line) != (size_t) n) {
            harness_reply_error("NUL byte in request");
        } else {
            handle(line, scheduler);
        }
        fflush(stdout);
    }
    pe_free_working_set(scheduler);
    free(line);
    return 0;
}
