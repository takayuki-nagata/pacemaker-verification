/*
 * SPDX-License-Identifier: GPL-2.0-or-later
 *
 * Oracle harness for rules and their conditions: calls Pacemaker's own functions
 * from libcrmcommon (lib/common/rules.c, lib/common/strings.c), libpe_status (lib/pengine/utils.c) and
 * libpe_rules (lib/pengine/rules.c) and prints the answers in the format of pcmk-model ({"ok": ...} per line).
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
 *   evaluate <clock> <next: time?> <input> <count> <condition>...
 *                                pcmk__evaluate_rules() for an element with the conditions, which are
 *                                rules. <input> is <now: time> <class> <provider> <type> <name>
 *                                <interval> <node> <params> <meta> <id> <submatches>: milliseconds,
 *                                three tables "<count> [<name> <value>]...", and "<count> [<start>
 *                                <end>]...". A <condition> is a letter and what is listed at
 *                                next_condition()
 *   blocks <clock> <next: time?> <input> <wanted> <first> <overwrite> <table> <count> <block>...
 *                                pe_eval_nvpairs() for an element with the blocks and a hash table that has the
 *                                values of <table>; <overwrite> is 0 or 1, and a <block> is what is listed at
 *                                next_block()
 *   submatches <text> <id> <submatches>
 *                                pcmk__replace_submatches(), <text> itself for NULL
 *   interval <text>              pcmk_parse_interval_spec(text)
 *   version <a> <b>              compare_version(a, b); null if it has not ended after COMPARE_US of
 *                                processor time
 *
 * The difftest driver (difftest/rules.py) translates pcmk-model's JSON requests into these lines.
 */

#include "dates.h"

#include <crm/common/results.h>
#include <crm/common/rules.h>
#include <crm/common/scheduler.h>
#include <crm/common/util.h>
#include <crm/pengine/rules.h>
#include <crm/pengine/status.h>

#include <glib.h>
#include <libxml/tree.h>

#include <regex.h>
#include <setjmp.h>
#include <signal.h>
#include <sys/time.h>

// Processor time after which a comparison of versions counts as one that never ends (microseconds)
#define COMPARE_US 20000

#define MAX_SUBMATCHES 16

// Internal functions, which the installed headers do not declare
extern int pcmk__evaluate_date_expression(const xmlNode *date_expression, const crm_time_t *now,
                                          crm_time_t *next_change);
extern int pcmk__evaluate_rules(xmlNode *xml, const pcmk_rule_input_t *rule_input,
                                crm_time_t *next_change);
extern char *pcmk__replace_submatches(const char *string, const char *match,
                                      const regmatch_t submatches[], int nmatches);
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

/* Read the attributes of an element, in the order of the array. */
static int
next_attrs(xmlNode *xml, const char *const *attrs)
{
    for (; *attrs != NULL; attrs++) {
        if (next_attr(xml, *attrs) != 0) {
            return -1;
        }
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
    return next_attrs(xml, attrs);
}

/* Read a date_expression's operation, start, end, duration and date_spec. */
static int
next_date_expression(xmlNode *xml)
{
    static const char *const attrs[] = { "operation", "start", "end", NULL };

    return ((next_attrs(xml, attrs) == 0) && (next_element(xml, "duration", duration_attrs) == 0)
            && (next_element(xml, "date_spec", date_spec_attrs) == 0))? 0 : -1;
}

/* Read a condition and add it to parent:
 *   R <boolean-op> <count> <condition>...
 *   A <attribute> <operation> <type> <value-source> <value>
 *   D <operation> <start> <end> <duration> <date_spec>
 *   S <class> <provider> <type>
 *   O <name> <interval>
 *   U <name of the element>
 */
static int
next_condition(xmlNode *parent)
{
    static const char *const expression[] = { "attribute", "operation", "type", "value-source", "value", NULL };
    static const char *const resource[] = { "class", "provider", "type", NULL };
    static const char *const operation[] = { "name", "interval", NULL };
    const char *kind = strtok(NULL, " ");
    const char *name = NULL;
    xmlNode *xml = NULL;
    int count;

    if ((kind == NULL) || (kind[0] == '\0') || (kind[1] != '\0')) {
        return -1;
    }
    switch (kind[0]) {
        case 'R': name = "rule"; break;
        case 'A': name = "expression"; break;
        case 'D': name = "date_expression"; break;
        case 'S': name = "rsc_expression"; break;
        case 'O': name = "op_expression"; break;
        case 'U':
            if ((harness_parse_str(strtok(NULL, " "), &name) != 0) || (name == NULL)) {
                return -1;
            }
            break;
        default:
            return -1;
    }
    xml = xmlNewChild(parent, NULL, (const xmlChar *) name, NULL);
    xmlSetProp(xml, (const xmlChar *) "id", (const xmlChar *) "condition");
    switch (kind[0]) {
        case 'R':
            if ((next_attr(xml, "boolean-op") != 0) || (next_int(&count) != 0)) {
                return -1;
            }
            for (int i = 0; i < count; i++) {
                if (next_condition(xml) != 0) {
                    return -1;
                }
            }
            return 0;
        case 'A': return next_attrs(xml, expression);
        case 'D': return next_date_expression(xml);
        case 'S': return next_attrs(xml, resource);
        case 'O': return next_attrs(xml, operation);
        default:  return 0;
    }
}

/* Read a table; NULL if it is malformed. */
static GHashTable *
next_table(void)
{
    GHashTable *table = g_hash_table_new_full(g_str_hash, g_str_equal, g_free, g_free);
    int count;

    if (next_int(&count) != 0) {
        g_hash_table_destroy(table);
        return NULL;
    }
    for (int i = 0; i < count; i++) {
        const char *name = NULL;
        const char *value = NULL;

        if ((harness_parse_str(strtok(NULL, " "), &name) != 0) || (name == NULL)
            || (harness_parse_str(strtok(NULL, " "), &value) != 0) || (value == NULL)) {
            g_hash_table_destroy(table);
            return NULL;
        }
        g_hash_table_replace(table, g_strdup(name), g_strdup(value));
    }
    return table;
}

static int
next_submatches(regmatch_t *submatches, int *count)
{
    if ((next_int(count) != 0) || (*count < 0) || (*count > MAX_SUBMATCHES)) {
        return -1;
    }
    for (int i = 0; i < *count; i++) {
        int start, end;

        if ((next_int(&start) != 0) || (next_int(&end) != 0)) {
            return -1;
        }
        submatches[i].rm_so = start;
        submatches[i].rm_eo = end;
    }
    return 0;
}

static int
next_milliseconds(guint *out)
{
    const char *tok = strtok(NULL, " ");
    char *end = NULL;
    unsigned long long v = (tok == NULL)? 0 : strtoull(tok, &end, 10);

    if ((tok == NULL) || (end == tok) || (*end != '\0') || (v > G_MAXUINT)) {
        return -1;
    }
    *out = (guint) v;
    return 0;
}

// What rules are evaluated with, and the time of the next change
typedef struct {
    int clock;
    crm_time_t next;
    crm_time_t now;
    regmatch_t submatches[MAX_SUBMATCHES];
    pcmk_rule_input_t input;
} situation_t;

/* Read <clock> <next: time?> <input>; clear_situation() has to be called in any case. */
static int
next_situation(situation_t *s)
{
    pcmk_rule_input_t *input = &s->input;
    int has_next;

    memset(s, 0, sizeof(*s));
    input->now = &s->now;
    input->rsc_id_submatches = s->submatches;
    return ((next_int(&s->clock) == 0) && ((has_next = next_present()) >= 0)
            && (!has_next || (next_time(&s->next) == 0)) && (next_time(&s->now) == 0)
            && (harness_parse_str(strtok(NULL, " "), &input->rsc_standard) == 0)
            && (harness_parse_str(strtok(NULL, " "), &input->rsc_provider) == 0)
            && (harness_parse_str(strtok(NULL, " "), &input->rsc_agent) == 0)
            && (harness_parse_str(strtok(NULL, " "), &input->op_name) == 0)
            && (next_milliseconds(&input->op_interval_ms) == 0)
            && ((input->node_attrs = next_table()) != NULL)
            && ((input->rsc_params = next_table()) != NULL)
            && ((input->rsc_meta = next_table()) != NULL)
            && (harness_parse_str(strtok(NULL, " "), &input->rsc_id) == 0)
            && (next_submatches(s->submatches, &input->rsc_id_nmatches) == 0))? 0 : -1;
}

static void
clear_situation(situation_t *s)
{
    g_clear_pointer(&s->input.node_attrs, g_hash_table_destroy);
    g_clear_pointer(&s->input.rsc_params, g_hash_table_destroy);
    g_clear_pointer(&s->input.rsc_meta, g_hash_table_destroy);
}

static void
handle_evaluate(xmlNode *parent)
{
    situation_t s;
    int count = 0;
    bool valid = (next_situation(&s) == 0) && (next_int(&count) == 0);

    for (int i = 0; valid && (i < count); i++) {
        valid = (next_condition(parent) == 0);
    }
    if (!valid || !no_more_tokens()) {
        harness_reply_error("usage: evaluate <clock> <next> <input> <count> <condition>...");
    } else {
        int rc;

        set_clock(s.clock);
        rc = pcmk__evaluate_rules(parent, &s.input, &s.next);
        printf("{\"ok\":{\"passes\":%s,\"next\":", (rc == pcmk_rc_ok)? "true" : "false");
        print_time(crm_time_is_defined(&s.next)? &s.next : NULL);
        puts("}}");
    }
    clear_situation(&s);
}

/* Read a block and add it to parent:
 *   <element> <id> <score> <count> <condition>... <count> [<name> <value>]...
 * The conditions are rules; a name and a value are an nvpair.
 */
static int
next_block(xmlNode *parent)
{
    static const char *const attrs[] = { "id", "score", NULL };
    static const char *const pair[] = { "name", "value", NULL };
    const char *name = NULL;
    xmlNode *xml = NULL;
    int count;

    if ((harness_parse_str(strtok(NULL, " "), &name) != 0) || (name == NULL)) {
        return -1;
    }
    xml = xmlNewChild(parent, NULL, (const xmlChar *) name, NULL);
    if ((next_attrs(xml, attrs) != 0) || (next_int(&count) != 0)) {
        return -1;
    }
    for (int i = 0; i < count; i++) {
        if (next_condition(xml) != 0) {
            return -1;
        }
    }
    if (next_int(&count) != 0) {
        return -1;
    }
    for (int i = 0; i < count; i++) {
        xmlNode *nvpair = xmlNewChild(xml, NULL, (const xmlChar *) "nvpair", NULL);

        xmlSetProp(nvpair, (const xmlChar *) "id", (const xmlChar *) "nvpair");
        if (next_attrs(nvpair, pair) != 0) {
            return -1;
        }
    }
    return 0;
}

static void
print_table(GHashTable *table)
{
    GHashTableIter iter;
    gpointer name = NULL;
    gpointer value = NULL;
    const char *separator = "";

    putchar('{');
    g_hash_table_iter_init(&iter, table);
    while (g_hash_table_iter_next(&iter, &name, &value)) {
        fputs(separator, stdout);
        harness_print_string(name);
        putchar(':');
        harness_print_string(value);
        separator = ",";
    }
    putchar('}');
}

static void
handle_blocks(xmlNode *parent)
{
    situation_t s;
    const char *wanted = NULL;
    const char *first = NULL;
    GHashTable *table = NULL;
    int overwrite = 0;
    int count = 0;
    bool valid = (next_situation(&s) == 0)
                 && (harness_parse_str(strtok(NULL, " "), &wanted) == 0)
                 && (harness_parse_str(strtok(NULL, " "), &first) == 0)
                 && (next_int(&overwrite) == 0) && ((table = next_table()) != NULL)
                 && (next_int(&count) == 0);

    for (int i = 0; valid && (i < count); i++) {
        valid = (next_block(parent) == 0);
    }
    if (!valid || !no_more_tokens()) {
        harness_reply_error("usage: blocks <clock> <next> <input> <wanted> <first> <overwrite> <table> <count> "
                            "<block>...");
    } else {
        pe_re_match_data_t matched = {
            .string = (char *) s.input.rsc_id,
            .nregs = s.input.rsc_id_nmatches,
            .pmatch = s.submatches,
        };
        pe_match_data_t match = {
            .re = &matched,
            .params = s.input.rsc_params,
            .meta = s.input.rsc_meta,
        };
        pe_rsc_eval_data_t resource = {
            .standard = s.input.rsc_standard,
            .provider = s.input.rsc_provider,
            .agent = s.input.rsc_agent,
        };
        pe_op_eval_data_t operation = {
            .op_name = s.input.op_name,
            .interval = s.input.op_interval_ms,
        };
        pe_rule_eval_data_t data = {
            .node_hash = s.input.node_attrs,
            .now = &s.now,
            .match_data = &match,
            .rsc_data = &resource,
            .op_data = &operation,
        };

        set_clock(s.clock);
        pe_eval_nvpairs(NULL, parent, wanted, &data, table, first, overwrite, &s.next);
        fputs("{\"ok\":{\"table\":", stdout);
        print_table(table);
        fputs(",\"next\":", stdout);
        print_time(crm_time_is_defined(&s.next)? &s.next : NULL);
        puts("}}");
    }
    g_clear_pointer(&table, g_hash_table_destroy);
    clear_situation(&s);
}

static void
handle_submatches(void)
{
    const char *text = NULL;
    const char *id = NULL;
    regmatch_t submatches[MAX_SUBMATCHES];
    int count;
    char *expanded = NULL;

    if ((harness_parse_str(strtok(NULL, " "), &text) != 0) || (text == NULL)
        || (harness_parse_str(strtok(NULL, " "), &id) != 0)
        || (next_submatches(submatches, &count) != 0) || !no_more_tokens()) {
        harness_reply_error("usage: submatches <text> <id> <submatches>");
        return;
    }
    expanded = pcmk__replace_submatches(text, id, submatches, count);
    fputs("{\"ok\":", stdout);
    harness_print_string((expanded == NULL)? text : expanded);
    puts("}");
    free(expanded);
}

static sigjmp_buf out_of_time;

static void
stop_comparing(int sig)
{
    (void) sig;
    siglongjmp(out_of_time, 1);
}

/* compare_version() holds nothing that leaving it in the middle would lose: it only reads the texts,
 * and logs once it has ended. */
static void
handle_version(void)
{
    static const struct itimerval off = { { 0, 0 }, { 0, 0 } };
    static const struct itimerval limit = { { 0, 0 }, { 0, COMPARE_US } };
    const char *a = NULL;
    const char *b = NULL;

    if ((harness_parse_str(strtok(NULL, " "), &a) != 0) || (a == NULL)
        || (harness_parse_str(strtok(NULL, " "), &b) != 0) || (b == NULL) || !no_more_tokens()) {
        harness_reply_error("usage: version <a> <b>");
        return;
    }
    if (sigsetjmp(out_of_time, 1) != 0) {
        puts("{\"ok\":null}");
        return;
    }
    signal(SIGVTALRM, stop_comparing);
    setitimer(ITIMER_VIRTUAL, &limit, NULL);
    {
        int order = compare_version(a, b);

        setitimer(ITIMER_VIRTUAL, &off, NULL);
        printf("{\"ok\":%d}\n", order);
    }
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
        || (next_date_expression(xml) != 0) || !no_more_tokens()) {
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

    } else if (strcmp(op, "evaluate") == 0) {
        xmlDoc *doc = xmlNewDoc((const xmlChar *) "1.0");
        xmlNode *xml = xmlNewDocNode(doc, NULL, (const xmlChar *) "rsc_location", NULL);

        xmlDocSetRootElement(doc, xml);
        handle_evaluate(xml);
        xmlFreeDoc(doc);

    } else if (strcmp(op, "blocks") == 0) {
        xmlDoc *doc = xmlNewDoc((const xmlChar *) "1.0");
        xmlNode *xml = xmlNewDocNode(doc, NULL, (const xmlChar *) "primitive", NULL);

        xmlDocSetRootElement(doc, xml);
        handle_blocks(xml);
        xmlFreeDoc(doc);

    } else if (strcmp(op, "submatches") == 0) {
        handle_submatches();

    } else if (strcmp(op, "interval") == 0) {
        guint ms = 0;

        if ((harness_parse_str(strtok(NULL, " "), &text) != 0) || !no_more_tokens()) {
            harness_reply_error("usage: interval <text>");
        } else if (pcmk_parse_interval_spec(text, &ms) != pcmk_rc_ok) {
            puts("{\"ok\":null}");
        } else {
            printf("{\"ok\":%u}\n", ms);
        }

    } else if (strcmp(op, "version") == 0) {
        handle_version();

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
