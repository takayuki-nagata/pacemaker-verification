/*
 * SPDX-License-Identifier: GPL-2.0-or-later
 *
 * Oracle harness for the placement of a single resource: has Pacemaker's scheduler (libpacemaker and
 * libpe_status) read a CIB and prints what it made of it, in the format of pcmk-model ({"ok": ...} per line).
 *
 * One request per line on standard input. Texts are "null" or hex-encoded ("x<hex>"), <time> is as in
 * dates.h, <cib> is the text of a CIB, and <rsc> the ID of a resource in it:
 *
 *   assign <clock> <now: time> <cib> <rsc> <active> <count> <unclean>...
 *                                pcmk__schedule_actions(): the node that the resource is assigned to, its
 *                                allowed nodes and the time of the next re-check. Before that, once the
 *                                status is read, the resource is made active on the node <active>, if
 *                                that is not null, and the nodes <unclean> are marked as unclean
 *   failcount <now: time> <cib> <rsc> <node>
 *                                pe_get_failcount() of the resource on the node
 *   meta <clock> <now: time> <cib> <rsc>
 *                                the meta-attributes of the resource as the scheduler has them
 *                                (get_meta_attributes()), and the time of the next re-check
 *
 * The state of a node is read from its node_state. Only what has no short way to say it in a CIB is set
 * directly: where the resource is active, by the function that the scheduler calls for it when it reads the
 * history (native_add_running()), and that a node is unclean.
 *
 * The difftest driver (difftest/placement.py) translates pcmk-model's JSON requests into these lines.
 */

#include "dates.h"

#include <crm/common/results.h>
#include <crm/common/scheduler.h>
#include <crm/common/util.h>
#include <crm/pengine/status.h>

#include <glib.h>
#include <libxml/parser.h>
#include <libxml/tree.h>

// Internal functions and values, which the installed headers do not declare
extern void pcmk__schedule_actions(xmlNode *cib, unsigned long long flags, pcmk_scheduler_t *scheduler);
extern void native_add_running(pcmk_resource_t *rsc, pcmk_node_t *node, pcmk_scheduler_t *scheduler,
                               gboolean failed);
extern int pe_get_failcount(const pcmk_node_t *node, pcmk_resource_t *rsc, time_t *last_failure,
                            uint32_t flags, const xmlNode *xml_op);
#define FC_EFFECTIVE (1 << 1)  // pcmk__fc_effective (include/crm/common/failcounts_internal.h)
#define FC_FILLERS (1 << 2)    // pcmk__fc_fillers

static const char *const discovery_names[] = { "always", "never", "exclusive" };

/* Read a text that may not be null. */
static const char *
next_text(void)
{
    const char *text = NULL;

    return (harness_parse_str(strtok(NULL, " "), &text) == 0)? text : NULL;
}

/* Read <now: time> <cib> <rsc> and have the scheduler read the CIB; NULL if the request is malformed or
 * there is no such resource. */
static pcmk_scheduler_t *
next_scheduler(pcmk_resource_t **rsc)
{
    crm_time_t now;
    const char *cib = NULL;
    const char *id = NULL;
    xmlDoc *doc = NULL;
    pcmk_scheduler_t *scheduler = NULL;

    if ((next_time(&now) != 0) || ((cib = next_text()) == NULL) || ((id = next_text()) == NULL)) {
        return NULL;
    }
    doc = xmlReadMemory(cib, (int) strlen(cib), NULL, NULL, XML_PARSE_NOERROR|XML_PARSE_NOWARNING);
    if (doc == NULL) {
        return NULL;
    }
    scheduler = pe_new_working_set();
    if (scheduler == NULL) {
        abort();
    }
    scheduler->input = xmlDocGetRootElement(doc);
    scheduler->now = crm_time_new_undefined();
    *scheduler->now = now;
    if (!cluster_status(scheduler) || ((*rsc = pe_find_resource(scheduler->resources, id)) == NULL)) {
        pe_free_working_set(scheduler);
        return NULL;
    }
    return scheduler;
}

static void
print_entry(const char *name, const pcmk_node_t *node, const char *separator)
{
    fputs(separator, stdout);
    harness_print_string(name);
    printf(":[%d,\"%s\"]", node->weight, discovery_names[node->rsc_discover_mode]);
}

static void
handle_assign(void)
{
    int clock, count;
    pcmk_resource_t *rsc = NULL;
    pcmk_scheduler_t *scheduler = NULL;
    const char *active = NULL;
    bool valid = (next_int(&clock) == 0);

    if (valid) {
        set_clock(clock);
        scheduler = next_scheduler(&rsc);
    }
    valid = (scheduler != NULL) && (harness_parse_str(strtok(NULL, " "), &active) == 0) && (next_int(&count) == 0);
    for (int i = 0; valid && (i < count); i++) {
        const char *name = next_text();
        pcmk_node_t *node = (name == NULL)? NULL : pcmk_find_node(scheduler, name);

        valid = (node != NULL);
        if (valid) {
            node->details->unclean = TRUE;
        }
    }
    if (valid && (active != NULL)) {
        pcmk_node_t *node = pcmk_find_node(scheduler, active);

        valid = (node != NULL);
        if (valid) {
            native_add_running(rsc, node, scheduler, FALSE);
            rsc->role = pcmk_role_started;
        }
    }
    if (!valid || !no_more_tokens()) {
        harness_reply_error("usage: assign <clock> <now> <cib> <rsc> <active> <count> <unclean>...");
    } else {
        GHashTableIter iter;
        gpointer node = NULL;
        const char *separator = "";

        pcmk__schedule_actions(scheduler->input, 0ULL, scheduler);
        fputs("{\"ok\":{\"node\":", stdout);
        if (rsc->allocated_to == NULL) {
            fputs("null", stdout);
        } else {
            harness_print_string(rsc->allocated_to->details->uname);
        }
        fputs(",\"scores\":{", stdout);
        g_hash_table_iter_init(&iter, rsc->allowed_nodes);
        while (g_hash_table_iter_next(&iter, NULL, &node)) {
            print_entry(((pcmk_node_t *) node)->details->uname, node, separator);
            separator = ",";
        }
        printf("},\"recheck\":%lld}}\n", (long long) scheduler->recheck_by);
    }
    pe_free_working_set(scheduler);
}

static void
handle_failcount(void)
{
    pcmk_resource_t *rsc = NULL;
    pcmk_scheduler_t *scheduler = next_scheduler(&rsc);
    const char *name = (scheduler == NULL)? NULL : next_text();
    pcmk_node_t *node = (name == NULL)? NULL : pcmk_find_node(scheduler, name);

    if ((node == NULL) || !no_more_tokens()) {
        harness_reply_error("usage: failcount <now> <cib> <rsc> <node>");
    } else {
        printf("{\"ok\":%d}\n", pe_get_failcount(node, rsc, NULL, FC_EFFECTIVE|FC_FILLERS, NULL));
    }
    pe_free_working_set(scheduler);
}

static void
handle_meta(void)
{
    int clock;
    pcmk_resource_t *rsc = NULL;
    pcmk_scheduler_t *scheduler = NULL;

    if (next_int(&clock) == 0) {
        set_clock(clock);
        scheduler = next_scheduler(&rsc);
    }
    if ((scheduler == NULL) || !no_more_tokens()) {
        harness_reply_error("usage: meta <clock> <now> <cib> <rsc>");
    } else {
        GHashTableIter iter;
        gpointer name = NULL;
        gpointer value = NULL;
        const char *separator = "";

        fputs("{\"ok\":{\"table\":{", stdout);
        g_hash_table_iter_init(&iter, rsc->meta);
        while (g_hash_table_iter_next(&iter, &name, &value)) {
            fputs(separator, stdout);
            harness_print_string(name);
            putchar(':');
            harness_print_string(value);
            separator = ",";
        }
        printf("},\"recheck\":%lld}}\n", (long long) scheduler->recheck_by);
    }
    pe_free_working_set(scheduler);
}

int
main(int argc, char **argv)
{
    char *line = NULL;
    size_t cap = 0;
    ssize_t n;

    harness_init(argc, argv);
    check_layout();
    while ((n = harness_read_line(&line, &cap)) >= 0) {
        const char *op = NULL;

        if (n == 0) {
            continue;
        }
        // A failed check of an earlier request turns this on (lib/common/results.c)
        crm_enable_stderr(FALSE);
        op = (strlen(line) == (size_t) n)? strtok(line, " ") : NULL;
        if (op == NULL) {
            harness_reply_error("NUL byte in request, or no operation");
        } else if (strcmp(op, "assign") == 0) {
            handle_assign();
        } else if (strcmp(op, "failcount") == 0) {
            handle_failcount();
        } else if (strcmp(op, "meta") == 0) {
            handle_meta();
        } else {
            harness_reply_error("unknown operation");
        }
        fflush(stdout);
    }
    free(line);
    return 0;
}
