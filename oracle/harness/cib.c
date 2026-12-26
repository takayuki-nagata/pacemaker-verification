/*
 * SPDX-License-Identifier: GPL-2.0-or-later
 *
 * Oracle harness for the CIB: calls Pacemaker's own functions, cib_process_replace() and
 * cib_perform_op() from libcib and xml_apply_patchset() from libcrmcommon, and prints the
 * answers in the format of pcmk-model ({"ok": ...} per line).
 *
 * One request per line on standard input. A version V is three attribute values,
 * admin_epoch, epoch and num_updates, each hex-encoded or "null" for an absent attribute:
 *
 *   replace <V existing> <V replacement>
 *       cib_process_replace("cib_replace", 0, NULL, req, <cib replacement>,
 *                           <cib existing>, ...) with a request that has no digest
 *   patch <V current> <format hex|null> <in_cib 0|1> <removed 0|1> <V> <added 0|1> <V>
 *       xml_apply_patchset(<cib current>, <diff>, true) on a patchset without changes or
 *       digest. Where the format reads as 1 (as Pacemaker reads it: also when absent), the
 *       versions go on diff-removed and diff-added (or, with in_cib 1, on a cib child of
 *       each); for any other format, on source and target under version. An element whose flag is 0 is left out, and its V is
 *       ignored (give "null null null").
 *
 *   perform <cib> <n> <request>...
 *       a CIB manager with the CIB <cib> processes n requests, one after another, on the same
 *       document (cib_perform_op() as cib_process_command() of the daemon calls it, but always with
 *       cib_no_mtime, so that a change of the configuration does not record who made it, and when,
 *       which the model leaves out). A request is
 *           modify|delete|replace <flags> <section or XPath> <input>
 *       with the arguments (XML too) hex-encoded or "null", and flags of c (cib_can_create),
 *       m (cib_multiple), x (cib_xpath) or "-"; or
 *           commit <n> <request>...
 *       a transaction. What applies its requests is part of the daemon, not of a library: commit()
 *       below follows it, and is not Pacemaker's code.
 *
 * The answers: "ok", "old_data", "diff_resync", "einval", "enxio", or the return code in
 * decimal; of perform, a list with {"rc": <that>, "config": <whether the configuration changed,
 * null for a replacement>, "xml": <the CIB after the request>} for each request.
 * The difftest driver (difftest/cib.py) translates pcmk-model's JSON requests into these
 * lines.
 */

#include "harness.h"

#include <crm/cib/cib_types.h>      // cib_t, enum cib_call_options
#include <crm/common/results.h>     // pcmk_ok, pcmk_err_old_data, pcmk_err_diff_resync
#include <crm/common/xml.h>         // xml_apply_patchset(), free_xml()
#include <crm/common/nvpair.h>      // crm_xml_add(), crm_element_value_int()

#include <errno.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// Internal API, exported by the libraries but not installed as headers: libcrmcommon's
// pcmk__xe_create (include/crm/common/xml_internal.h, lib/common/xml.c) and libcib's
// cib_process_replace (include/crm/cib/internal.h, lib/cib/cib_ops.c).
extern xmlNode *pcmk__xe_create(xmlNode *parent, const char *name);
extern int cib_process_replace(const char *op, int options, const char *section,
                               xmlNode *req, xmlNode *input, xmlNode *existing_cib,
                               xmlNode **result_cib, xmlNode **answer);

// For requests on the content: the operations and what applies them (include/crm/cib/internal.h,
// lib/cib), and the parser of XML (include/crm/common/xml_io_internal.h, lib/common/xml_io.c).
typedef int (*cib__op_fn_t)(const char *, int, const char *, xmlNode *, xmlNode *, xmlNode *,
                            xmlNode **, xmlNode **);
extern int cib_process_modify(const char *op, int options, const char *section, xmlNode *req,
                              xmlNode *input, xmlNode *existing_cib, xmlNode **result_cib,
                              xmlNode **answer);
extern int cib_process_delete(const char *op, int options, const char *section, xmlNode *req,
                              xmlNode *input, xmlNode *existing_cib, xmlNode **result_cib,
                              xmlNode **answer);
extern int cib_perform_op(cib_t *cib, const char *op, uint32_t call_options, cib__op_fn_t fn,
                          bool is_query, const char *section, xmlNode *req, xmlNode *input,
                          bool manage_counters, bool *config_changed, xmlNode **current_cib,
                          xmlNode **result_cib, xmlNode **diff, xmlNode **output);
extern xmlNode *pcmk__xml_parse(const char *input);

struct version {
    const char *admin_epoch;
    const char *epoch;
    const char *num_updates;
};

static int
parse_version(struct version *v)
{
    return ((harness_parse_str(strtok(NULL, " "), &v->admin_epoch) != 0)
            || (harness_parse_str(strtok(NULL, " "), &v->epoch) != 0)
            || (harness_parse_str(strtok(NULL, " "), &v->num_updates) != 0)) ? -1 : 0;
}

static int
parse_flag(int *flag)
{
    return ((harness_parse_int(strtok(NULL, " "), flag) != 0)
            || ((*flag != 0) && (*flag != 1))) ? -1 : 0;
}

static int
no_more_tokens(void)
{
    return strtok(NULL, " ") == NULL;
}

// Set the version attributes that are present (crm_xml_add() skips a NULL value).
static void
set_version(xmlNode *node, const struct version *v)
{
    crm_xml_add(node, "admin_epoch", v->admin_epoch);
    crm_xml_add(node, "epoch", v->epoch);
    crm_xml_add(node, "num_updates", v->num_updates);
}

static xmlNode *
cib_element(const struct version *v)
{
    xmlNode *cib = pcmk__xe_create(NULL, "cib");

    set_version(cib, v);
    return cib;
}

static const char *
rc_name(int rc)
{
    static char number[16];

    if (rc == pcmk_ok) {
        return "ok";
    } else if (rc == -pcmk_err_old_data) {
        return "old_data";
    } else if (rc == -pcmk_err_diff_resync) {
        return "diff_resync";
    } else if (rc == -EINVAL) {
        return "einval";
    } else if (rc == -ENXIO) {
        return "enxio";
    }
    snprintf(number, sizeof(number), "%d", rc);
    return number;
}

static void
print_rc(int rc)
{
    printf("{\"ok\":\"%s\"}\n", rc_name(rc));
}

static void
do_replace(void)
{
    struct version existing, replacement;
    xmlNode *req, *input, *current, *result, *answer = NULL;
    int rc;

    if ((parse_version(&existing) != 0) || (parse_version(&replacement) != 0)
        || !no_more_tokens()) {
        harness_reply_error("usage: replace <V existing> <V replacement>");
        return;
    }
    req = pcmk__xe_create(NULL, "cib_command");
    input = cib_element(&replacement);
    current = cib_element(&existing);
    result = current;
    rc = cib_process_replace("cib_replace", 0, NULL, req, input, current, &result, &answer);
    if (result != current) {
        free_xml(result);
    }
    free_xml(answer);
    free_xml(current);
    free_xml(input);
    free_xml(req);
    print_rc(rc);
}

// The element the versions of one side go on: format 1 puts them on diff-removed or
// diff-added (or a cib child of it), any other format on source or target under version.
static void
add_side(xmlNode *diff, xmlNode **version, int format1, int in_cib, int added,
         const struct version *v)
{
    xmlNode *node;

    if (format1) {
        node = pcmk__xe_create(diff, added ? "diff-added" : "diff-removed");
        if (in_cib) {
            node = pcmk__xe_create(node, "cib");
        }
    } else {
        if (*version == NULL) {
            *version = pcmk__xe_create(diff, "version");
        }
        node = pcmk__xe_create(*version, added ? "target" : "source");
    }
    set_version(node, v);
}

static void
do_patch(void)
{
    struct version current, removed, added;
    const char *format;
    int in_cib, has_removed, has_added, format1, fmt, rc;
    xmlNode *cib, *diff, *version = NULL;

    if ((parse_version(&current) != 0)
        || (harness_parse_str(strtok(NULL, " "), &format) != 0)
        || (parse_flag(&in_cib) != 0)
        || (parse_flag(&has_removed) != 0) || (parse_version(&removed) != 0)
        || (parse_flag(&has_added) != 0) || (parse_version(&added) != 0)
        || !no_more_tokens()) {
        harness_reply_error("usage: patch <V current> <format hex|null> <in_cib 0|1>"
                            " <removed 0|1> <V> <added 0|1> <V>");
        return;
    }
    cib = cib_element(&current);
    diff = pcmk__xe_create(NULL, "diff");
    crm_xml_add(diff, "format", format);
    // Lay the versions out for the format Pacemaker reads (1 unless the attribute says
    // otherwise), so that the layout never decides the answer.
    fmt = 1;
    crm_element_value_int(diff, "format", &fmt);
    format1 = (fmt == 1);
    if (has_removed) {
        add_side(diff, &version, format1, in_cib, 0, &removed);
    }
    if (has_added) {
        add_side(diff, &version, format1, in_cib, 1, &added);
    }
    rc = xml_apply_patchset(cib, diff, true);
    free_xml(diff);
    free_xml(cib);
    print_rc(rc);
}

// A request on the content of a CIB: the arguments of cib_perform_op(), or, for a commit, the
// requests of its transaction.
struct request {
    const char *op;
    int options;
    const char *section;
    xmlNode *input;
    int n_subs;
    struct request *subs;
};

// The CIB in memory and the transaction being committed, as globals like those of the daemon
static xmlNode *the_cib = NULL;
static const struct request *committing = NULL;

static int perform(const struct request *r, bool *config_changed);

/* What cib_process_commit_transaction() makes of a transaction through
 * based_commit_transaction() (daemons/based/based_transaction.c), which no library has: every
 * request is applied to the working copy that cib_perform_op() made, in turn. */
static int
commit(const char *op, int options, const char *section, xmlNode *req, xmlNode *input,
       xmlNode *existing_cib, xmlNode **result_cib, xmlNode **answer)
{
    const struct request *transaction = committing;
    xmlNode *saved_cib = the_cib;
    int rc = pcmk_ok;

    (void) op, (void) options, (void) section, (void) req, (void) input;
    (void) existing_cib, (void) answer;
    the_cib = *result_cib;
    for (int i = 0; (i < transaction->n_subs) && (rc == pcmk_ok); i++) {
        bool ignored = false;

        rc = perform(&transaction->subs[i], &ignored);
    }
    *result_cib = the_cib;
    the_cib = saved_cib;
    return rc;
}

/* Process a request as cib_process_command() does (daemons/based/based_callbacks.c), without the
 * reply, the notifications and the write to disk (and with cib_no_mtime, see parse_requests()). */
static int
perform(const struct request *r, bool *config_changed)
{
    xmlNode *req = pcmk__xe_create(NULL, "cib_command");
    xmlNode *result = NULL, *diff = NULL, *output = NULL;
    cib__op_fn_t fn = commit;
    int rc;

    if (strcmp(r->op, "cib_modify") == 0) {
        fn = cib_process_modify;
    } else if (strcmp(r->op, "cib_delete") == 0) {
        fn = cib_process_delete;
    } else if (strcmp(r->op, "cib_replace") == 0) {
        fn = cib_process_replace;
    } else {
        committing = r;
    }
    rc = cib_perform_op(NULL, r->op, r->options, fn, false, r->section, req, r->input, true,
                        config_changed, &the_cib, &result, &diff, &output);
    if (result != the_cib) {
        if ((rc == pcmk_ok) && !(r->options & cib_transaction)) {
            free_xml(the_cib);
            the_cib = result;
        } else {
            free_xml(result);
        }
    }
    if (output != the_cib) {
        free_xml(output);
    }
    free_xml(diff);
    free_xml(req);
    return rc;
}

static void
free_requests(struct request *requests, int n)
{
    for (int i = 0; i < n; i++) {
        free_requests(requests[i].subs, requests[i].n_subs);
        free_xml(requests[i].input);
    }
    free(requests);
}

static int
parse_xml(xmlNode **xml)
{
    const char *text = NULL;

    if (harness_parse_str(strtok(NULL, " "), &text) != 0) {
        return -1;
    }
    *xml = (text == NULL) ? NULL : pcmk__xml_parse(text);
    return ((text != NULL) && (*xml == NULL)) ? -1 : 0;
}

// Parse <n> and n requests; returns -1 on a malformed one (*n and *out can be freed all the same).
static int
parse_requests(struct request **out, int *n, int in_transaction)
{
    int count = 0;

    *n = 0;
    *out = NULL;
    if ((harness_parse_int(strtok(NULL, " "), &count) != 0) || (count < 0) || (count > 1000)) {
        return -1;
    }
    *out = calloc((size_t) count + 1, sizeof(struct request));
    if (*out == NULL) {
        abort();
    }
    for (*n = 0; *n < count;) {
        struct request *r = &(*out)[(*n)++];
        const char *op = strtok(NULL, " ");
        const char *flags = NULL;

        // Without cib_no_mtime, a change of the configuration records who made it, and when
        r->options = cib_no_mtime | (in_transaction ? cib_transaction : 0);
        if (op == NULL) {
            return -1;
        }
        if (strcmp(op, "commit") == 0) {
            r->op = "cib_commit_transact";
            if (in_transaction || (parse_requests(&r->subs, &r->n_subs, 1) != 0)) {
                return -1;
            }
            continue;
        }
        if (strcmp(op, "modify") == 0) {
            r->op = "cib_modify";
        } else if (strcmp(op, "delete") == 0) {
            r->op = "cib_delete";
        } else if (strcmp(op, "replace") == 0) {
            r->op = "cib_replace";
        } else {
            return -1;
        }
        flags = strtok(NULL, " ");
        if (flags == NULL) {
            return -1;
        }
        for (; *flags != '\0'; flags++) {
            switch (*flags) {
                case '-': break;
                case 'c': r->options |= cib_can_create; break;
                case 'm': r->options |= cib_multiple; break;
                case 'x': r->options |= cib_xpath; break;
                default: return -1;
            }
        }
        if ((harness_parse_str(strtok(NULL, " "), &r->section) != 0)
            || (parse_xml(&r->input) != 0)) {
            return -1;
        }
    }
    return 0;
}

static void
do_perform(void)
{
    struct request *requests = NULL;
    int n = 0;

    if ((parse_xml(&the_cib) != 0) || (the_cib == NULL)
        || (parse_requests(&requests, &n, 0) != 0) || !no_more_tokens()) {
        harness_reply_error("usage: perform <cib> <n> <request>...");
    } else {
        fputs("{\"ok\":[", stdout);
        for (int i = 0; i < n; i++) {
            bool config = false;
            int rc = perform(&requests[i], &config);
            char *text = dump_xml_unformatted(the_cib);

            printf("%s{\"rc\":\"%s\",\"config\":%s,\"xml\":", (i == 0) ? "" : ",", rc_name(rc),
                   (strcmp(requests[i].op, "cib_replace") == 0) ? "null"
                   : config ? "true" : "false");
            harness_print_string(text);
            putchar('}');
            free(text);
        }
        fputs("]}\n", stdout);
    }
    free_requests(requests, n);
    free_xml(the_cib);
    the_cib = NULL;
}

static void
handle(char *req)
{
    const char *op = strtok(req, " ");

    if (op == NULL) {
        harness_reply_error("empty request");
    } else if (strcmp(op, "replace") == 0) {
        do_replace();
    } else if (strcmp(op, "patch") == 0) {
        do_patch();
    } else if (strcmp(op, "perform") == 0) {
        do_perform();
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

    harness_init(argc, argv);
    while ((n = harness_read_line(&line, &cap)) >= 0) {
        if (n == 0) {
            continue;
        }
        if (strlen(line) != (size_t) n) {
            harness_reply_error("NUL byte in request");
        } else {
            handle(line);
        }
        fflush(stdout);
    }
    free(line);
    return 0;
}
