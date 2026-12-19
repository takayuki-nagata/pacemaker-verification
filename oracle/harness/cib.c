/*
 * SPDX-License-Identifier: GPL-2.0-or-later
 *
 * Oracle harness for the CIB versions: builds the XML and calls Pacemaker's own functions,
 * cib_process_replace() from libcib and xml_apply_patchset() from libcrmcommon, and prints
 * the answers in the format of pcmk-model ({"ok": ...} per line).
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
 * The answers: "ok", "old_data", "diff_resync", "einval", or the return code in decimal.
 * The difftest driver (difftest/cib.py) translates pcmk-model's JSON requests into these
 * lines.
 */

#include "harness.h"

#include <crm/common/results.h>     // pcmk_ok, pcmk_err_old_data, pcmk_err_diff_resync
#include <crm/common/xml.h>         // xml_apply_patchset(), free_xml()
#include <crm/common/nvpair.h>      // crm_xml_add(), crm_element_value_int()

#include <errno.h>
#include <stdio.h>
#include <string.h>

// Internal API, exported by the libraries but not installed as headers: libcrmcommon's
// pcmk__xe_create (include/crm/common/xml_internal.h, lib/common/xml.c) and libcib's
// cib_process_replace (include/crm/cib/internal.h, lib/cib/cib_ops.c).
extern xmlNode *pcmk__xe_create(xmlNode *parent, const char *name);
extern int cib_process_replace(const char *op, int options, const char *section,
                               xmlNode *req, xmlNode *input, xmlNode *existing_cib,
                               xmlNode **result_cib, xmlNode **answer);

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

static void
print_rc(int rc)
{
    if (rc == pcmk_ok) {
        printf("{\"ok\":\"ok\"}\n");
    } else if (rc == -pcmk_err_old_data) {
        printf("{\"ok\":\"old_data\"}\n");
    } else if (rc == -pcmk_err_diff_resync) {
        printf("{\"ok\":\"diff_resync\"}\n");
    } else if (rc == -EINVAL) {
        printf("{\"ok\":\"einval\"}\n");
    } else {
        printf("{\"ok\":\"%d\"}\n", rc);
    }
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
