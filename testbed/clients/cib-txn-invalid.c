/*
 * SPDX-License-Identifier: GPL-2.0-or-later
 *
 * A CIB client for the test bed that opens a transaction, queues one modifying request
 * whose result is schema-invalid, and commits it, to reproduce finding F-0015.
 *
 * cibadmin has no transaction interface, so this small program uses libcib's transaction
 * API (init_transaction / end_transaction) directly, the same calls crm_node uses to purge
 * a node atomically (tools/crm_node.c). The queued request creates a <primitive> in the
 * configuration's resources section with no class or type: the intermediate CIB then fails
 * schema validation when the commit applies it. On Pacemaker 2.1.11 that aborts
 * pacemaker-based on every node (see findings/F-0015.md); here the program only issues the
 * request and reports what each call returned, so that the run's external checks (crash,
 * bad-news) can observe the aborts. It exits 0 once it has committed (whatever the commit
 * returned, including the communication error from a manager that died before replying),
 * and non-zero when it could not connect, open the transaction, or queue the request (so
 * that a run which did not set up the schema-invalid request is reported as failed, not as a
 * reproduction).
 */

#include <errno.h>
#include <stdio.h>

#include <crm/crm.h>
#include <crm/cib.h>
#include <crm/common/xml.h>
#include <crm/common/nvpair.h>
#include <crm/common/results.h>

// Internal API, exported by libcrmcommon but not installed as a header (as oracle/harness
// does): create an XML element.
extern xmlNode *pcmk__xe_create(xmlNode *parent, const char *name);

int
main(void)
{
    cib_t *cib = cib_new();
    xmlNode *bad = NULL;
    int rc = pcmk_ok;
    int commit_rc = pcmk_ok;

    if (cib == NULL) {
        fprintf(stderr, "cib-txn-invalid: cib_new() failed\n");
        return 1;
    }

    rc = cib->cmds->signon(cib, "cib-txn-invalid", cib_command);
    if (rc != pcmk_ok) {
        fprintf(stderr, "cib-txn-invalid: signon: %s\n", pcmk_strerror(rc));
        cib_delete(cib);
        return 1;
    }

    rc = cib->cmds->init_transaction(cib);
    if (rc != pcmk_ok) {
        fprintf(stderr, "cib-txn-invalid: init_transaction: %s\n", pcmk_strerror(rc));
        cib->cmds->signoff(cib);
        cib_delete(cib);
        return 1;
    }

    // A primitive with no class or type does not validate against the schema.
    bad = pcmk__xe_create(NULL, PCMK_XE_PRIMITIVE);
    crm_xml_add(bad, PCMK_XA_ID, "f0015-invalid");
    rc = cib->cmds->create(cib, PCMK_XE_RESOURCES, bad, cib_transaction);
    printf("cib-txn-invalid: queued create into transaction: rc=%d\n", rc);
    if (rc < 0) {
        fprintf(stderr, "cib-txn-invalid: could not queue the request: %s\n",
                pcmk_strerror(rc));
        free_xml(bad);
        cib->cmds->signoff(cib);
        cib_delete(cib);
        return 1;
    }

    // Commit. On 2.1.11 the schema-invalid intermediate CIB makes pacemaker-based abort,
    // so this call typically returns a communication error rather than the schema error.
    commit_rc = cib->cmds->end_transaction(cib, true, cib_sync_call);
    printf("cib-txn-invalid: end_transaction(commit): rc=%d (%s)\n",
           commit_rc, pcmk_strerror(commit_rc));

    free_xml(bad);
    cib->cmds->signoff(cib);
    cib_delete(cib);
    return 0;
}
