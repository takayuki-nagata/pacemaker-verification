/*
 * SPDX-License-Identifier: GPL-2.0-or-later
 *
 * A client for the test bed that keeps the local controller busy until it has used a given
 * number of seconds of processor time, so that a scenario can decide who wins an election:
 * the controllers compare their user time (lib/cluster/election.c:get_uptime), and the one
 * that has used more wins. It asks for the list of nodes over and over, which the controller
 * answers from its memory: nothing is sent to other nodes and nothing in the cluster changes.
 *
 * usage: controld-busy PID SECONDS LIMIT
 * PID is the controller's, whose user time is read from /proc. Exits 0 once that is at least
 * SECONDS, and 1 on an error or when LIMIT seconds have passed.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#include <crm/crm.h>
#include <crm/common/ipc.h>
#include <crm/common/ipc_controld.h>
#include <crm/common/results.h>

// The user time of process `pid` in seconds, or -1 when it cannot be read.
static double
user_time(const char *pid)
{
    char path[64];
    char line[1024];
    unsigned long ticks = 0;
    const char *rest = NULL;
    FILE *f = NULL;

    snprintf(path, sizeof(path), "/proc/%s/stat", pid);
    f = fopen(path, "r");
    if (f == NULL) {
        return -1;
    }
    if (fgets(line, sizeof(line), f) != NULL) {
        rest = strrchr(line, ')'); // the name, field 2, may have spaces
    }
    fclose(f);
    // Fields 3 to 13, then utime, field 14
    if ((rest == NULL)
        || (sscanf(rest + 1, " %*c %*s %*s %*s %*s %*s %*s %*s %*s %*s %*s %lu", &ticks) != 1)) {
        return -1;
    }
    return (double) ticks / (double) sysconf(_SC_CLK_TCK);
}

int
main(int argc, char **argv)
{
    pcmk_ipc_api_t *api = NULL;
    double target = 0;
    double used = 0;
    long requests = 0;
    time_t deadline = 0;
    int rc = pcmk_rc_ok;
    int status = 1;

    if (argc != 4) {
        fprintf(stderr, "usage: controld-busy PID SECONDS LIMIT\n");
        return 1;
    }
    target = atof(argv[2]);
    deadline = time(NULL) + atol(argv[3]);

    rc = pcmk_new_ipc_api(&api, pcmk_ipc_controld);
    if (rc == pcmk_rc_ok) {
        rc = pcmk_connect_ipc(api, pcmk_ipc_dispatch_sync);
    }
    if (rc != pcmk_rc_ok) {
        fprintf(stderr, "controld-busy: connecting: %s\n", pcmk_rc_str(rc));
        pcmk_free_ipc_api(api);
        return 1;
    }

    while (1) {
        used = user_time(argv[1]);
        if (used < 0) {
            fprintf(stderr, "controld-busy: cannot read the user time of process %s\n", argv[1]);
            break;
        }
        if (used >= target) {
            status = 0;
            break;
        }
        if (time(NULL) >= deadline) {
            fprintf(stderr, "controld-busy: time is up\n");
            break;
        }
        for (int i = 0; (i < 50) && (rc == pcmk_rc_ok); i++, requests++) {
            rc = pcmk_controld_api_list_nodes(api);
        }
        if (rc != pcmk_rc_ok) {
            fprintf(stderr, "controld-busy: request %ld: %s\n", requests, pcmk_rc_str(rc));
            break;
        }
    }
    printf("controld-busy: user time %.2f s after %ld requests\n", used, requests);
    pcmk_disconnect_ipc(api);
    pcmk_free_ipc_api(api);
    return status;
}
