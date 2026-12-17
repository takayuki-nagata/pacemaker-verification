/*
 * SPDX-License-Identifier: GPL-2.0-or-later
 *
 * Oracle harness for score arithmetic: calls Pacemaker's own functions from libcrmcommon
 * and prints the answers in the format of pcmk-model ({"ok": ...} per line).
 *
 * One request per line on standard input; strings are hex-encoded so that any byte can be
 * passed, and "null" stands for a NULL pointer:
 *
 *   add <a> <b>                                  pcmk__add_scores(a, b)
 *   readable <score>                             pcmk_readable_score(score)
 *   char2score <hex|null> <red> <yellow> <green> char2score(s)
 *   parse <hex|null> <default> <red> <yellow> <green>
 *                                                pcmk_parse_score(s, &score, default)
 *
 * <red> <yellow> <green> set the globals pcmk__score_red, _yellow and _green first.
 * The difftest driver (difftest/) translates pcmk-model's JSON requests into these lines.
 */

#include "harness.h"

#include <crm/common/scores.h>  // pcmk_parse_score(), pcmk_readable_score(), char2score()

#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// Internal API of libcrmcommon (include/crm/common/scores_internal.h, lib/common/scores.c);
// exported by the library but not installed as a header.
extern int pcmk__add_scores(int score1, int score2);
extern int pcmk__score_red;
extern int pcmk__score_yellow;
extern int pcmk__score_green;

static int
parse_health(void)
{
    int r, y, g;

    if ((harness_parse_int(strtok(NULL, " "), &r) != 0)
        || (harness_parse_int(strtok(NULL, " "), &y) != 0)
        || (harness_parse_int(strtok(NULL, " "), &g) != 0)) {
        return -1;
    }
    pcmk__score_red = r;
    pcmk__score_yellow = y;
    pcmk__score_green = g;
    return 0;
}

static int
no_more_tokens(void)
{
    return strtok(NULL, " ") == NULL;
}

static void
handle(char *req)
{
    const char *op = strtok(req, " ");

    if (op == NULL) {
        harness_reply_error("empty request");

    } else if (strcmp(op, "add") == 0) {
        int a, b;

        if ((harness_parse_int(strtok(NULL, " "), &a) != 0)
            || (harness_parse_int(strtok(NULL, " "), &b) != 0) || !no_more_tokens()) {
            harness_reply_error("usage: add <a> <b>");
            return;
        }
        printf("{\"ok\":%d}\n", pcmk__add_scores(a, b));

    } else if (strcmp(op, "readable") == 0) {
        int s;

        if ((harness_parse_int(strtok(NULL, " "), &s) != 0) || !no_more_tokens()) {
            harness_reply_error("usage: readable <score>");
            return;
        }
        // The result is INFINITY, -INFINITY or a decimal integer: nothing to escape.
        printf("{\"ok\":\"%s\"}\n", pcmk_readable_score(s));

    } else if (strcmp(op, "char2score") == 0) {
        const char *s;

        if ((harness_parse_str(strtok(NULL, " "), &s) != 0) || (parse_health() != 0)
            || !no_more_tokens()) {
            harness_reply_error("usage: char2score <hex|null> <red> <yellow> <green>");
            return;
        }
        printf("{\"ok\":%d}\n", char2score(s));

    } else if (strcmp(op, "parse") == 0) {
        const char *s;
        int def, score = 0, rc;

        if ((harness_parse_str(strtok(NULL, " "), &s) != 0)
            || (harness_parse_int(strtok(NULL, " "), &def) != 0)
            || (parse_health() != 0) || !no_more_tokens()) {
            harness_reply_error("usage: parse <hex|null> <default> <red> <yellow> <green>");
            return;
        }
        rc = pcmk_parse_score(s, &score, def);
        if (rc == 0) {
            printf("{\"ok\":{\"rc\":\"ok\",\"score\":%d}}\n", score);
        } else if (rc == EINVAL) {
            printf("{\"ok\":{\"rc\":\"einval\",\"score\":%d}}\n", score);
        } else {
            printf("{\"ok\":{\"rc\":\"%d\",\"score\":%d}}\n", rc, score);
        }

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
