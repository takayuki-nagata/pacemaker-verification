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

#define MAX_LINE (1 << 20)

static char line[MAX_LINE];
static char decoded[MAX_LINE / 2 + 1];

static void
reply_error(const char *msg)
{
    printf("{\"error\":\"harness: %s\"}\n", msg);
}

static int
parse_int(const char *tok, int *out)
{
    char *end = NULL;
    long long v;

    if (tok == NULL) {
        return -1;
    }
    errno = 0;
    v = strtoll(tok, &end, 10);
    if ((errno != 0) || (end == tok) || (*end != '\0') || (v < -2147483648LL)
        || (v > 2147483647LL)) {
        return -1;
    }
    *out = (int) v;
    return 0;
}

static int
hexval(char c)
{
    if ((c >= '0') && (c <= '9')) {
        return c - '0';
    }
    if ((c >= 'a') && (c <= 'f')) {
        return c - 'a' + 10;
    }
    return -1;
}

/* Decode "null" to NULL and "x<hex>" to the bytes; returns -1 on a malformed token. */
static int
parse_str(const char *tok, const char **out)
{
    size_t n, i;

    if (tok == NULL) {
        return -1;
    }
    if (strcmp(tok, "null") == 0) {
        *out = NULL;
        return 0;
    }
    if (tok[0] != 'x') {
        return -1;
    }
    tok++;
    n = strlen(tok);
    if ((n % 2) != 0) {
        return -1;
    }
    for (i = 0; i < n / 2; i++) {
        int hi = hexval(tok[2 * i]);
        int lo = hexval(tok[2 * i + 1]);

        if ((hi < 0) || (lo < 0) || ((hi == 0) && (lo == 0))) {
            return -1;  // malformed, or an embedded NUL the C string could not carry
        }
        decoded[i] = (char) ((hi << 4) | lo);
    }
    decoded[n / 2] = '\0';
    *out = decoded;
    return 0;
}

static int
parse_health(void)
{
    int r, y, g;

    if ((parse_int(strtok(NULL, " "), &r) != 0) || (parse_int(strtok(NULL, " "), &y) != 0)
        || (parse_int(strtok(NULL, " "), &g) != 0)) {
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
        reply_error("empty request");

    } else if (strcmp(op, "add") == 0) {
        int a, b;

        if ((parse_int(strtok(NULL, " "), &a) != 0) || (parse_int(strtok(NULL, " "), &b) != 0)
            || !no_more_tokens()) {
            reply_error("usage: add <a> <b>");
            return;
        }
        printf("{\"ok\":%d}\n", pcmk__add_scores(a, b));

    } else if (strcmp(op, "readable") == 0) {
        int s;

        if ((parse_int(strtok(NULL, " "), &s) != 0) || !no_more_tokens()) {
            reply_error("usage: readable <score>");
            return;
        }
        // The result is INFINITY, -INFINITY or a decimal integer: nothing to escape.
        printf("{\"ok\":\"%s\"}\n", pcmk_readable_score(s));

    } else if (strcmp(op, "char2score") == 0) {
        const char *s;

        if ((parse_str(strtok(NULL, " "), &s) != 0) || (parse_health() != 0)
            || !no_more_tokens()) {
            reply_error("usage: char2score <hex|null> <red> <yellow> <green>");
            return;
        }
        printf("{\"ok\":%d}\n", char2score(s));

    } else if (strcmp(op, "parse") == 0) {
        const char *s;
        int def, score = 0, rc;

        if ((parse_str(strtok(NULL, " "), &s) != 0) || (parse_int(strtok(NULL, " "), &def) != 0)
            || (parse_health() != 0) || !no_more_tokens()) {
            reply_error("usage: parse <hex|null> <default> <red> <yellow> <green>");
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
        reply_error("unknown operation");
    }
}

int
main(void)
{
    while (fgets(line, sizeof(line), stdin) != NULL) {
        size_t n = strlen(line);

        if ((n > 0) && (line[n - 1] == '\n')) {
            line[--n] = '\0';
        } else if (!feof(stdin)) {
            reply_error("line too long");
            return 1;
        }
        if (n == 0) {
            continue;
        }
        handle(line);
        fflush(stdout);
    }
    return 0;
}
