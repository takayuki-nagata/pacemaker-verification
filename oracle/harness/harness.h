/*
 * SPDX-License-Identifier: GPL-2.0-or-later
 *
 * What every oracle harness shares: setting up Pacemaker's library so that nothing but the
 * answers reaches standard output, reading requests of any length, decoding the arguments,
 * and writing JSON strings.
 *
 * A harness reads one request per line on standard input and writes one JSON answer per
 * line on standard output, in the format of pcmk-model ({"ok": ...} or {"error": ...}).
 * Anything on standard error counts as a fault of the request (see difftest/driver.py), so
 * the library's logging is set up with every target off.
 *
 * Needs POSIX.1-2008 (getline, ssize_t) on top of C11: build.sh compiles with -D_GNU_SOURCE.
 */

#ifndef PCMK_VERIF_HARNESS_H
#define PCMK_VERIF_HARNESS_H

#include <crm/common/logging.h>  // crm_log_preinit(), crm_enable_stderr()

#include <errno.h>
#include <locale.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>

/* Set up the library: libqb logging with no target on (crm_log_preinit also initializes
 * the XML library and redirects GLib's messages into libqb), nothing on standard error, and
 * the C locale (crm_log_preinit takes the environment's when Pacemaker is built with NLS;
 * the model knows no locale). */
static inline void
harness_init(int argc, char **argv)
{
    crm_log_preinit(NULL, argc, argv);
    crm_enable_stderr(FALSE);
    setlocale(LC_ALL, "C");
}

/* Read the next line into *line (grown as needed, freed by the caller) without its '\n';
 * returns its length, or -1 at the end of the input. A line holding a NUL byte is a request
 * the harness cannot read as a C string: check strlen(*line) against the length. */
static inline ssize_t
harness_read_line(char **line, size_t *cap)
{
    ssize_t n = getline(line, cap, stdin);

    if ((n > 0) && ((*line)[n - 1] == '\n')) {
        (*line)[--n] = '\0';
    }
    return n;
}

/* Write s as a JSON string. Bytes from 0x80 up are copied as they are: the answer is valid
 * JSON only if s is valid UTF-8, and the driver reports any other answer as a fault. */
static inline void
harness_print_string(const char *s)
{
    putchar('"');
    for (const unsigned char *p = (const unsigned char *) s; *p != '\0'; p++) {
        switch (*p) {
            case '"':  fputs("\\\"", stdout); break;
            case '\\': fputs("\\\\", stdout); break;
            case '\b': fputs("\\b", stdout); break;
            case '\f': fputs("\\f", stdout); break;
            case '\n': fputs("\\n", stdout); break;
            case '\r': fputs("\\r", stdout); break;
            case '\t': fputs("\\t", stdout); break;
            default:
                if (*p < 0x20) {
                    printf("\\u%04x", *p);
                } else {
                    putchar(*p);
                }
        }
    }
    putchar('"');
}

/* Answer {"error":"harness: <msg>"}. */
static inline void
harness_reply_error(const char *msg)
{
    char *text = malloc(strlen("harness: ") + strlen(msg) + 1);

    if (text == NULL) {
        abort();
    }
    strcpy(text, "harness: ");
    strcat(text, msg);
    fputs("{\"error\":", stdout);
    harness_print_string(text);
    fputs("}\n", stdout);
    free(text);
}

/* Parse a decimal C int; returns -1 on a missing or malformed token or one out of range. */
static inline int
harness_parse_int(const char *tok, int *out)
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

static inline int
harness_hexval(char c)
{
    if ((c >= '0') && (c <= '9')) {
        return c - '0';
    }
    if ((c >= 'a') && (c <= 'f')) {
        return c - 'a' + 10;
    }
    return -1;
}

/* Decode a string argument: "null" to NULL, and "x<hex>" to its bytes, in place (the token
 * is overwritten). Returns -1 on a missing or malformed token, or one with an embedded NUL,
 * which a C string could not carry. */
static inline int
harness_parse_str(char *tok, const char **out)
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
    n = strlen(tok + 1);
    if ((n % 2) != 0) {
        return -1;
    }
    for (i = 0; i < n / 2; i++) {
        int hi = harness_hexval(tok[1 + 2 * i]);
        int lo = harness_hexval(tok[2 + 2 * i]);

        if ((hi < 0) || (lo < 0) || ((hi == 0) && (lo == 0))) {
            return -1;
        }
        tok[i] = (char) ((hi << 4) | lo);  // i < 1 + 2 * i: reads stay ahead of the write
    }
    tok[n / 2] = '\0';
    *out = tok;
    return 0;
}

#endif // PCMK_VERIF_HARNESS_H
