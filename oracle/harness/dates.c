/*
 * SPDX-License-Identifier: GPL-2.0-or-later
 *
 * Oracle harness for dates and times: calls Pacemaker's own functions from libcrmcommon
 * (lib/common/iso8601.c) and prints the answers in the format of pcmk-model ({"ok": ...} per
 * line).
 *
 * One request per line on standard input. Texts are hex-encoded; <time> is "<year> <day of the
 * year> <seconds of the day> <offset>" and <duration> is "<years> <months> <days> <seconds>":
 *
 *   parse <clock> <hex>         crm_time_new(text), on a node <clock> seconds ahead of UTC
 *   duration <hex>              crm_time_parse_duration(text)
 *   add <unit> <n> <time>       crm_time_add_<unit>(time, n)
 *   plus <time> <duration>      crm_time_add(time, duration)
 *   minus <time> <duration>     crm_time_subtract(time, duration)
 *   compare <time> <time>       crm_time_compare(a, b)
 *   seconds <time>              crm_time_get_seconds_since_epoch(time)
 *   calendar <time>             crm_time_get_gregorian(time), crm_time_get_isoweek(time)
 *
 * The difftest driver (difftest/dates.py) translates pcmk-model's JSON requests into these lines.
 */

#include "harness.h"

#include <crm/common/iso8601.h>

#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* The members of Pacemaker's crm_time_t, which its headers keep opaque (lib/common/iso8601.c).
 * check_layout() compares this copy with what the library does. */
struct crm_time_s {
    int years;
    int months;
    int days;
    int seconds;
    int offset;
    bool duration;
};

/* Set the time zone of the process: <clock> seconds ahead of UTC, all year. POSIX counts the
 * other way. */
static void
set_clock(int clock)
{
    int s = abs(clock);
    char tz[32];

    snprintf(tz, sizeof(tz), "XXX%c%02d:%02d:%02d", (clock > 0)? '-' : '+',
             s / 3600, s / 60 % 60, s % 60);
    setenv("TZ", tz, 1);
    tzset();
}

static void
check_layout(void)
{
    crm_time_t *t = crm_time_new("2024-060 01:02:03 +01:00");
    crm_time_t *d = crm_time_parse_duration("P1Y2M3DT4S");

    if ((t == NULL) || (t->years != 2024) || (t->months != 0) || (t->days != 60)
        || (t->seconds != 3723) || (t->offset != 3600) || t->duration
        || (d == NULL) || (d->years != 1) || (d->months != 2) || (d->days != 3)
        || (d->seconds != 4) || (d->offset != 0) || !d->duration) {
        fputs("dates: crm_time_t is not laid out as this harness expects\n", stderr);
        exit(1);
    }
    crm_time_free(t);
    crm_time_free(d);
}

static int
next_int(int *out)
{
    return harness_parse_int(strtok(NULL, " "), out);
}

static int
next_time(crm_time_t *t)
{
    memset(t, 0, sizeof(*t));
    return ((next_int(&t->years) == 0) && (next_int(&t->days) == 0)
            && (next_int(&t->seconds) == 0) && (next_int(&t->offset) == 0))? 0 : -1;
}

static int
next_duration(crm_time_t *d)
{
    memset(d, 0, sizeof(*d));
    d->duration = true;
    return ((next_int(&d->years) == 0) && (next_int(&d->months) == 0)
            && (next_int(&d->days) == 0) && (next_int(&d->seconds) == 0))? 0 : -1;
}

static int
no_more_tokens(void)
{
    return strtok(NULL, " ") == NULL;
}

static void
reply_time(const crm_time_t *t)
{
    if (t == NULL) {
        puts("{\"ok\":null}");
    } else {
        printf("{\"ok\":{\"year\":%d,\"day\":%d,\"seconds\":%d,\"offset\":%d}}\n",
               t->years, t->days, t->seconds, t->offset);
    }
}

static void
handle_add(void)
{
    static const struct {
        const char *name;
        void (*add)(crm_time_t *, int);
    } units[] = {
        { "years", crm_time_add_years },
        { "months", crm_time_add_months },
        { "weeks", crm_time_add_weeks },
        { "days", crm_time_add_days },
        { "hours", crm_time_add_hours },
        { "minutes", crm_time_add_minutes },
        { "seconds", crm_time_add_seconds },
    };
    const char *unit = strtok(NULL, " ");
    crm_time_t t;
    int n;

    if ((unit != NULL) && (next_int(&n) == 0) && (next_time(&t) == 0) && no_more_tokens()) {
        for (size_t i = 0; i < sizeof(units) / sizeof(units[0]); i++) {
            if (strcmp(unit, units[i].name) == 0) {
                units[i].add(&t, n);
                reply_time(&t);
                return;
            }
        }
    }
    harness_reply_error("usage: add <unit> <n> <time>");
}

static void
handle(char *req)
{
    const char *op = strtok(req, " ");
    const char *text = NULL;
    crm_time_t a, b;
    crm_time_t *result = NULL;
    int clock;

    if (op == NULL) {
        harness_reply_error("empty request");

    } else if (strcmp(op, "parse") == 0) {
        if ((next_int(&clock) != 0) || (harness_parse_str(strtok(NULL, " "), &text) != 0)
            || (text == NULL) || !no_more_tokens()) {
            harness_reply_error("usage: parse <clock> <hex>");
            return;
        }
        set_clock(clock);
        result = crm_time_new(text);
        reply_time(result);

    } else if (strcmp(op, "duration") == 0) {
        if ((harness_parse_str(strtok(NULL, " "), &text) != 0) || (text == NULL)
            || !no_more_tokens()) {
            harness_reply_error("usage: duration <hex>");
            return;
        }
        result = crm_time_parse_duration(text);
        if (result == NULL) {
            puts("{\"ok\":null}");
        } else {
            printf("{\"ok\":{\"years\":%d,\"months\":%d,\"days\":%d,\"seconds\":%d}}\n",
                   result->years, result->months, result->days, result->seconds);
        }

    } else if (strcmp(op, "add") == 0) {
        handle_add();

    } else if ((strcmp(op, "plus") == 0) || (strcmp(op, "minus") == 0)) {
        bool plus = (op[0] == 'p');

        if ((next_time(&a) != 0) || (next_duration(&b) != 0) || !no_more_tokens()) {
            harness_reply_error("usage: plus|minus <time> <duration>");
            return;
        }
        result = plus? crm_time_add(&a, &b) : crm_time_subtract(&a, &b);
        reply_time(result);

    } else if (strcmp(op, "compare") == 0) {
        if ((next_time(&a) != 0) || (next_time(&b) != 0) || !no_more_tokens()) {
            harness_reply_error("usage: compare <time> <time>");
            return;
        }
        printf("{\"ok\":%d}\n", crm_time_compare(&a, &b));

    } else if (strcmp(op, "seconds") == 0) {
        if ((next_time(&a) != 0) || !no_more_tokens()) {
            harness_reply_error("usage: seconds <time>");
            return;
        }
        printf("{\"ok\":%lld}\n", crm_time_get_seconds_since_epoch(&a));

    } else if (strcmp(op, "calendar") == 0) {
        uint32_t y, m, d, wy, w, wd;

        if ((next_time(&a) != 0) || !no_more_tokens()) {
            harness_reply_error("usage: calendar <time>");
            return;
        }
        crm_time_get_gregorian(&a, &y, &m, &d);
        crm_time_get_isoweek(&a, &wy, &w, &wd);
        printf("{\"ok\":{\"month\":%" PRIu32 ",\"day\":%" PRIu32 ",\"week_year\":%" PRIu32
               ",\"week\":%" PRIu32 ",\"weekday\":%" PRIu32 "}}\n", m, d, wy, w, wd);

    } else {
        harness_reply_error("unknown operation");
    }
    crm_time_free(result);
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
