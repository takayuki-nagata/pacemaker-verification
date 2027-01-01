/*
 * SPDX-License-Identifier: GPL-2.0-or-later
 *
 * What the harnesses of dates and of rules share: a date/time as four numbers, "<year> <day of the
 * year> <seconds of the day> <offset>", and the time zone of the process.
 */

#ifndef PCMK_VERIF_HARNESS_DATES_H
#define PCMK_VERIF_HARNESS_DATES_H

#include "harness.h"

#include <crm/common/iso8601.h>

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
static inline void
set_clock(int clock)
{
    int s = abs(clock);
    char tz[32];

    snprintf(tz, sizeof(tz), "XXX%c%02d:%02d:%02d", (clock > 0)? '-' : '+',
             s / 3600, s / 60 % 60, s % 60);
    setenv("TZ", tz, 1);
    tzset();
}

static inline void
check_layout(void)
{
    crm_time_t *t = crm_time_new("2024-060 01:02:03 +01:00");
    crm_time_t *d = crm_time_parse_duration("P1Y2M3DT4S");

    if ((t == NULL) || (t->years != 2024) || (t->months != 0) || (t->days != 60)
        || (t->seconds != 3723) || (t->offset != 3600) || t->duration
        || (d == NULL) || (d->years != 1) || (d->months != 2) || (d->days != 3)
        || (d->seconds != 4) || (d->offset != 0) || !d->duration) {
        fputs("harness: crm_time_t is not laid out as the harness expects\n", stderr);
        exit(1);
    }
    crm_time_free(t);
    crm_time_free(d);
}

static inline int
next_int(int *out)
{
    return harness_parse_int(strtok(NULL, " "), out);
}

static inline int
next_time(crm_time_t *t)
{
    memset(t, 0, sizeof(*t));
    return ((next_int(&t->years) == 0) && (next_int(&t->days) == 0)
            && (next_int(&t->seconds) == 0) && (next_int(&t->offset) == 0))? 0 : -1;
}

static inline int
no_more_tokens(void)
{
    return strtok(NULL, " ") == NULL;
}

/* Print a date/time as JSON, null if there is none. */
static inline void
print_time(const crm_time_t *t)
{
    if (t == NULL) {
        fputs("null", stdout);
    } else {
        printf("{\"year\":%d,\"day\":%d,\"seconds\":%d,\"offset\":%d}",
               t->years, t->days, t->seconds, t->offset);
    }
}

#endif // PCMK_VERIF_HARNESS_DATES_H
