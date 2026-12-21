// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

enum { PHONE = (100 << 16) | 327 };

static int label(const char *s) {
    for (uint32_t at = 0; at + 11 <= frame && session[at]; ) {
        unsigned n = session[at+9] + 256 * session[at+10];
        if (at + 11 + n > frame) return 0;
        if (session[at] == 39 && n == strlen(s)+8 && !memcmp(session+at+19, s, n-8)) return 1;
        at += 11 + n;
    }
    return 0;
}

static int exercise(void) {
    CHECK(send_event(OPEN, PHONE, 0) && label("Lake Bled") && label("Mount Fuji"));
    uint32_t search = token_for(2);
    CHECK(search && !send_event(PRESS, search, 0));
    memset(session, 'a', 65);
    CHECK(!send_event(SUBMIT, search, 65));
    session[0] = 0xff;
    CHECK(!send_event(SUBMIT, search, 1));
    CHECK(submit(search, "JaPaN") && !label("Lake Bled") && label("Mount Fuji"));
    uint32_t open = token_for(102);
    CHECK(open && !submit(search, "Italy"));
    CHECK(send_event(PRESS, open, 0) && label("Travel note"));
    uint32_t note = token_for(15), visit = token_for(16);
    enum { SAVED_PATCH = 5 };
    CHECK(note && submit(note, "Hike · 富士山") >> 58 == SAVED_PATCH && label("Hike · 富士山"));
    CHECK(!token_for(16) && !label("Travel note") && !submit(note, "stale"));
    CHECK(send_event(TOGGLE, visit, 1) >> 58 == SAVED_PATCH && !token_for(15));
    CHECK(send_event(SAVE, 0, 0) && send_event(OPEN, PHONE, frame) && label("Travel note"));
    CHECK(send_event(PRESS, token_for(10), 0) && label("JaPaN") && label("Visited"));
    CHECK(send_event(STORE, 0, 0) && send_event(OPEN, PHONE, frame) && !label("JaPaN") && label("Lake Bled"));
    CHECK(submit(token_for(2), "富士山") && label("Mount Fuji") && !label("Lake Bled"));
    CHECK(submit(token_for(2), "no results") && label("No matching places"));
    CHECK(send_event(PRESS, token_for(3), 0) && label("Dolomites"));
    CHECK(send_event(PRESS, token_for(102), 0) && label("Hike · 富士山"));
    CHECK(submit(token_for(15), "") && label("Add a note"));
    return 0;
}
