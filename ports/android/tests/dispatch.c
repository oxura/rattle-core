// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

enum { REQUEST = 16, WORK, COMPLETED, CAP = 32768 };
static _Alignas(16) uint8_t worker[2*CAP];

static int cell(unsigned x, unsigned y, unsigned width) {
    for (unsigned i = 0; i + 11 <= frame && session[i]; ) {
        if (session[i] == 39 && word(session+i+1) == (x | y<<16) &&
            word(session+i+5) == (width | 32<<16)) return 1;
        i += 11 + session[i+9] + 256 * session[i+10];
    }
    return 0;
}

static int exercise(void) {
    CHECK(send_event(OPEN, (100<<16)|291, 0) && cell(0, 44, 291));
    CHECK(send_event(OPEN, (100<<16)|292, 0) && cell(172, 0, 120));
    CHECK(send_event(OPEN, (100<<16)|327, 0) && cell(189, 0, 138));
    CHECK(!rattle_entry(worker, WORK, 1, CAP+1));
    for (unsigned id = 1; id <= 2; id++) {
        uint64_t reply = send_event(PRESS, token_for(3 + id), 0);
        CHECK(reply >> 32 == ((1u<<29) | id));
        unsigned toggle = token_for(7);
        CHECK(send_event(REQUEST, id, 0) && frame > 1 && frame <= CAP+1);
        unsigned len = frame-1;
        memcpy(worker, session, len);
        CHECK(send_event(TOGGLE, toggle, id == 1) >> 60 == 1);
        CHECK(rattle_entry(worker, WORK, id, len) == 5);
        CHECK(word(worker+CAP) == (id == 1 ? 2475 : 200));
        memcpy(session, worker+CAP, 4);
        CHECK(send_event(COMPLETED, id, 4));
        CHECK(id == 1 ? memmem(session, frame, "2475 matches", 12) : memmem(session, frame, "200 matches", 11));
    }
    return 0;
}
