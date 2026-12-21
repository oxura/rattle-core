// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

enum { PHONE = (100 << 16) | 327 };

static int pass(int open, unsigned ms) {
    // The action follows the requested state, not a later animation callback.
    if (!memmem(session, frame, open ? "Fold pass" : "Open pass", 9)) return 0;
    for (unsigned i = 0; i + 44 <= frame && session[i]; ) {
        const uint8_t *p = session + i;
        if (*p == 53) {
            // The paint box changes, but the passive slot (and hence the
            // button's hit region below it) must stay full size.
            return word(p+1) == (open ? 0 : (81 | 40 << 16)) &&
                word(p+5) == (open ? (327 | 160 << 16) : (246 | 120 << 16)) &&
                p[11] == 54 && word(p+12) == (open ? (100 | 255 << 16) : (90 | 220 << 16)) &&
                word(p+16) == ms && p[22] == 23 && word(p+23) == 3 && !word(p+27) &&
                p[33] == 25 && word(p+34) == 327 && word(p+38) == 160;
        }
        i += 11 + p[9] + 256 * p[10];
    }
    return 0;
}

static int exercise(void) {
    CHECK(send_event(OPEN, PHONE, 0) && pass(0, 420));
    unsigned first = token_for(4), toggle = token_for(5);
    CHECK(first && toggle && send_event(PRESS, first, 0) >> 60 == 1 && pass(1, 420));
    unsigned fold = token_for(4);
    CHECK(fold && !send_event(PRESS, first, 0));
    CHECK(send_event(PRESS, fold, 0) >> 60 == 1 && pass(0, 420));
    CHECK(send_event(TOGGLE, toggle, 0) && pass(0, 0));
    CHECK(send_event(PRESS, token_for(4), 0) >> 60 == 1 && pass(1, 0));
    CHECK(send_event(SAVE, 0, 0) && send_event(OPEN, PHONE, frame) && pass(1, 0));
    CHECK(send_event(TOGGLE, token_for(5), 1) && pass(1, 420));
    return 0;
}
