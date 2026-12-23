// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

#define SEES(text) (memmem(session, frame, text, sizeof(text)-1) != NULL)
#define TAP(id) send_event(PRESS, token_for(id), 0)
#define SLIDE(id, n) send_event(14, token_for(id), n)

static int exercise(void) {
    enum { PHONE = (100 << 16) | 363 };
    CHECK(send_event(OPEN, PHONE, 0) && SEES("164") && SEES("Sunday"));
    uint32_t stale = token_for(6);
    CHECK(SLIDE(4, 1) && SEES("Tuesday") && SEES("0 min"));
    uint32_t current = token_for(6);
    CHECK(!send_event(PRESS, stale, 0));
    CHECK(send_event(PRESS, current, 0) && SEES("169") && SEES("5 min"));
    CHECK(TAP(7) && SEES("Subtract 5 minutes"));
    uint32_t subtract = token_for(91);
    CHECK(!TAP(6)); // obscured action, even with a token from this frame
    CHECK(send_event(PRESS, subtract, 0) && SEES("164"));
    CHECK(TAP(8) && SEES("Select a day"));
    CHECK(TAP(81) && SEES("2 days"));
    CHECK(SLIDE(10, 1) && SEES("3 days"));
    CHECK(submit(token_for(13), "**Tempo**: _café_ / 𐐀") && SEES("**Tempo**"));
    CHECK(TAP(82) && SEES("December 2026"));
    CHECK(TAP(22) && SEES("January 2027"));
    CHECK(TAP(14) && SEES("07:10"));
    CHECK(SLIDE(102, 23) && SLIDE(104, 59) && SEES("23:59"));
    CHECK(TAP(106) && SEES("Start at 23:59"));
    CHECK(send_event(STORE, 0, 0) && send_event(OPEN, (160 << 16) | 278 | (1u<<30), frame));
    CHECK(TAP(81) && SEES("**Tempo**: _café_ / 𐐀"));
    CHECK(TAP(82) && SEES("Start at 23:59") && SEES("January 2027"));
    // Select the actual next/previous month on a restored plan. Inspect the
    // persisted date, not a label that might describe an invalid selection.
    const uint32_t dates[][3] = {{20240131,22,20240229}, {21000331,21,21000228}, {20000229,22,20000329}};
    for (unsigned i = 0; i < 3; ++i) {
        CHECK(send_event(STORE, 0, 0));
        memcpy(session + 4 + 7*4, dates[i], 4);
        CHECK(send_event(OPEN, PHONE, frame) && TAP(82) && TAP(dates[i][1]));
        CHECK(send_event(STORE, 0, 0) && word(session + 4 + 7*4) == dates[i][2]);
    }
    // Invalid date in the serialized model: recover instead of opening a
    // calendar with a nonexistent leap day.
    uint32_t bad = 21000229;
    memcpy(session + 4 + 7*4, &bad, 4);
    CHECK(send_event(OPEN, PHONE, frame) && TAP(82) && SEES("December 2026"));
    return 0;
}
