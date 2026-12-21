// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

enum { SLIDE = 14, PHONE = (100 << 16) | 327 };

static unsigned action(unsigned key) {
    for (unsigned i = 0; i + 11 <= frame && session[i]; ) {
        unsigned kind = session[i] & 127;
        if ((kind == 33 || kind == 34 || (kind >= 42 && kind <= 45)) && word(session+i+1) == key)
            return word(session+i+5);
        i += 11 + session[i+9] + 256 * session[i+10];
    }
    return 0;
}

static int text(const char *label) {
    for (unsigned i = 0; i + 11 <= frame && session[i]; ) {
        unsigned len = session[i+9] + 256 * session[i+10];
        if (i + 11 + len > frame) return 0;
        if (session[i] == 39 && len == strlen(label) + 8 && !memcmp(session+i+19, label, len-8)) return 1;
        i += 11 + len;
    }
    return 0;
}

static uint64_t press(unsigned key) { return send_event(PRESS, action(key), 0); }

static int exercise(void) {
    CHECK(send_event(CONFIG, 0, 0) == 3);
    CHECK(send_event(OPEN, PHONE, 0) && text("$0") && press(30) && press(41));
    CHECK(text("$50"));
    unsigned slider = action(72), open = action(41), record = action(74);
    CHECK(open && slider && record);
    CHECK(!send_event(PRESS, open, 0)); // valid token, behind the modal
    CHECK(!send_event(PRESS, slider, 0) && !send_event(SLIDE, slider, 240));
    CHECK(send_event(SLIDE, slider, 9) == 1ULL << 57); // unchanged, no new frame
    CHECK(send_event(SLIDE, slider, 0) >> 60 == 1 && text("$5"));
    // A slider update must not send the hidden page or invalidate Cancel.
    CHECK(action(72) && action(74) && !action(41) && !action(75) && !text("Recent deposits"));
    slider = action(72);
    CHECK(!send_event(PRESS, record, 0)); // superseded frame
    CHECK(send_event(SLIDE, slider, 238) && text("$1195"));
    CHECK(send_event(SAVE, 0, 0) && send_event(OPEN, 0x80c80110u, frame));
    CHECK(text("$1195") && action(75));
    CHECK(press(74) >> 58 == 1 && text("$1195") && !action(75));
    CHECK(press(41) && !action(72) && text("$5") && press(75));
    CHECK(press(41) && press(74) && text("Goal reached") && !action(41));
    CHECK(press(40) && action(30) && !action(31) && text("$1200"));
    CHECK(press(20) && !action(30) && action(31));
    CHECK(press(91) && press(62) && text("Undo deposit?"));
    unsigned settings = action(92), cancel = action(83);
    CHECK(!send_event(PRESS, settings, 0));
    CHECK(send_event(PRESS, cancel, 0) && press(62) && press(82));
    CHECK(text("$1195") && !text("$5") && press(92));
    CHECK(send_event(TOGGLE, action(50), 1) >> 58 == 1);
    CHECK(send_event(STORE, 0, 0) == 14 && word(session+10) == 1195);
    CHECK(send_event(OPEN, PHONE, frame) && text("Pocket") && text("Totals hidden") && !text("$1195"));
    CHECK(press(91) && !text("$1195") && press(62) && press(82) && text("No deposits yet"));
    CHECK(press(61) && press(31));
    for (int i = 0; i < 11; i++) CHECK(press(41) && press(74));
    CHECK(press(40) && press(91) && press(64) && action(63) && !action(62));
    CHECK(press(63) && action(62));
    CHECK(send_event(SAVE, 0, 0));
    session[frame-4] = 99;
    CHECK(send_event(OPEN, PHONE, frame) >> 32 == UINT32_MAX && text("$0"));
    CHECK(press(32) && press(41) && press(74) && send_event(STORE, 0, 0) == 14);
    session[9] = 3; // not a valid goal
    CHECK(send_event(OPEN, PHONE, frame) >> 32 == UINT32_MAX && text("$0"));
    return 0;
}
