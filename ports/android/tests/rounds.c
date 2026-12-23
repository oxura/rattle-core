// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

static int layout(unsigned width, unsigned height, unsigned done, unsigned changed) {
    unsigned tiles = 0, active = 0, labels = 0, size = 0;
    for (unsigned i = 0; i < frame && session[i]; ) {
        if (i + 11 > frame) return 0;
        unsigned kind = session[i] & 127, key = word(session+i+1), arg = word(session+i+5);
        unsigned n = session[i+9] + 256 * session[i+10];
        if (i + 11 + n > frame) return 0;
        if (kind == 24) {
            tiles++;
            if ((changed ? changed : tiles) != key || !arg) return 0;
            active += session[i] >> 7;
        } else if (kind == 25) {
            size = arg;
            if (key != width || (tiles && size != height)) return 0;
        } else if (kind == 32) {
            if (n != 12 || !word(session+i+19)) return 0;
        } else if ((kind >= 26 && kind <= 31) || (kind >= 36 && kind <= 38)) {
            unsigned x = key & 65535, y = key >> 16, w = arg & 65535, h = arg >> 16;
            if (!w || !h || x + w > width || y + h > size) return 0;
            if (kind == 29 && tiles) {
                if (n == 4 && !memcmp(session+i+11, "Done", 4)) labels++;
                else if (n != 5 || memcmp(session+i+11, "Check", 5)) return 0;
                if (height == 80 && (x != width - 68 || y != 0)) return 0;
                if (height == 200 && (x != 0 || y != 136)) return 0;
            }
        }
        i += 11 + n;
    }
    return tiles == (changed ? 1 : 96) && active == done && labels == done;
}

static uint64_t touch(unsigned action, int x, int y, unsigned time) {
    memcpy(session, &x, 4);
    memcpy(session+4, &y, 4);
    return rattle_entry(session, action, time, 8);
}

static int exercise(void) {
    unsigned phone = (100 << 16) | 327, large = (200 << 16) | 272;
    CHECK(send_event(OPEN, phone, 0) && layout(327, 80, 0, 0));
    unsigned last = token_for(96);
    CHECK(last && send_event(TOGGLE, last, 1) >> 60 == 1 && layout(327, 80, 1, 96));
    CHECK(!send_event(TOGGLE, last, 0));
    CHECK(send_event(SAVE, 0, 0) == 101 && session[99] == 1 && !session[100]);
    CHECK(send_event(OPEN, large, frame) && layout(272, 200, 1, 0));
    last = token_for(96);
    CHECK(send_event(TOGGLE, token_for(1), 1) && layout(272, 200, 1, 1));
    CHECK(send_event(TOGGLE, last, 0) && layout(272, 200, 0, 96));
    CHECK(send_event(SAVE, 0, 0) && session[4] == 1 && !session[99]);
    session[99] = 3;
    CHECK(send_event(OPEN, phone, frame) >> 32 == UINT32_MAX && layout(327, 80, 0, 0));
    unsigned review = token_for(1001);
    CHECK(send_event(TOGGLE, token_for(1), 1));
    CHECK(send_event(PRESS, review, 0) && !token_for(1) && token_for(2));
    CHECK(send_event(SAVE, 0, 0) == 101 && session[100] == 1);
    CHECK(send_event(OPEN, phone, frame) && !token_for(1) && token_for(2));
    CHECK(send_event(PRESS, token_for(1001), 0) && layout(327, 80, 1, 0));
    CHECK(send_event(SAVE, 0, 0) && send_event(OPEN, phone, 100) >> 32 == 0 && layout(327, 80, 1, 0));
    CHECK(!touch(10, 200, 300, 1) && touch(12, 201, 294, 12) >> 32 == 3);
    CHECK(!touch(10, 200, 300, 20) && touch(11, 201, 250, 35) == (1ULL << 32 | 50));
    uint64_t fling = touch(12, 201, 240, 40);
    CHECK(fling >> 32 == 2 && (int)fling > 0);
    CHECK(!touch(10, 5, 300, 60) && touch(11, 100, 300, 77) >> 32 == 5);
    CHECK(touch(12, 200, 302, 90) >> 32 == 4);
    CHECK(!touch(10, 25, 20, 111) && !touch(13, 0, 0, 120) && !touch(12, 25, 20, 121));
    // Recognize physical left even without an intervening MOVE. It means
    // Back on RTL pages; only the host knows the current layout and route.
    CHECK(!touch(10, 100, 80, 150) && touch(12, 25, 81, 180) >> 32 == 6);
    CHECK(!touch(10, 100, 80, 190) && !touch(12, 37, 81, 210));
    return 0;
}
