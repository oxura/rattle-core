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
        } else if (kind >= 26 && kind <= 31) {
            unsigned x = key & 65535, y = key >> 16, w = arg & 65535, h = arg >> 16;
            if (!w || !h || x + w > width || y + h > size) return 0;
            if (kind == 29) {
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

static int exercise(void) {
    unsigned phone = (100 << 16) | 327, large = (200 << 16) | 272;
    CHECK(send_event(OPEN, phone, 0) && layout(327, 80, 0, 0));
    unsigned last = token_for(96);
    CHECK(last && send_event(TOGGLE, last, 1) >> 60 == 1 && layout(327, 80, 1, 96));
    CHECK(!send_event(TOGGLE, last, 0));
    CHECK(send_event(SAVE, 0, 0) == 100 && session[99] == 1);
    CHECK(send_event(OPEN, large, frame) && layout(272, 200, 1, 0));
    last = token_for(96);
    CHECK(send_event(TOGGLE, token_for(1), 1) && layout(272, 200, 1, 1));
    CHECK(send_event(TOGGLE, last, 0) && layout(272, 200, 0, 96));
    CHECK(send_event(SAVE, 0, 0) && session[4] == 1 && !session[99]);
    session[99] = 3;
    CHECK(send_event(OPEN, phone, frame) >> 32 == UINT32_MAX && layout(327, 80, 0, 0));
    return 0;
}
