// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

static int layout(unsigned width, unsigned font, unsigned columns) {
    send_event(OPEN, (font << 16) | width, 0);
    unsigned cells = 0, key = 0;
    for (unsigned i = 0; i + 11 <= frame && session[i]; ) {
        unsigned op = session[i];
        if (op == 33) key = word(session + i + 1);
        if (op == 25 && key >= 10 && key < 16) {
            uint32_t box = word(session + i + 1);
            unsigned count = cells < 4 || columns != 4 ? columns : 2;
            CHECK(key == 10 + cells);
            CHECK((box >> 24) + 1 == count && (box & 65535) == width / count);
            CHECK(((box >> 16) & 255) == cells % count);
            CHECK(word(session + i + 5) == 2 * ((24 * font + 99) / 100) + 2 + 12);
            ++cells;
        }
        i += 11 + session[i+9] + 256 * session[i+10];
    }
    CHECK(cells == 6);
    uint32_t reset = token_for(30), hour = token_for(15);
    CHECK(reset && hour && send_event(PRESS, hour, 0));
    CHECK(send_event(SAVE, 0, 0) && word(session + 4) == 60);
    send_event(PRESS, reset, 0); // A token from before the reflow cannot change the selection.
    CHECK(send_event(SAVE, 0, 0) && word(session + 4) == 60);
    send_event(CLOSE, 0, 0);
    return 0;
}

static int exercise(void) {
    CHECK(layout(287, 100, 1) == 0);
    CHECK(layout(288, 100, 2) == 0);
    CHECK(layout(432, 100, 3) == 0);
    CHECK(layout(580, 100, 4) == 0);
    CHECK(layout(360, 150, 1) == 0);
    return 0;
}
