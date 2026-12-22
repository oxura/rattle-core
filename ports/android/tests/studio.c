// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

enum { SLIDE = 14, PATCH_SAVE = 5 };

static int layout(unsigned width, unsigned font) {
    CHECK(send_event(OPEN, (font << 16) | width, 0));
    unsigned w = width < 432 ? width : 432;
    unsigned layers = 0, title = 0;
    for (unsigned i = 0; i + 11 <= frame && session[i]; ) {
        unsigned op = session[i], len = session[i+9] + 256 * session[i+10];
        CHECK(i + 11 + len <= frame);
        if (op == 32 && len == 12 && word(session+i+11) == 0xff33224c) {
            unsigned size = word(session+i+5);
            CHECK(word(session+i+1) == (width - w) / 2);
            CHECK((size & 65535) == w && (size >> 16) == (w * 300 + 319) / 320);
            ++layers;
        }
        if (op == 39 && len == 20 && !memcmp(session+i+19, "Print studio", 12)) {
            unsigned sp = width * 100 >= 380 * font ? 36 : 29;
            CHECK(word(session+i+15) == 9 + (sp-8) * 3 + 2);
            ++title;
        }
        i += 11 + len;
    }
    CHECK(layers == 1 && title == 1);
    CHECK(token_for(10) && token_for(11) && token_for(12));
    CHECK(send_event(PRESS, token_for(11), 0));
    unsigned slide = token_for(7);
    CHECK(slide && send_event(SLIDE, slide, 2540) >> 58 == PATCH_SAVE);
    CHECK(memmem(session, frame, "25%", 3));
    CHECK(send_event(SLIDE, token_for(7), 10000) >> 58 == PATCH_SAVE);
    CHECK(memmem(session, frame, "100%", 4) && !memmem(session, frame, "Palette", 7));
    CHECK(!send_event(SLIDE, slide, 0));
    CHECK(send_event(STORE, 0, 0) && send_event(OPEN, (font << 16) | width, frame));
    CHECK(memmem(session, frame, "100%", 4));
    CHECK(send_event(PRESS, token_for(9), 0));
    CHECK(memmem(session, frame, "25%", 3));
    send_event(CLOSE, 0, 0);
    return 0;
}

static int exercise(void) {
    CHECK(!layout(320, 100));
    CHECK(!layout(379, 100));
    CHECK(!layout(380, 100));
    CHECK(!layout(287, 200));
    CHECK(!layout(751, 125));
    return 0;
}
