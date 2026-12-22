// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

enum { PHONE = (100 << 16) | 327, LARGE = (180 << 16) | 580, SLIDE = 14, RESTORE = 24 };
#define press(key) send_event(PRESS, token_for(key), 0)
#define label(text) memmem(session, frame, text, sizeof(text)-1)

static int exercise(void) {
    CHECK(send_event(OPEN, PHONE, 0) && label("Lake Bled"));
    CHECK(press(100) && press(9) && press(30) && label("Enter a trip name"));
    CHECK(submit(token_for(22), "  Lake circuit  ") && label("Lake circuit"));
    CHECK(submit(token_for(25), "Meet at 岸"));
    CHECK(send_event(SLIDE, token_for(28), 29) && label("Duration: 30 days"));
    CHECK(send_event(SAVE, 0, 0) && send_event(OPEN, LARGE, frame) && label("Meet at 岸"));
    CHECK(send_event(STORE, 0, 0) && send_event(OPEN, PHONE, frame) && !label("Lake circuit"));
    CHECK(press(41) && label("No trips planned yet"));
    CHECK(press(40) && press(100) && press(9));
    CHECK(submit(token_for(22), "Lake circuit") && submit(token_for(25), "Kayak at sunrise"));
    CHECK(send_event(TOGGLE, token_for(29), 1));
    unsigned save = token_for(30);
    CHECK(send_event(SLIDE, token_for(28), 0) && label("Duration: 1 day"));
    CHECK(send_event(PRESS, save, 0) >> 58 == 1 && label("Visited"));
    CHECK(press(200) && submit(token_for(22), "Discard me") && press(5) && !label("Discard me"));
    CHECK(press(5) && submit(token_for(2), "KAYAK") && label("Lake Bled") && !label("Dolomites"));
    CHECK(press(41) && label("Trips completed: 1") && press(200) && label("Kayak at sunrise"));
    CHECK(submit(token_for(22), "Lake tour") && press(30) && label("Lake tour"));
    CHECK(send_event(STORE, 0, 0) && send_event(OPEN, PHONE, frame) && press(41) && label("Lake tour"));
    CHECK(press(200) && press(31) && press(54) && label("Lake tour"));
    CHECK(press(31) && press(53) && label("No trips planned yet"));
    CHECK(press(40) && press(100));
    char title[65], memo[145];
    memset(title, 'T', 64); title[64] = 0;
    memset(memo, 'M', 144); memo[144] = 0;
    for (int i = 0; i < 256; i++) {
        title[0] = 'A' + i % 26;
        CHECK(press(9) && submit(token_for(22), title) && submit(token_for(25), memo) && press(30));
    }
    CHECK(!token_for(9) && label("Trip limit reached"));
    CHECK(press(13) && token_for(208) && !token_for(200));
    CHECK(press(208) && send_event(SAVE, 0, 0) && send_event(OPEN, PHONE, frame) && label("Delete trip"));
    CHECK(press(31) && press(53) && token_for(9));
    CHECK(send_event(STORE, 0, 0));
    unsigned n = frame;
    CHECK(word(session + 8) == 255 && n <= 65536);
    // Duplicate primary key in the second row. Hot restore must reject
    // the entire table rather than attaching a partial destination index.
    memcpy(session + 12 + 226, session + 12, 4);
    CHECK(send_event(CLOSE, 0, 0) && !send_event(RESTORE, PHONE, n));
    return 0;
}
