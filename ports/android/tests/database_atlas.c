// SPDX-License-Identifier: Apache-2.0
// Run via database.py: stdin/stdout connect the static model to SQLite.
#include "probe.h"

enum { PHONE = (100 << 16) | 327, TABLET = (120 << 16) | 580, DB_OPEN = 26, COMMAND = 27 };
#define press(key) send_event(PRESS, token_for(key), 0)
#define label(text) memmem(session, frame, text, sizeof(text) - 1)

static uint64_t complete(void) {
    uint32_t command = send_event(COMMAND, 0, 0);
    if (!(command & (1u << 30))) return 0;
    uint32_t token = command & 0xffffff, n = send_event(16, token, 0) - 1;
    if (n > 32768 || !fwrite(&n, sizeof n, 1, stdout) || fwrite(session, 1, n, stdout) != n) return 0;
    fflush(stdout);
    if (!fread(&n, sizeof n, 1, stdin) || n > 32768 || fread(session, 1, n, stdin) != n) return 0;
    return send_event(18, token, n);
}

static int exercise(void) {
    CHECK(send_event(OPEN, PHONE, 0) && send_event(DB_OPEN, 0, 0) && complete());
    CHECK(submit(token_for(2), "岸 SUNSET 50%_") && complete() && label("Lake Bled") && !label("Dolomites"));
    CHECK(press(3) && complete() && press(102) && complete() && label("08:15 UTC"));
    CHECK(press(5) && complete() && press(41) && complete());
    CHECK(label("Journey 10019") && label("Journey 10012") && !label("Journey 10011"));
    CHECK(press(13) && complete() && label("Journey 10011") && !label("Journey 10012"));
    CHECK(press(13) && complete() && label("Journey 10003"));
    CHECK(press(12) && complete() && label("Journey 10011") && press(208));
    CHECK(submit(token_for(22), "Revised title") && send_event(SAVE, 0, 0) && frame < 4096);
    CHECK(send_event(OPEN, TABLET, frame) && send_event(DB_OPEN, 0, 0) && complete() && label("Revised title"));
    CHECK(press(30) && complete() && label("Revised title") && !label("Journey 10011"));
    CHECK(press(208) && press(31) && press(53) && complete() && !label("Revised title") && label("Journey 10010"));
    CHECK(press(40) && complete() && press(100) && complete() && label("Journey 10014"));
    CHECK(press(9) && submit(token_for(22), "New itinerary") && press(30));
    // Save an in-flight insert, commit it, then restore the pre-ack state.
    // A stale writer must not create a second trip, even after process death.
    unsigned char pending[4096];
    CHECK(send_event(SAVE, 0, 0) && frame <= sizeof pending);
    uint32_t size = frame;
    memcpy(pending, session, size);
    CHECK(complete() && label("New itinerary"));
    memcpy(session, pending, size);
    CHECK(send_event(OPEN, PHONE, size) && send_event(DB_OPEN, 0, 0) && complete() && token_for(17));
    CHECK(press(17) && complete() && label("New itinerary") && press(200));
    CHECK(press(31) && press(53) && complete() && !label("New itinerary"));
    CHECK(press(5) && complete() && press(102) && complete() && label("08:15 UTC"));
    return 0;
}
