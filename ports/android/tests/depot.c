// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

#define has(s) memmem(session, frame, s, sizeof(s)-1)
#define tap(key) send_event(PRESS, token_for(key), 0)

static int exercise(void) {
    const unsigned phone = (100 << 16) | 327;
    CHECK(send_event(OPEN, phone, 0) && has("50,000 shipments") && !has("FR-10000"));
    CHECK(send_event(28, 0, 80) && has("FR-10000"));
    CHECK(send_event(28, 49999, 80) && has("FR-59999"));
    CHECK(send_event(29, 49999, 0) && has("Freight / 59999"));
    CHECK(tap(3) && has("Destination"));
    CHECK(submit(token_for(21), "  "));
    CHECK(submit(token_for(22), "4294967296"));
    CHECK(tap(23) && has("Enter a destination") && has("Use a number") && has("4294967296"));
    CHECK(submit(token_for(21), "Zürich"));
    CHECK(submit(token_for(22), "999"));
    CHECK(send_event(SAVE, 0, 0));
    unsigned length = frame;
    CHECK(!send_event(24, phone, length)); // a live session is never overwritten
    CHECK(send_event(CLOSE, 0, 0));
    CHECK(send_event(24, phone, length) && has("Zürich") && has("Save changes"));
    CHECK(tap(23) && has("999 boxes") && !has("Save changes"));
    CHECK(tap(3) && submit(token_for(21), "Discard this"));
    CHECK(tap(24) && !has("Discard this") && has("Zürich"));
    CHECK(tap(4) && has("Shipment 59999"));
    CHECK(tap(3) && has("1 edited"));
    CHECK(send_event(28, 49999, 80) && has("Zürich"));
    CHECK(send_event(29, 49999, 0) && tap(5) && !has("Zürich"));
    return 0;
}
