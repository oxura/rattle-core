// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

static int has(const char *text) {
    return memmem(session, frame, text, strlen(text)) != NULL;
}

static int exercise(void) {
    unsigned config = (100 << 16) | 327;
    CHECK(send_event(OPEN, config, 0) && has("150 min left"));
    CHECK(send_event(PRESS, token_for(7), 0) && has("Log 30 min run"));
    CHECK(send_event(14, token_for(10), 23) && has("Log 120 min run"));
    CHECK(send_event(PRESS, token_for(11), 0) && has("30 min left"));
    CHECK(send_event(STORE, 0, 0));
    CHECK(send_event(OPEN, (200 << 16) | 272, frame) && has("120 min") && has("30 min left"));
    CHECK(send_event(PRESS, token_for(11), 0) && has("Goal met"));
    CHECK(send_event(PRESS, token_for(1), 0) && has("Run") && has("Walk"));
    CHECK(send_event(PRESS, token_for(22), 0) && !has("Walk") && has("Run"));
    CHECK(send_event(PRESS, token_for(24), 0) && has("150 min left"));
    CHECK(send_event(PRESS, token_for(1), 0) && has("No sessions yet"));
    CHECK(send_event(PRESS, token_for(20), 0));
    for (int i = 0; i < 24; i++) CHECK(send_event(PRESS, token_for(11), 0));
    CHECK(has("Log full") && has("720 min"));
    CHECK(send_event(PRESS, token_for(10), 0) && has("Undo last session"));
    CHECK(send_event(PRESS, token_for(22), 0));
    CHECK(send_event(PRESS, token_for(20), 0) && has("690 min") && has("Log 30 min walk"));
    return 0;
}
