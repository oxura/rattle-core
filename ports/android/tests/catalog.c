// SPDX-License-Identifier: Apache-2.0
#define TIMED_CATALOG
#include "probe.h"

enum { ROWS = 15, PHONE = (100 << 16) | 327 };

static int row(unsigned index, const char *label) {
    unsigned size = strlen(label);
    return send_event(ROWS, index, 1) == size + 4 && word(session) == size &&
           !memcmp(session + 4, label, size);
}

static int exercise(void) {
    CHECK(send_event(OPEN, PHONE, 0) && frame < 1024);
    unsigned find = token_for(2);
    CHECK(find && row(0, "Parcel 1") && row(49999, "Parcel 50000"));
    CHECK(!send_event(ROWS, 0, 65) && !send_event(ROWS, 49999, 2));
    CHECK(send_event(PRESS, find, 0) && frame < 1024);
    unsigned clear = token_for(2);
    CHECK(clear != 0 && clear != find && !send_event(PRESS, find, 0));
    CHECK(row(0, "Parcel 42") && row(1, "Parcel 142") && row(2474, "Parcel 49942"));
    CHECK(!send_event(ROWS, 2475, 1));
    CHECK(send_event(SAVE, 0, 0) && send_event(OPEN, PHONE, frame));
    clear = token_for(2);
    CHECK(row(512, "Parcel 15442") && send_event(PRESS, clear, 0));
    CHECK(send_event(PRESS, token_for(3), 0));
    find = token_for(2);
    CHECK(row(49999, "Parcel 50000") && send_event(PRESS, find, 0));
    unsigned refine = token_for(4);
    CHECK(refine && row(2474, "Parcel 49942") && !send_event(ROWS, 2475, 1));
    CHECK(send_event(PRESS, refine, 0));
    CHECK(row(0, "Parcel 420") && row(1, "Parcel 1420"));
    CHECK(row(199, "Parcel 49420") && !send_event(ROWS, 200, 1));
    return 0;
}
