// SPDX-License-Identifier: Apache-2.0
#include "probe.h"

#define PHOTO "device-1234567890abcdef1234567890abcdef.jpg"
#define label(text) memmem(session, frame, text, sizeof(text) - 1)
#define request(id) send_event(16, id, 0)
#define result(id, n) send_event(18, id, n)

static int exercise(void) {
    CHECK(send_event(OPEN, (100 << 16) | 327, 0) && label("Choose a photo"));
    CHECK(send_event(PRESS, token_for(1), 0));
    CHECK(send_event(27, 0, 0) == 0x25000002 && !send_event(27, 1, 0));
    CHECK(request(2) == 2 && session[0] == 2);
    session[0] = 10;
    memcpy(session + 1, PHOTO, 43);
    CHECK(result(2, 44) && label(PHOTO));
    CHECK(request(10) == 45 && session[0] == 10 && !memcmp(session + 1, PHOTO, 43));
    session[21] = '/';
    CHECK(result(2, 44) && label("Invalid"));
    CHECK(request(10) == 2 && session[0] == 0);
    CHECK(request(1) == 2 && session[0] == 1);
    session[0] = 3;
    CHECK(result(1, 1) && label("Cancelled"));
    CHECK(request(3) == 18 && session[0] == 3 && word(session + 1) == 5 && !memcmp(session + 5, "Café", 5));
    CHECK(word(session + 10) == 3 && !memcmp(session + 14, "岸", 3));
    CHECK(request(9) == 2 && session[0] == 9);
    CHECK(request(4) == 2 && session[0] == 4);
    int32_t point[] = { -33920000, 18420000, 1350 };
    session[0] = 11;
    memcpy(session + 1, point, sizeof point);
    CHECK(result(4, 13) && label("Coarse fix"));
    CHECK(send_event(SAVE, 0, 0) && word(session + 4) == 1350);
    CHECK(request(5) == 10 && session[0] == 5 && !memcmp(session + 1, point, 8));
    point[0] = 90000000;
    point[1] = -180000000;
    point[2] = 12;
    session[0] = 12;
    memcpy(session + 1, point, sizeof point);
    CHECK(result(4, 13) && label("Fine fix"));
    ++point[0];
    session[0] = 12;
    memcpy(session + 1, point, sizeof point);
    CHECK(result(4, 13) && label("Invalid"));
    CHECK(request(5) == 10 && (int32_t)word(session + 1) == 90000000 && (int32_t)word(session + 5) == -180000000);
    session[0] = 11;
    CHECK(result(4, 9) && label("Invalid"));
    for (unsigned id = 6; id <= 8; ++id) CHECK(request(id) == 2 && session[0] == id);
    const char *labels[] = { "Done", "Invalid", "Denied", "Cancelled", "Unavailable", "Too large",
                             "Storage error", "Disabled", "Approximate only", "Allowed", "Invalid" };
    for (unsigned i = 0; i < sizeof labels / sizeof *labels; ++i) {
        session[0] = i;
        CHECK(result(7, 1) && memmem(session, frame, labels[i], strlen(labels[i])));
    }
    session[0] = 9;
    CHECK(result(8, 2) && label("Invalid"));
    CHECK(result(8, 0) && label("Invalid"));
    return 0;
}
