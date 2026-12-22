// SPDX-License-Identifier: Apache-2.0
// Link with device.c (-ffunction-sections -Wl,--gc-sections); run in a clean temporary directory.
#include "../device.h"
#include <assert.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/stat.h>
#include <unistd.h>

#define PHOTO "device-1234567890abcdef1234567890abcdef.jpg"
#define PATH "photos/" PHOTO

int main(void) {
    assert(!mkdir("photos", 0700));
    int file = open(PATH, O_CREAT | O_EXCL | O_RDWR, 0600);
    assert(file >= 0 && device_photo(".", PHOTO) < 0);
    assert(write(file, "jpeg", 4) == 4);
    int photo = device_photo(".", PHOTO);
    char byte;
    assert(photo >= 0 && read(photo, &byte, 1) == 1 && byte == 'j');
    assert(!close(photo) && device_photo(".", "../" PATH) < 0);
    assert(!ftruncate(file, (8 << 20) + 1) && device_photo(".", PHOTO) < 0);
    assert(!ftruncate(file, 4) && !close(file));
    assert(!rename(PATH, PHOTO) && !symlink("../" PHOTO, PATH));
    assert(device_photo(".", PHOTO) < 0 && !unlink(PATH) && !rmdir("photos"));
    assert(!symlink(".", "photos") && device_photo(".", PHOTO) < 0);
    assert(!unlink("photos") && !unlink(PHOTO));
}
