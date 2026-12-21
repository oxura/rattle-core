// SPDX-License-Identifier: Apache-2.0
// OS operations used by the optional LLVM translator's allocator. No Darwin
// startup, signal handlers or process-wide replacement for Bionic's malloc.
#define _GNU_SOURCE
#include <errno.h>
#include <limits.h>
#include <linux/futex.h>
#include <sched.h>
#include <stdint.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

_Noreturn void rattle_abort(int kind) {
    (void)kind;
    abort();
}

int64_t rattle_sys_report(uintptr_t text, size_t count) {
    ssize_t n = write(STDERR_FILENO, (const void *)text, count);
    return n < 0 ? -errno : n;
}

void *rattle_map_pages(size_t size) {
    void *p = mmap(NULL, size ? size : 1, PROT_READ | PROT_WRITE, MAP_ANONYMOUS | MAP_PRIVATE, -1, 0);
    return p == MAP_FAILED ? NULL : p;
}

void *rattle_remap_pages(void *p, size_t old, size_t size) {
    void *next = mremap(p, old, size, MREMAP_MAYMOVE);
    return next == MAP_FAILED ? NULL : next;
}

void rattle_unmap_pages(void *p, size_t size) {
    if (size) munmap(p, size);
}

void rattle_wait(uint32_t *word, uint32_t expected, int timed, uint64_t ns) {
    if (timed && !ns) {
        sched_yield();
        return;
    }
    struct timespec timeout = {ns / 1000000000, ns % 1000000000};
    syscall(SYS_futex, word, FUTEX_WAIT_PRIVATE, expected, timed ? &timeout : NULL, NULL, 0);
}

void rattle_wake(uint32_t *word, uint32_t count) {
    syscall(SYS_futex, word, FUTEX_WAKE_PRIVATE, count > INT_MAX ? INT_MAX : (int)count, NULL, NULL, 0);
}
