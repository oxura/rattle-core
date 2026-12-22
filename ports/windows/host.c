// SPDX-License-Identifier: Apache-2.0
// Win64 platform operations needed by the Rattle compiler and language server.
// This is not a general OS personality or a sandbox. No guest image or kernel
// is loaded: the compiler links machine code directly into PE sections.
#define _WIN32_WINNT 0x0a00
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <bcrypt.h>
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct call { uint64_t number, a, b, c, d, e, f, continuation; };
DWORD rt_tls;
extern _Noreturn void rt_enter(void *, struct call *);

// Linux x64 error numbers and record layouts are the ABI of the existing
// compiler libraries, independent of the host C runtime's errno values.
static int failure(void) {
    switch (GetLastError()) {
    case ERROR_FILE_NOT_FOUND: case ERROR_PATH_NOT_FOUND: case ERROR_INVALID_NAME: return -2;
    case ERROR_DIRECTORY: return -20;
    case ERROR_ACCESS_DENIED: case ERROR_SHARING_VIOLATION: return -13;
    case ERROR_ALREADY_EXISTS: case ERROR_FILE_EXISTS: return -17;
    case ERROR_DISK_FULL: return -28;
    case ERROR_INVALID_HANDLE: return -9;
    case ERROR_BROKEN_PIPE: return -32;
    case ERROR_HANDLE_EOF: return 0;
    default: return -5;
    }
}

#define PATH_CAP 4096
#define STACK_BYTES (8u << 20)
struct mount { const char *name; const wchar_t *root; };
static struct mount mounts[128];
static size_t mount_count;
static const char *cwd = "/";
static HANDLE files[2048];
struct listing { HANDLE search; WIN32_FIND_DATAW item; };
static struct listing *directories[ARRAYSIZE(files)];

static char *utf8(const wchar_t *wide) {
    int n = WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, wide, -1, NULL, 0, NULL, NULL);
    char *s = n ? malloc(n) : NULL;
    if (!s || !WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, wide, -1, s, n, NULL, NULL)) exit(70);
    return s;
}

// Match complete virtual path components. Only /work is writable. Reject
// alternate streams, parent traversal and links under a trusted mount root.
static int path_of(const char *path, wchar_t *out, bool writing) {
    char full[PATH_CAP];
    if (*path != '/') {
        int n = snprintf(full, sizeof full, "%s/%s", cwd, path);
        if (n < 0 || n >= PATH_CAP) return -36;
        path = full;
    }
    for (size_t i = 0; i < mount_count; i++) {
        const struct mount *m = &mounts[i];
        size_t n = strlen(m->name);
        if (strncmp(path, m->name, n) || (path[n] && path[n] != '/')) continue;
        if (writing && strcmp(m->name, "/work")) return -13;
        size_t used = wcslen(m->root);
        if (used >= PATH_CAP) return -36;
        wcscpy(out, m->root);
        const char *p = path + n;
        while (*p) {
            ++p;
            size_t len = strcspn(p, "/");
            if (!len || (len == 1 && *p == '.')) { p += len; continue; }
            if (p[len-1] == '.' || p[len-1] == ' ' || strcspn(p, "\\:") < len) return -13;
            if (used + len + 2 > PATH_CAP) return -36;
            out[used++] = L'\\';
            int count = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, p, (int)len, out + used, (int)len);
            if (!count) return -22;
            used += count;
            out[used] = 0;
            DWORD attributes = GetFileAttributesW(out);
            if (attributes != INVALID_FILE_ATTRIBUTES && (attributes & FILE_ATTRIBUTE_REPARSE_POINT)) return -13;
            p += len;
        }
        return 0;
    }
    return -2;
}

static HANDLE handle(uint64_t fd) {
    return fd < ARRAYSIZE(files) ? files[fd] : INVALID_HANDLE_VALUE;
}

static int open_file(const char *path, uint32_t flags) {
    wchar_t name[PATH_CAP];
    int err = path_of(path, name, flags & (3 | 64 | 512 | 1024));
    if (err) return err;
    DWORD access = (flags & 3) == 1 ? 0 : GENERIC_READ;
    if (flags & 3) access |= flags & 1024 ? FILE_APPEND_DATA : GENERIC_WRITE;
    DWORD create = flags & 64 ? (flags & 128 ? CREATE_NEW : flags & 512 ? CREATE_ALWAYS : OPEN_ALWAYS)
                              : flags & 512 ? TRUNCATE_EXISTING : OPEN_EXISTING;
    HANDLE h = CreateFileW(name, access, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                           NULL, create, FILE_FLAG_BACKUP_SEMANTICS, NULL);
    if (h == INVALID_HANDLE_VALUE) return failure();
    for (size_t i = 3; i < ARRAYSIZE(files); i++) {
        if (InterlockedCompareExchangePointer(&files[i], h, NULL)) continue;
        if (flags & 0200000) {
            size_t len = wcslen(name);
            struct listing *dir = len + 3 <= PATH_CAP ? malloc(sizeof *dir) : NULL;
            if (!dir) {
                CloseHandle(h);
                InterlockedExchangePointer(&files[i], NULL);
                return len + 3 <= PATH_CAP ? -12 : -36;
            }
            wcscpy(name + len, L"\\*");
            dir->search = FindFirstFileW(name, &dir->item);
            if (dir->search == INVALID_HANDLE_VALUE && GetLastError() != ERROR_FILE_NOT_FOUND) {
                err = failure();
                free(dir);
                CloseHandle(h);
                InterlockedExchangePointer(&files[i], NULL);
                return err;
            }
            directories[i] = dir;
        }
        return (int)i;
    }
    CloseHandle(h);
    return -24;
}

static int64_t entries(uint64_t fd, uint8_t *out, size_t capacity) {
    struct listing *dir = fd < ARRAYSIZE(files) ? directories[fd] : NULL;
    if (!dir) return -20;
    size_t used = 0;
    while (dir->search != INVALID_HANDLE_VALUE) {
        const wchar_t *name = dir->item.cFileName;
        int n = WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, name, -1, NULL, 0, NULL, NULL);
        if (!n) return -22;
        uint16_t size = (19 + n + 7) & ~7;
        if (size > capacity - used) return used ? (int64_t)used : -22;
        uint8_t *p = out + used;
        memset(p, 0, size);
        memcpy(p + 16, &size, sizeof size);
        DWORD attrs = dir->item.dwFileAttributes;
        p[18] = attrs & FILE_ATTRIBUTE_REPARSE_POINT ? 10 : attrs & FILE_ATTRIBUTE_DIRECTORY ? 4 : 8;
        WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, name, -1, (char *)p + 19, n, NULL, NULL);
        used += size;
        if (!FindNextFileW(dir->search, &dir->item)) {
            int err = GetLastError() == ERROR_NO_MORE_FILES ? 0 : failure();
            FindClose(dir->search);
            dir->search = INVALID_HANDLE_VALUE;
            if (err) return err;
        }
    }
    return used;
}

static int metadata(uint64_t fd, const char *path, void *buffer) {
    BY_HANDLE_FILE_INFORMATION info;
    // canonicalize() checks the root and every virtual ancestor of a mount.
    if (path && *path == '/') {
        size_t n = strlen(path);
        for (size_t i = 0; i < mount_count; i++) {
            if (n == 1 || (!strncmp(path, mounts[i].name, n) && mounts[i].name[n] == '/')) {
                uint64_t root[18] = {0, 0, 1, 0040555};
                memcpy(buffer, root, sizeof root);
                return 0;
            }
        }
    }
    if (path && path[0]) {
        wchar_t name[PATH_CAP];
        int err = path_of(path, name, false);
        if (err) return err;
        HANDLE file = CreateFileW(name, FILE_READ_ATTRIBUTES, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                                  NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, NULL);
        if (file == INVALID_HANDLE_VALUE) return failure();
        err = GetFileInformationByHandle(file, &info) ? 0 : failure();
        CloseHandle(file);
        if (err) return err;
    } else if (!GetFileInformationByHandle(handle(fd), &info)) return failure();
    uint64_t record[18] = {0};
    record[0] = info.dwVolumeSerialNumber;
    record[1] = ((uint64_t)info.nFileIndexHigh << 32) | info.nFileIndexLow;
    record[2] = info.nNumberOfLinks;
    record[3] = info.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY ? 0040755 : 0100644;
    record[6] = ((uint64_t)info.nFileSizeHigh << 32) | info.nFileSizeLow;
    record[7] = 4096;
    record[8] = (record[6] + 511) / 512;
    FILETIME t = info.ftLastWriteTime;
    uint64_t ticks = ((uint64_t)t.dwHighDateTime << 32) | t.dwLowDateTime;
    record[11] = record[13] = ticks / 10000000 - 11644473600ULL;
    record[12] = record[14] = ticks % 10000000 * 100;
    memcpy(buffer, record, sizeof record);
    return 0;
}

static int64_t transfer(bool write, uint64_t fd, void *data, uint64_t size) {
    DWORD done, limit = size > INT32_MAX ? INT32_MAX : (DWORD)size;
    BOOL ok = write ? WriteFile(handle(fd), data, limit, &done, NULL)
                    : ReadFile(handle(fd), data, limit, &done, NULL);
    if (ok) return done;
    return !write && GetLastError() == ERROR_BROKEN_PIPE ? 0 : failure();
}

static int64_t vector_io(bool write, uint64_t fd, const uint64_t *v, size_t count) {
    int64_t total = 0;
    for (size_t i = 0; i < count; i++, v += 2) {
        int64_t n = transfer(write, fd, (void *)v[0], v[1]);
        if (n < 0) return total ? total : n;
        total += n;
        if ((uint64_t)n != v[1]) break;
    }
    return total;
}

static DWORD WINAPI worker(void *state) { rt_enter(NULL, state); }

static int64_t clock_time(int clock, int64_t *out) {
    if (!clock) {
        FILETIME t;
        GetSystemTimePreciseAsFileTime(&t);
        int64_t ticks = ((int64_t)t.dwHighDateTime << 32) | t.dwLowDateTime;
        out[0] = ticks / 10000000 - 11644473600LL;
        out[1] = ticks % 10000000 * 100;
    } else {
        LARGE_INTEGER now, hz;
        QueryPerformanceFrequency(&hz);
        QueryPerformanceCounter(&now);
        out[0] = now.QuadPart / hz.QuadPart;
        out[1] = (now.QuadPart % hz.QuadPart) * 1000000000 / hz.QuadPart;
    }
    return 0;
}

int64_t rt_dispatch(const struct call *args) {
    uint64_t a = args->a, b = args->b, c = args->c, d = args->d;
    switch (args->number) {
    case 0: case 1: return transfer(args->number == 1, a, (void *)b, c);
    case 2: return open_file((char *)a, b);
    case 257: return open_file((char *)b, c);
    case 3: {
        if (a < 3 || a >= ARRAYSIZE(files)) return -9;
        struct listing *dir = directories[a];
        if (dir) {
            if (dir->search != INVALID_HANDLE_VALUE) FindClose(dir->search);
            free(dir);
            directories[a] = NULL;
        }
        HANDLE h = InterlockedExchangePointer(&files[a], NULL);
        return h && CloseHandle(h) ? 0 : -9;
    }
    case 4: case 6: return metadata(0, (char *)a, (void *)b);
    case 5: return metadata(a, NULL, (void *)b);
    case 262: return metadata(a, (char *)b, (void *)c);
    case 8: {
        LARGE_INTEGER offset = {.QuadPart = b}, result;
        if (!SetFilePointerEx(handle(a), offset, &result, c)) return -29;
        return result.QuadPart;
    }
    case 9: {
        if (a || c != 3 || !(d & 32)) return -22;
        void *p = VirtualAlloc(NULL, b, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
        return p ? (intptr_t)p : -12;
    }
    case 11: return VirtualFree((void *)a, 0, MEM_RELEASE) ? 0 : -22;
    case 13: return 0;  // No SIGPIPE on Win32. A broken pipe is a write error.
    case 14: return -22; // Rattle's initial stack probe expects EINVAL.
    case 16: return -25;
    case 19: case 20: case 328: return vector_io(args->number != 19, a, (void *)b, c);
    case 24: SwitchToThread(); return 0;
    case 25: {
        void *p = VirtualAlloc(NULL, c, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
        if (!p) return -12;
        memcpy(p, (void *)a, b < c ? b : c);
        VirtualFree((void *)a, 0, MEM_RELEASE);
        return (intptr_t)p;
    }
    case 28: return -38; // Optional huge page advice.
    case 39: return GetCurrentProcessId();
    case 56: {
        // The unused bottom page belongs to the child; the parent may
        // return from spawn before the Windows scheduler runs the worker.
        memcpy((void *)c, args, sizeof *args);
        HANDLE thread = CreateThread(NULL, 0, worker, (void *)c, 0, NULL);
        if (!thread) return -11;
        CloseHandle(thread);
        return 1;
    }
    case 60: VirtualFree((void *)a, 0, MEM_RELEASE); ExitThread(0);
    case 74: case 75: return FlushFileBuffers(handle(a)) ? 0 : failure();
    case 79: {
        size_t n = strlen(cwd) + 1;
        if (n > b) return -34;
        memcpy((void *)a, cwd, n);
        return n;
    }
    case 82: case 264: {
        wchar_t from[PATH_CAP], to[PATH_CAP];
        int err = path_of((char *)(args->number == 82 ? a : b), from, true);
        if (!err) err = path_of((char *)(args->number == 82 ? b : d), to, true);
        if (err) return err;
        return MoveFileExW(from, to, MOVEFILE_REPLACE_EXISTING) ? 0 : failure();
    }
    case 87: case 263: {
        wchar_t path[PATH_CAP];
        int err = path_of((char *)(args->number == 87 ? a : b), path, true);
        if (err) return err;
        return DeleteFileW(path) ? 0 : failure();
    }
    case 97: ((uint64_t *)b)[0] = ((uint64_t *)b)[1] = STACK_BYTES; return 0;
    case 99: {
        MEMORYSTATUSEX mem = {.dwLength = sizeof mem};
        if (!GlobalMemoryStatusEx(&mem)) return -5;
        ((uint64_t *)a)[4] = mem.ullTotalPhys;
        ((uint64_t *)a)[8] = 0;
        return 0;
    }
    case 186: return GetCurrentThreadId();
    case 202: {
        if (b == 129) {
            if (c == 1) WakeByAddressSingle((void *)a);
            else if (c) WakeByAddressAll((void *)a);
            return 0;
        }
        if (b != 128) return -38;
        DWORD millis = INFINITE;
        if (d) {
            const uint64_t *ts = (uint64_t *)d;
            millis = ts[0] >= INFINITE / 1000 ? INFINITE - 1 : (DWORD)(ts[0]*1000 + (ts[1]+999999)/1000000);
        }
        return WaitOnAddress((void *)a, &c, 4, millis) ? 0 : GetLastError() == ERROR_TIMEOUT ? -110 : -22;
    }
    case 217: return entries(a, (void *)b, c);
    case 228: return clock_time(a, (int64_t *)b);
    case 231: ExitProcess((UINT)a);
    case 318: return BCryptGenRandom(NULL, (void *)a, (ULONG)b, BCRYPT_USE_SYSTEM_PREFERRED_RNG) ? -5 : (int64_t)b;
    default: return -38;
    }
}

int wmain(int argc, wchar_t **argv) {
    if (!__builtin_cpu_supports("avx2")) {
        fputs("This build of Rattle requires an x64 CPU with AVX2.\n", stderr);
        return 2;
    }
    int i = 1;
    while (i < argc && wcscmp(argv[i], L"--")) {
        if (!wcscmp(argv[i], L"--mount") && i+2 < argc && mount_count < ARRAYSIZE(mounts)) {
            mounts[mount_count++] = (struct mount){utf8(argv[i+1]), argv[i+2]};
            i += 3;
        } else if (!wcscmp(argv[i], L"--cwd") && i+1 < argc) {
            cwd = utf8(argv[i+1]);
            i += 2;
        } else break;
    }
    if (i == argc || wcscmp(argv[i], L"--")) {
        fputs("Use the rattle launcher to select the SDK and workspace.\n", stderr);
        return 2;
    }
    rt_tls = TlsAlloc();
    if (rt_tls == TLS_OUT_OF_INDEXES) return 70;
    files[0] = GetStdHandle(STD_INPUT_HANDLE);
    files[1] = GetStdHandle(STD_OUTPUT_HANDLE);
    files[2] = GetStdHandle(STD_ERROR_HANDLE);
    // The runtime reads its process arguments from one contiguous UTF-8
    // table followed by an empty environment and a terminated aux vector.
    char *stack = VirtualAlloc(NULL, STACK_BYTES + (1 << 20), MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
    if (!stack) return 70;
    uintptr_t *sp = (uintptr_t *)(stack + STACK_BYTES);
    *sp = argc - i;
    char *dest = (char *)(sp + *sp + 5);
    for (int j = 0; j < argc - i; j++) {
        sp[j+1] = (uintptr_t)dest;
        int n = WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, argv[j ? i+j : 0], -1,
                                    dest, (int)(stack + STACK_BYTES + (1<<20) - dest), NULL, NULL);
        if (!n) return 2;
        dest += n;
    }
    rt_enter(sp, NULL);
}
