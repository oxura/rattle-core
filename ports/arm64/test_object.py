#!/usr/bin/env -S python3 -E -s -S -B
# SPDX-License-Identifier: Apache-2.0
"""Compare Android ELF objects with assembled scalar code and run their C ABI under QEMU."""

import argparse
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from build import ROOT, dev, prepare_link


# The same boundary and byte-order checks run on the original x86 backend
# and through each scalar AArch64 entry. No C library performs the transfers.
BULK = '''
#[inline(never)]
fn bulk(n: usize) -> bool {
    let mut src = [0u8; 132];
    let mut dst = [0xa5u8; 132];
    for i in 0..132 { src[i] = (i.wrapping_mul(17) % 95 + 32) as u8; }
    unsafe {
        core::ptr::copy_nonoverlapping(src.as_ptr().add(1), dst.as_mut_ptr().add(2), n);
    }
    if &src[1..1+n] != &dst[2..2+n] || dst[1] != 0xa5 || dst[n + 2] != 0xa5 { return false; }
    for down in [true, false] {
        let mut shifted = src;
        let from = if down { 1 } else { 2 };
        let to = 3 - from;
        unsafe {
            let start = shifted.as_mut_ptr();
            core::ptr::copy(start.add(from), start.add(to), n);
        }
        for i in 0..132 {
            let want = if i >= to && i < to+n { from + (i - to) } else { i };
            if shifted[i] != src[want] { return false; }
        }
    }
    unsafe { core::ptr::write_bytes(dst.as_mut_ptr().add(2), b'm', n); }
    if dst[1] != 0xa5 || dst[n + 2] != 0xa5 { return false; }
    for i in 0..n { if dst[i + 2] != b'm' { return false; } }
    let expected = [b'm'; 132];
    let left = core::str::from_utf8(&expected[1..1+n]).unwrap();
    for i in 0..n {
        // The later difference has the opposite order in the same word.
        dst[2 + i] = b'l';
        if i + 1 < n { dst[3 + i] = b'z'; }
        let right = core::str::from_utf8(&dst[2..2+n]).unwrap();
        if left <= right || right >= left { return false; }
        dst[2 + i] = b'm';
    }
    true
}
fn transfers() -> bool {
    for n in 0..130 { if !bulk(n) { return false; } }
    true
}
'''

LIFETIMES = '''
struct Edges<T> { left: T, right: T }
#[inline(never)]
fn right<T>(edges: Edges<T>) -> T { edges.right }
struct Count<'a>(&'a core::cell::Cell<u32>, u32);
impl Drop for Count<'_> {
    fn drop(&mut self) { self.0.set(self.0.get() * 10 + self.1); }
}

#[inline(never)]
fn pressure(start: u64, limit: u64, step: u64) -> u64 {
    let (mut a, mut b, mut c, mut d) = (start, start + 1, start + 2, start + 3);
    let (mut e, mut f, mut g, mut h) = (start + 4, start + 5, start + 6, start + 7);
    let mut i = 0;
    while i < limit {
        if i & 1 == 0 {
            a = a.wrapping_add(b); b = b.wrapping_add(c);
            c = c.wrapping_add(d); d = d.wrapping_add(e);
        } else {
            e = e.wrapping_add(f); f = f.wrapping_add(g);
            g = g.wrapping_add(h); h = h.wrapping_add(a);
        }
        i += step;
    }
    a ^ b ^ c ^ d ^ e ^ f ^ g ^ h
}

#[inline(never)]
fn indexed(xs: &[u8], i: usize) -> u64 {
    if i < xs.len() { (xs[i] as u64) * 3 + xs[i] as u64 } else { 0 }
}
#[inline(never)]
fn by_index(xs: &[u8]) -> u64 {
    let mut i = 0;
    let mut total = 0u64;
    while i < xs.len() {
        total = total.wrapping_add(xs[i] as u64);
        i += 1;
    }
    total
}

fn lifetimes() -> bool {
    let order = core::cell::Cell::new(0);
    let chosen = right(Edges { left: Count(&order, 1), right: Count(&order, 2) });
    if order.get() != 1 { return false; }
    drop(chosen);
    if order.get() != 12 { return false; }
    for i in 0..51 {
        let mut xs = [0u64; 8];
        for j in 0..8 { xs[j] = i + j as u64; }
        for j in 0..i {
            let from = if j & 1 == 0 { 0 } else { 4 };
            for k in from..from + 4 { xs[k] = xs[k].wrapping_add(xs[(k + 1) % 8]); }
        }
        let mut expected = 0;
        for n in xs { expected ^= n; }
        if pressure(i, i, 1) != expected { return false; }
        if right(Edges { left: !i, right: i }) != i { return false; }
    }
    let bytes = "Café / 東京".as_bytes();
    for n in 0..=bytes.len() {
        let xs = &bytes[..n];
        for i in 0..n {
            if indexed(xs, i) != 4 * bytes[i] as u64 { return false; }
        }
        let mut total = 0;
        for &x in xs { total += x as u64; }
        if indexed(xs, n) != 0 || by_index(xs) != total { return false; }
    }
    true
}
'''

SOURCE = '''#![dialect(Rust)]
use core::cell::UnsafeCell;

struct Ledger { count: UnsafeCell<u64>, step: &'static u64 }
unsafe impl Sync for Ledger {}
static STEPS: [u64; 2] = [17, 7];
static VALUES: [&u64; 2] = [&STEPS[1], &STEPS[0]];
static LEDGER: Ledger = Ledger { count: UnsafeCell::new(5), step: &STEPS[1] };

// Zero-fill has a real address but takes no space in the object.
// A writable pointer to it must still have a file-backed relocation.
struct Scratch(UnsafeCell<[u64; 512]>);
unsafe impl Sync for Scratch {}
struct Pointer(UnsafeCell<&'static Scratch>);
unsafe impl Sync for Pointer {}
static CLEAR: Scratch = Scratch(UnsafeCell::new([0; 512]));
static POINTER: Pointer = Pointer(UnsafeCell::new(&CLEAR));
unsafe extern "C" {
    fn advance(start: *mut u8, cookie: usize, step: usize, factor: usize) -> *mut u8;
    fn mix(a: f32, b: u64, c: f64, d: i32, e: f32, f: u32, g: f64, h: i64, i: f32,
           j: f64, k: f32, l: f32, m: f64, n: f32, o: i64, p: i64) -> f64;
    fn last(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, p: *mut u8) -> u64;
    fn scale(factor: f32, value: f32) -> f32;
}
#[derive(Clone, Copy)]
struct Page { head: u64, bytes: [u8; 93], tail: u64 }

// The result may be forwarded through the wrapper to the input page.
// The trailing field still needs the original head after a long copy.
#[inline(never)]
fn replace(old: &Page, stamp: u8) -> Page {
    Page { head: old.tail, bytes: [stamp; 93], tail: old.head + old.bytes[92] as u64 }
}
#[inline(never)]
fn forward(old: &Page, stamp: u8) -> Page { replace(old, stamp) }

#[inline(never)]
fn tail(value: Page) -> u64 { value.tail }
#[derive(Clone, Copy)]
#[repr(C)]
struct Pair { first: u32, second: u32 }
#[inline(never)]
fn high_word(pair: Pair) -> u32 { pair.second }
struct Bounds { start: u64, end: u64 }
struct Range(Bounds);
enum Selection { Empty, Some(Bounds) }
struct Bundle { _first: Page, second: Page }
#[inline(never)]
fn wrapped(start: u64, end: u64) -> Range { Range(Bounds { start, end }) }
#[inline(never)]
fn tagged(start: u64, end: u64) -> Selection {
    if start == end { Selection::Empty } else { Selection::Some(Bounds { start, end }) }
}
#[inline(never)]
fn fields(start: u64, end: u64) -> u64 {
    let pair = Bounds { start, end };
    let before = pair.start;
    pair.end.wrapping_sub(before)
}
#[inline(never)]
fn project(first: Page, second: Page) -> Page { Bundle { _first: first, second }.second }
#[inline(never)]
fn through(value: Page) -> u64 { tail(value) }
#[inline(never)]
fn seventh(_: u64, _: u64, _: u64, _: u64, _: u64, _: u64, page: Page) -> u64 { page.head }
#[inline(never)]
fn eighth(_: u64, _: u64, _: u64, _: u64, _: u64, _: u64, _: Page, last: u64) -> u64 { last }
#[inline(never)]
fn forward_spills(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, page: Page, last: u64) -> u64 {
    eighth(a, b, c, d, e, f, page, last)
}
#[inline(never)]
fn difference(a: u32, b: u32) -> u32 { a.wrapping_sub(b) }
#[inline(never)]
fn reverse(a: u32, b: u32) -> u32 { difference(b, a) }
#[inline(never)]
fn mutate(slot: &mut Page) { slot.head = 55; slot.tail = 77; }
#[inline(never)]
fn snapshot(value: Page, slot: &mut Page) -> u64 {
    let before = value.head;
    mutate(slot);
    before.wrapping_add(through(value)).wrapping_add(value.tail)
}

#[inline(never)]
fn transfer<const N: usize>(dest: *mut u8, src: *const u8) {
    unsafe { *(dest as *mut [u8; N]) = *(src as *const [u8; N]); }
}
#[inline(never)]
fn load<const N: usize>(src: *const u8) -> [u8; N] { unsafe { *(src as *const [u8; N]) } }

fn overlap<const N: usize>(dst: usize, src: usize) -> bool {
    let mut bytes = [0u8; 544];
    // Both adjacent Load/Store and Load/Return through a hidden X8.
    for returned in [false, true] {
        for i in 0..544 { bytes[i] = i as u8; }
        let start = bytes.as_mut_ptr();
        unsafe {
            if returned {
                *(start.add(dst) as *mut [u8; N]) = load::<N>(start.add(src));
            } else { transfer::<N>(start.add(dst), start.add(src)); }
        }
        for i in 0..544 {
            let expected = if i >= dst && i < dst + N { src + (i - dst) } else { i };
            if bytes[i] != expected as u8 { return false; }
        }
    }
    true
}

fn same<T>(x: T) -> T { x }
fn limit() -> u64 { 65535 }
fn large() -> u64 { 65536 }
fn high() -> u64 { 0x9234000000000000 }
fn middle() -> u64 { 0x432100000000 }
fn multiple() -> u64 { 0x100010000 }
fn set(slot: &mut u32) -> u64 { *slot = 17; 65535 }
pub fn rattle_entry(p: *mut u8, n: u64, a: u32, b: u32) -> u64 {
    let mut slot = 0;
    if !transfers() || !lifetimes() { return 0; }
    let mut request = [7u8, 0];
    let start = request.as_mut_ptr();
    let result = unsafe { advance(start, 0x100000003, 1, 5) };
    if result != unsafe { start.add(1) } || request[1] != 35 { return 0; }
    if set(&mut slot) != limit() || slot != 17 || large() != limit() + 1 { return 0; }
    if high() != 0x9234000000000000 || middle() != 0x432100000000 || multiple() != 0x100010000 { return 0; }
    let wide = unsafe { mix(0.5, 0x100000001, -0.25, -4, 5.5, 6, 7.25, -8, 9.5,
                           10.25, 11.5, 12.5, -13.25, 14.5, 15, -16) };
    let small = unsafe { scale(0.5, -4.5) };
    let spilled = unsafe { last(1, 2, 3, 4, 5, 6, 7, 8, p) };
    if wide != 19.75 || small != -2.25 || spilled != 0x10000002a { return 0; }
    let i = (n & 1) as usize;
    let mut pages = [Page { head: 17, bytes: [9; 93], tail: 42 }; 2];
    pages[i] = forward(&pages[i], a as u8);
    let page = pages[i];
    if page.head != 42 || page.tail != 26 || page.bytes[0] != a as u8 || page.bytes[92] != a as u8
        || pages[1 - i].head != 17 || pages[1 - i].bytes[92] != 9 { return 0; }
    if through(page) != 26 || seventh(0, 1, 2, 3, 4, 5, page) != 42
        || forward_spills(0, 1, 2, 3, 4, 5, page, n) != n || reverse(0, a) != a { return 0; }
    if high_word(Pair { first: !a, second: a }) != a { return 0; }
    let bounds = wrapped(n, 42).0;
    if bounds.start != n || bounds.end != 42 || fields(n, 42) != 42 - n { return 0; }
    if !matches!(tagged(n, n), Selection::Empty) { return 0; }
    let Selection::Some(pick) = tagged(n, 42) else { return 0; };
    if pick.start != n || pick.end != 42 { return 0; }
    let mut chosen = pages[1 - i];
    chosen = project(chosen, page);
    if chosen.head != 42 || chosen.tail != 26 || chosen.bytes[92] != a as u8 { return 0; }
    if snapshot(pages[i], &mut pages[i]) != 94 || pages[i].head != 55 || pages[i].tail != 77 { return 0; }
    if snapshot(page, &mut pages[i]) != 94 || page.head != 42 || page.tail != 26 { return 0; }
    if !overlap::<9>(1, 2) || !overlap::<16>(2, 1) || !overlap::<23>(3, 1)
        || !overlap::<32>(2, 2) || !overlap::<47>(2, 1) || !overlap::<64>(1, 2)
        || !overlap::<65>(2, 1) || !overlap::<96>(1, 2) || !overlap::<113>(2, 1)
        || !overlap::<128>(2, 1) || !overlap::<129>(2, 1) || !overlap::<160>(2, 1)
        || !overlap::<527>(1, 2) || !overlap::<527>(2, 1) { return 0; }
    unsafe {
        let scratch = &mut *(*POINTER.0.get()).0.get();
        if scratch[511] != 1 - n { return 0; }
        scratch[511] = n;
    }
    let value = same(*VALUES[i]);
    let delta = value.wrapping_add(*LEDGER.step).wrapping_add(same(a) as u64);
    unsafe {
        *LEDGER.count.get() = (*LEDGER.count.get()).wrapping_add(delta);
        (*LEDGER.count.get()).wrapping_add(b as u64)
    }
}
'''

CALLER = b'''
#include <stdint.h>
typedef uint64_t Entry(uint8_t *, uint64_t, uint32_t, uint32_t);
extern Entry rattle_entry, rattle_model, rattle_startup;
uint8_t *advance(uint8_t *start, uintptr_t cookie, uintptr_t step, uintptr_t factor) {
    if (cookie != 0x100000003 || step != 1 || factor != 5) return 0;
    start[step] = start[0] * factor;
    return start + step;
}
static int check(Entry *entry) {
    uint8_t b = 42;
    return entry(&b, 1, 3, 2) == 34 && entry(&b, 0, 1, 0) == 47;
}
void _start(void) {
    int failed = !check(rattle_entry) || !check(rattle_model) || !check(rattle_startup);
    __asm__ volatile("mov w0, %w0; mov w8, #93; svc #0" :: "r"(failed) : "x0", "x8");
}
__asm__(".globl write; write: mov w8, #64; svc #0; ret");
'''


def exercise(work, linker, qemu):
    source = work / 'fixture.rt'
    source.write_text(SOURCE + BULK + LIFETIMES)
    graph = [(dev.Target('', 'android_entry'), '/standalone.rt', [dev.CORE])]
    command, bodies = prepare_link(ROOT, graph, 'aarch64-obj', work, source_file=source)
    if linker:
        command[command.index('/link') - 1] = linker
    target = command.index('aarch64-obj')

    def emit(mode):
        command[target] = 'aarch64-' + mode
        subprocess.run(command + bodies, check=True)
        return (work / 'program').replace(work / mode)

    def shared(obj):
        # Compare the linked image so local name and section numbering are immaterial.
        image = work / 'libprobe.so'
        subprocess.run(['ld.lld', '-shared', '-z', 'text', '-z', 'relro', '-z', 'now', '-s', obj, '-o', image], check=True)
        relocs = subprocess.check_output(['llvm-readelf', '-rW', image])
        assert b'R_AARCH64_RELATIVE' in relocs and b'R_AARCH64_JUMP_SLOT' in relocs, relocs
        return image.read_bytes()

    cc = ['clang', '--target=aarch64-linux-android28', '-c']
    for name in ('model', 'model-opt', 'startup', 'obj', 'obj-opt'):
        obj = emit(name)
        export = 'rattle_' + ('entry' if name.startswith('obj') else name.removesuffix('-opt'))
        sections = subprocess.check_output(['llvm-readelf', '-SW', obj], text=True)
        assert any('.bss' in line and 'NOBITS' in line and int(line.split('NOBITS')[1].split()[2], 16) == 4096
                   for line in sections.splitlines()), sections
        symbols = subprocess.check_output(['llvm-readelf', '-sW', obj], text=True)
        assert any(line.endswith(' ' + export) and 'FUNC' in line and 'GLOBAL HIDDEN' in line
                   for line in symbols.splitlines()), symbols
    for suffix in ('', '-opt'):
        reference = work / 'reference.o'
        subprocess.run([*cc, '-x', 'assembler', emit('scalar' + suffix), '-o', reference], check=True)
        assert shared(work / ('obj' + suffix)) == shared(reference), suffix

    c = [*cc, '-Os', '-ffreestanding', '-fno-stack-protector']
    subprocess.run([*c, ROOT / 'ports/android/tests/foreign.c', '-o', work / 'foreign.o'], check=True)
    subprocess.run([*c, '-x', 'c', '-', '-o', work / 'caller.o'], input=CALLER, check=True)
    for name, model in [('obj', 'model'), ('obj-opt', 'model-opt')]:
        # Link all three hidden entries together. Their statics must remain disjoint.
        subprocess.run(['ld.lld', '-static', 'caller.o', 'foreign.o', model, 'startup', name, '-o', 'probe'],
                       cwd=work, check=True)
        subprocess.run([*dev.SANDBOX, '--ro-bind', work / 'probe', '/probe', '--ro-bind', qemu, '/qemu',
                        '/qemu', '-cpu', 'cortex-a53', '/probe'], timeout=10, check=True)
    source.write_text('#![dialect(Rust)]\n' + BULK + LIFETIMES +
                      'fn main() -> u8 { if transfers() && lifetimes() { 0 } else { 1 } }\n')
    native = work / 'reference'
    subprocess.run([dev.SDK / 'bin/rattle', 'build', '--unproved', '--crate-name', 'reference', '--output', native,
                    '--library-crates', dev.LIBS, f'core={dev.SDK}/lib/core.rti', f'reference={source},core'], check=True)
    subprocess.run([*dev.SANDBOX, '--ro-bind', native, '/reference', '/reference'], check=True, timeout=10)
    print('AArch64 ET_REL: identical PIC, C ABI, spills, guards, Drop, overlapping records, bulk and strings vs x86-64')


def diagnostics(work, linker, qemu):
    (work / 'main.rt').write_text('''#![dialect(Rust)]
mod faults;
pub fn rattle_entry(_p: *mut u8, n: u64, _a: u32, _b: u32) -> u64 {
    if n == 0 { faults::quotient(n) }
    else if n == 1 { core::panicking::abort_at("without a location", &[]) }
    else if n == 2 { faults::different(&[1, 2, 3], &[1, 2], n as usize) }
    else if n == 3 { faults::changed(&[1, 2, 3, 4], n as usize) }
    else { faults::descend(n) }
}
''')
    (work / 'faults.rt').write_text('''pub fn quotient(n: u64) -> u64 {
    29 / n
}
#[inline(never)]
pub fn descend(n: u64) -> u64 {
    if n == 0 { 0 } else { descend(n - 1).wrapping_add(1) }
}
#[inline(never)]
pub fn different(xs: &[u8], ys: &[u8], i: usize) -> u64 {
    if i < xs.len() { ys[i] as u64 } else { 0 }
}
#[inline(never)]
pub fn changed(xs: &[u8], mut i: usize) -> u64 {
    if i < xs.len() { i += 1; xs[i] as u64 } else { 0 }
}
''')
    graph = [(dev.Target('', 'app'), '/app/main.rt', [dev.CORE])]
    command, bodies = prepare_link(ROOT, graph, 'aarch64-obj', work, source_file=work)
    if linker:
        command[command.index('/link') - 1] = linker
    target = command.index('aarch64-obj')
    for mode in ('aarch64-obj', 'aarch64-obj-opt', 'aarch64-model', 'aarch64-model-opt'):
        command[target] = mode
        subprocess.run(command + bodies, check=True)
        entry = 'rattle_model' if mode.startswith('aarch64-model') else 'rattle_entry'
        for n in (0, 1, 2, 3, 4000):
            caller = f'''.globl _start, write
_start:
    mov x1, #{n}
    bl {entry}
    mov x8, #93
    svc #0
write:
    mov x8, #64
    svc #0
    ret
'''
            subprocess.run(['clang', '--target=aarch64-linux-gnu', '-x', 'assembler', '-c', '-', '-o', 'start.o'],
                           input=caller.encode(), cwd=work, check=True)
            subprocess.run(['ld.lld', '-static', 'start.o', 'program', '-o', 'trap'], cwd=work, check=True)
            result = subprocess.run([*dev.SANDBOX, '--ro-bind', work / 'trap', '/trap', '--ro-bind', qemu, '/qemu',
                                     '/qemu', '-cpu', 'cortex-a53', '/trap'], capture_output=True, timeout=5)
            assert result.returncode == 133, (mode, n, result)
            message = result.stderr
            if n == 0:
                assert message.startswith(b'panicked at /app/faults.rt:2:'), message
                assert b'attempt to divide by zero' in message, message
            elif n == 1:
                assert message.startswith(b'panicked: without a location\n'), message
            elif n in (2, 3):
                line = 10 if n == 2 else 14
                assert message.startswith(f'panicked at /app/faults.rt:{line}:'.encode()), message
                assert b'index out of bounds' in message, message
            else:
                assert message.startswith(b'Rattle: stack limit exceeded (64 KiB)\n'), message
    print('AArch64 traps: tracked module and line, unlocated abort and stack guard')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--linker', type=Path, help='private test build of arm64-link')
    args = parser.parse_args()
    qemu = shutil.which('qemu-aarch64-static')
    if not qemu:
        parser.error('install qemu-aarch64-static')
    with TemporaryDirectory() as folder:
        exercise(Path(folder), args.linker, qemu)
    with TemporaryDirectory() as folder:
        diagnostics(Path(folder), args.linker, qemu)
