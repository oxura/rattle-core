#!/usr/bin/env -S python3 -ISB
# SPDX-License-Identifier: Apache-2.0
"""Check the same byte kernels on four Android ARM64 toolchains and trace guest instructions."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'android'))
import apk


# The loop bodies compile unchanged in Rattle and no_std Rust. Test ordinary
# loops, not intrinsics or hand-written SIMD. Each kernel is a separate ELF.
COMMON = '''
#[inline(never)]
fn kernel(p: *mut u8, len: usize, amount: u8) -> u64 {
    let mut total = 0u64;
    BODY
    total
}
pub fn rattle_entry(p: *mut u8, n: u64, a: u32, _b: u32) -> u64 {
    kernel(p, n as usize, a as u8)
}
'''
KERNELS = {
    'sum': ('''
    let mut i = 0usize;
    while i < len {
        total = total.wrapping_add(unsafe { *p.add(i) } as u64);
        i = i.wrapping_add(1);
    }''', 'sum += p[i];'),
    'slice': ('''
    let bytes = unsafe { core::slice::from_raw_parts(p, len) };
    for &byte in bytes { total = total.wrapping_add(byte as u64); }''', 'sum += p[i];'),
    'offset': ('''
    let mut i = 0usize;
    while i < len {
        unsafe { *p.add(i) = (*p.add(i)).wrapping_add(amount); }
        i = i.wrapping_add(1);
    }''', 'p[i] += amount;'),
    'count_above': ('''
    let mut i = 0usize;
    while i < len {
        if unsafe { *p.add(i) } > amount { total = total.wrapping_add(1); }
        i = i.wrapping_add(1);
    }''', 'sum += p[i] > amount;'),
}
C_SOURCE = r'''
#include <stdint.h>
__attribute__((noinline)) static uint64_t kernel(uint8_t *p, uint64_t n, uint8_t amount) {
    uint64_t sum = 0;
    for (uint64_t i = 0; i != n; ++i) { BODY }
    return sum;
}
uint64_t rattle_entry(uint8_t *p, uint64_t n, uint32_t a, uint32_t b) {
    return kernel(p, n, a);
}
'''
# No startup code or library calls. Place the entire driver outside .text so
# the QEMU address filter counts the entry wrapper and kernel, not the oracle.
DRIVER = r'''
#include <stdint.h>
extern uint64_t rattle_entry(uint8_t *, uint64_t, uint32_t, uint32_t);
static uint8_t data[4144];
__attribute__((section(".driver"))) void _start(void) {
    unsigned bad = 0;
    for (unsigned t = 0; t < (TRACE ? 1 : 160); ++t) {
        unsigned n = TRACE ? 1024 : t < 128 ? t : 4096 - (t-128);
        unsigned start = 16 + (t+1)%16;
        uint8_t a = TRACE ? 100 : (t*71) & 255;
        for (unsigned i = 0; i < sizeof data; ++i) data[i] = (uint8_t)(i*97 + t);
        uint64_t result = rattle_entry(data+start, n, a, 0);
        uint64_t sum = 0;
        for (unsigned i = 0; i < sizeof data; ++i) {
            uint8_t b = (uint8_t)(i*97 + t);
            if (i >= start && i < start+n) {
                if (MUTATE) b = (uint8_t)(b+a);
                else sum += THRESHOLD ? (b > a) : b;
            }
            bad |= data[i] != b;
        }
        bad |= result != sum;
    }
    __asm__ volatile("mov w0, %w0; mov w8, #93; svc #0" :: "r"(bad) : "x0", "x8");
}
'''


def compile_objects(work, name, llvm, cc):
    body, c_body = KERNELS[name]
    source = work / 'kernel.rt'
    code = COMMON.replace('BODY', body)
    source.write_text('#![dialect(Rust)]\n' + code)
    arm = apk.arm64
    dev = arm.dev
    graph = [(dev.Target('', 'android_entry'), '/standalone.rt', [dev.CORE, dev.STD])]
    cmd, bodies = arm.prepare_link(apk.ROOT, graph, 'aarch64-obj-opt', work, source_file=source, combined=True)
    program = work / 'program'
    apk.run(*cmd, *bodies)
    yield 'rattle', program.replace(work / 'direct.o')
    cmd[cmd.index('aarch64-obj-opt')] = 'aarch64-llvm-imports'
    apk.run(*cmd, *bodies)
    yield 'rattle_llvm', apk.llvm_object(llvm, apk.ARM, 'android_entry', bodies, work, program, work / 'translated.o', True, None)
    rust = work / 'kernel.rs'
    rust.write_text('#![no_std]\n' + code.replace('pub fn rattle_entry', '#[no_mangle] pub extern "C" fn rattle_entry'))
    obj = work / 'rust.o'
    apk.run('rustc', '--target', 'aarch64-linux-android', '--crate-type=lib', '--emit=obj', '-Cpanic=abort',
            '-Copt-level=2', '-Aunused', rust, '-o', obj)
    yield 'rust', obj
    obj = work / 'clang.o'
    subprocess.run([*cc, '-x', 'c', '-', '-o', obj], input=C_SOURCE.replace('BODY', c_body), text=True, check=True)
    yield 'clang', obj


def measure(work, name, obj, cc, sandbox):
    exe = work / 'probe'
    for trace in (False, True):
        driver = work / 'driver.o'
        macros = [f'-DTRACE={int(trace)}', f'-DMUTATE={int(name == "offset")}',
                  f'-DTHRESHOLD={int(name == "count_above")}']
        subprocess.run([*cc, *macros, '-x', 'c', '-', '-o', driver], input=DRIVER, text=True, check=True)
        apk.run(apk.LD, '-static', '--gc-sections', '-o', exe, driver, obj)
        run = [*sandbox, '--ro-bind', exe, '/probe', '/qemu', '-cpu', 'cortex-a53']
        if not trace:
            subprocess.run([*run, '/probe'], check=True, timeout=10)
            continue
        sections = subprocess.check_output([apk.NDK / 'llvm-objdump', '-h', exe], text=True)
        rows = {r[1]: (int(r[2], 16), int(r[3], 16)) for line in sections.splitlines()
                if len(r := line.split()) >= 4 and r[1] in ('.text', '.driver')}
        size, start = rows['.text']
        if not size or '.driver' not in rows:
            raise ValueError(sections)
        run += ['-one-insn-per-tb', '-d', 'exec,nochain', '-dfilter', f'{start:#x}+{size:#x}', '/probe']
        log = subprocess.run(run, stderr=subprocess.PIPE, check=True, timeout=10).stderr.splitlines()
        if not log or not all(s.startswith(b'Trace ') for s in log):
            raise RuntimeError(f'Unexpected QEMU trace: {log[:2]}')
        return {'text_bytes': size, 'instructions_1024': len(log)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--llvm', type=Path, default=apk.arm64.OUT / 'llvm/rattle-arm64')
    args = parser.parse_args()
    qemu = shutil.which('qemu-aarch64-static')
    if not qemu or not args.llvm.is_file():
        parser.error('requires qemu-aarch64-static and the Android Rattle LLVM translator')
    cc = [apk.clang(apk.ARM), '-O2', '-fPIC', '-ffreestanding', '-fno-stack-protector', '-c']
    sandbox = apk.arm64.dev.SANDBOX + ['--ro-bind', qemu, '/qemu']
    for name in KERNELS:
        with tempfile.TemporaryDirectory() as folder:
            work = Path(folder)
            results = {tool: measure(work, name, obj, cc, sandbox)
                       for tool, obj in compile_objects(work, name, args.llvm.resolve(), cc)}
            print(json.dumps({'kernel': name, **results}), flush=True)
