# SPDX-License-Identifier: Apache-2.0
"""Exercise the Android allocator and panic ABI with static Bionic, without a JVM."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import apk

APP = '''#![dialect(Rust)]
pub fn check(n: usize, fault: u32) -> u64 {
    if fault == 1 { assert!(n == 0); }
    if fault == 2 { assert_eq!(n, 0); }
    if fault == 3 { panic!("bad length: {n}"); }
    if fault == 4 { let _ = n.checked_sub(n + 1).expect("empty input"); }
    let bytes: Vec<u8> = vec![42; n];
    let mut words: Vec<u32> = vec![0; n];
    if n != 0 { words[0] = 99; }
    words.extend_zeroed(n + 1);
    words.extend_zeroed(1);
    assert_eq!(words.len(), n * 2 + 2);
    assert_eq!(bytes.len(), n);
    let mut total = 0u64;
    for &b in &bytes { total += b as u64; }
    for &x in &words { total += x as u64; }
    total
}
'''
ENTRY = '''#![dialect(Rust)]
mod heap;
pub fn rattle_entry(_p: *mut u8, n: u64, fault: u32, _b: u32) -> u64 {
    app::check(n as usize, fault)
}
'''
DRIVER = '''#include <stdint.h>
extern uint64_t ENTRY(void *, uint64_t, uint32_t, uint32_t);
int main(int argc, char **argv) {
    if (argc == 2) return ENTRY(0, 17, argv[1][0]-'0', 0) == 0;
    // Include zero, odd sizes and the former Linux heap reuse window.
    const uint64_t sizes[] = {0, 1, 7, 1024, 1048577, 4194305};
    for (unsigned i = 0; i < sizeof sizes / sizeof *sizes; ++i) {
        uint64_t n = sizes[i];
        if (ENTRY(0, n, 0, 0) != n * 42 + (n ? 99 : 0)) return i + 1;
    }
    return 0;
}
'''


def exercise(work, translator):
    arm, dev = apk.arm64, apk.arm64.dev
    source = work / 'source'
    source.mkdir()
    (source / 'main.rt').write_text(APP)
    (work / 'entry.rt').write_text(ENTRY)
    shutil.copyfile(apk.PORT / 'src/heap.rt', work / 'heap.rt')
    (work / 'probe.c').write_text(DRIVER)
    app = dev.Target('', 'app')
    graph = [(app, '/app/main.rt', [dev.CORE, dev.STD]),
             (dev.Target('', 'android_entry'), '/work/entry.rt', [dev.CORE, dev.STD, app])]
    command, bodies = arm.prepare_link(apk.ROOT, graph, 'aarch64-model', work, source_file=source, combined=True)
    options = [('aarch64-model', 'rattle_model'), ('aarch64-obj-opt', 'rattle_entry')]
    if translator:
        options.append(('aarch64-llvm-imports', 'rattle_entry'))
    target = command.index('aarch64-model')
    for mode, entry in options:
        command[target] = mode
        apk.run(*command, *bodies)
        obj = work / 'program'
        inputs = [apk.PORT / 'bridge.c']
        if mode == 'aarch64-llvm-imports':
            obj = apk.llvm_object(translator, apk.ARM, 'android_entry', bodies, work, obj, work / 'llvm.o', True, None)
            inputs.append(apk.PORT / 'llvm.c')
        exe = work / 'probe'
        apk.run(apk.clang(apk.ARM), '-O2', '-static', '-DNATIVE_ACTIVITY', '-DENTRY=' + entry,
                work / 'probe.c', obj, *inputs, '-o', exe)
        run = dev.SANDBOX + ['--ro-bind', shutil.which('qemu-aarch64-static'), '/qemu', '--ro-bind', exe, '/probe',
                             '/qemu', '-cpu', 'cortex-a53', '/probe']
        subprocess.run(run, check=True, timeout=20)
        for fault, reason in enumerate((b'assertion failed', b'assertion', b'bad length: 17', b'empty input'), 1):
            p = subprocess.run([*run, str(fault)], capture_output=True, timeout=5)
            location = rb'panicked at /app/main\.rt:%d:[0-9]+:\n' % (fault + 2)
            assert p.returncode and re.match(location, p.stderr) and reason in p.stderr, (mode, p)
        print(mode, 'passed: dynamic repeated vectors, zeroing, growth, assertions and panic locations')

    # A real app global must not become linkable just to support vec!.
    (source / 'main.rt').write_text('''#![dialect(Rust)]
use core::sync::atomic::{AtomicUsize, Ordering};
static STATE: AtomicUsize = AtomicUsize::new(0);
pub fn check(_n: usize, _fault: u32) -> u64 { STATE.load(Ordering::Relaxed) as u64 }
''')
    command, bodies = arm.prepare_link(apk.ROOT, graph, 'aarch64-model', work, source_file=source, combined=True)
    p = subprocess.run([*command, *bodies], capture_output=True)
    assert p.returncode and b'writable static `app::STATE` is unsupported' in p.stderr, p
    print('Rejected mutable application global')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--llvm', type=Path)
    with TemporaryDirectory() as folder:
        exercise(Path(folder), parser.parse_args().llvm)
