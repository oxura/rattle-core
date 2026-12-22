#!/usr/bin/env -S python3 -E -s -S -B
"""Exercise real AArch64 programs on Linux, with a private /tmp and loopback."""

import argparse
import json
import os
import shutil
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from build import OUT, ROOT, build, dev, sources


def run(binary, expected=0, args=(), *, arm=True, stdin=b''):
    cmd = dev.SANDBOX + ['--ro-bind', binary, '/program', '--chdir', '/tmp',
                         '--setenv', 'RATTLE_ARM64_TEST', 'verified_ok']
    if arm:
        cmd += ['--ro-bind', QEMU, '/qemu', '/qemu', '-cpu', 'cortex-a53']
    result = subprocess.run(cmd + ['/program', *args], input=stdin, capture_output=True, timeout=20)
    if result.returncode != expected:
        raise SystemExit(f'{binary}: exit {result.returncode}, expected {expected}; {result.stdout!r} {result.stderr!r}')
    if expected == 133:
        assert result.stderr.startswith(b'panicked at '), result.stderr
    elif result.stderr:
        sys.stderr.buffer.write(result.stderr)
    return result.stdout


def check_elf(binary):
    with binary.open('rb') as f:
        elf = f.read(64)
        assert elf[:6] == b'\x7fELF\x02\x01' and struct.unpack_from('<HH', elf, 16) == (3, 183)
        entry, offset = struct.unpack_from('<QQ', elf, 24)
        size, count = struct.unpack_from('<HH', elf, 54)
        f.seek(offset)
        headers = [struct.unpack('<IIQQQQQQ', f.read(size)) for _ in range(count)]
    assert not any(p[0] in (2, 3) for p in headers), 'unexpected dynamic loader'
    assert any(p[0] == 0x6474e551 and not p[1] & 1 for p in headers), 'stack permissions'
    loads = [p for p in headers if p[0] == 1]
    assert any(flags & 1 and addr <= entry < addr + n for _, flags, _, addr, _, n, _, _ in loads)
    for _, flags, off, addr, _, n, mem, align in loads:
        assert flags & 3 != 3 and n <= mem and off + n <= binary.stat().st_size
        assert align == 65536 and off % align == addr % align
    # The file is padded to 64 KiB boundaries; measure executable code,
    # not the file size or the optional data and BSS segments.
    return sum(p[5] for p in loads if p[1] & 1)


def compare_llvm(tool, folder, bodies):
    # The upstream runtime is Darwin-only. This one freestanding test uses only exit(2).
    ir, obj, start = (folder / name for name in ('stock.ll', 'stock.o', 'start.o'))
    result = subprocess.run([tool, 'ir', 'stock', ir, *bodies], check=True, stderr=subprocess.PIPE)
    if result.stderr:
        raise SystemExit(result.stderr.decode())
    subprocess.run(['clang', '-target', 'arm64-apple-macosx14.4', '-O1', '-c', ir, '-o', folder / 'stock.macho.o'], check=True)
    clang = ['clang', '--target=aarch64-linux-gnu', '-c']
    subprocess.run([*clang, '-Wno-override-module', '-O1', ir, '-o', obj], check=True)
    subprocess.run([*clang, '-x', 'assembler', '-', '-o', start], input=b'''.global _start
_start:
    bl rattle_main
    and x0,x0,#255
    mov x8,#93
    svc #0

// LLVM can lower aggregate returns and array copies to a library call.
// This executable has no libc. Preserve the destination in x0.
.global memcpy
memcpy:
    mov x3, x0
    cbz x2, 2f
1:
    ldrb w4, [x1], #1
    strb w4, [x3], #1
    subs x2, x2, #1
    b.ne 1b
2:
    ret
''', check=True)
    binary = folder / 'llvm'
    subprocess.run(['ld.lld', '-static', start, obj, '-o', binary], check=True)
    run(binary, 13)
    print('LLVM: stock (freestanding AArch64 Linux), Mach-O object generated')


def stock(folder, llvm):
    units = list(sources(ROOT, '//ports/arm64:stock', False))
    arm = build(ROOT, units, 'aarch64-linux', folder)
    text_bytes = check_elf(arm)
    run(arm, 13)
    bodies = [dev.SDK / 'lib/core.rtb', folder / 'inventory.rtb', folder / 'stock.rtb']
    native = folder / 'native'
    subprocess.run([dev.SDK / 'bin/rattle', 'build', '--unproved', '--crate-name', 'stock', '--output', native,
                    '--library-crates', dev.LIBS, f'core={dev.SDK}/lib/core.rti',
                    f'inventory={ROOT}/examples/warehouse/src/inventory.rt,core',
                    f'stock={ROOT}/ports/arm64/tests/stock.rt,core,inventory'], check=True)
    run(native, 13, arm=False)
    link = [OUT / 'arm64-link', 'aarch64-linux', 'stock', folder / 'again']
    subprocess.run([*link, *bodies], check=True)
    assert arm.read_bytes() == (folder / 'again').read_bytes()
    (folder / 'again').unlink()
    for bad in [bodies[::2], bodies + [bodies[-1]], [*bodies[:-1], folder / 'inventory.rti']]:
        fail = subprocess.run([*link, *bad], stderr=subprocess.PIPE)
        assert fail.returncode == 1 and fail.stderr and not (folder / 'again').exists(), fail
    print(f'stock: x86-64 and ARM64, 327680 transitions, ELF ({text_bytes} text bytes), repeat link, invalid inputs')
    for tool in ('rattle-front', 'arm64-link'):
        check_elf(OUT / 'host' / tool)
    hosted = folder / 'hosted'
    hosted.mkdir()
    guest = build(ROOT, units, 'aarch64-linux', hosted, hosted=True)
    for name in ('inventory.rti', 'inventory.rtc', 'inventory.rtb', 'stock.rtb', 'program'):
        assert (folder / name).read_bytes() == (hosted / name).read_bytes(), name
    run(guest, 13)
    print('ARM64-hosted front end and linker: identical interfaces, MIR bodies and ELF')
    if llvm:
        compare_llvm(llvm, folder, bodies)


def runtime(folder):
    for path in ('linux_arm64_suite/src/main.rt', 'casts/src/main.rt', 'casts/src/rust.rs', 'remainder/src/main.rt'):
        units = [(dev.Target('', 'app'), '/src/' + path, [dev.CORE, dev._label('//library/os'), dev.STD])]
        program = build(OUT / 'tests', units, 'aarch64-linux', folder)
        if path.startswith('linux_arm64_suite/'):
            print(run(program, args=('alpha', 'beta42')).decode(), end='')
        else:
            run(program, 55)
            print(f'{path}: OK')


def first_programs(folder):
    # Including bank: a dyn Display must not instantiate its generic fmt_to slot.
    for package in sorted((dev.UPSTREAM / 'tests/first_programs').glob('*/BUILD.bazel')):
        expected = package.with_name('expected.txt')
        name = expected.parent.name
        source = expected.parent / 'src/main.rt'
        units = [(dev.Target('', name), f'/src/{source.relative_to(dev.UPSTREAM)}', [dev.CORE, dev.STD])]
        program = build(dev.UPSTREAM, units, 'aarch64-linux', folder)
        panic = 'status = PANICKED' in package.read_text()
        # bubblewrap returns 128 + SIGTRAP for the ARM runtime's panic instruction.
        output = run(program, 133 if panic else 0)
        assert output == expected.read_bytes(), name
        print(f'{name}: expected panic' if panic else f'{name}: OK')


def packaged(server):
    # Exercise the archive, not the development binary. An existing proof
    # directory must not enable x86 verification in an ARM64 installation.
    server = server.resolve()
    env = dict(os.environ, RATTLE_PROOF_DIR=str(ROOT / 'lsp/.toolchain/local-proof'))
    version = subprocess.check_output([server, '--version'])
    assert b'aarch64-linux experimental' in version
    for action in ('verify', 'proof'):
        result = subprocess.check_output([server, '--workspace', ROOT / 'examples/warehouse', action],
                                         env=env, timeout=20)
        only, = json.loads(result)['alternatives']
        assert only['status'] == 'unavailable' and 'ARM64' in only['reason'], only
        assert not only['stages'] and not only['mir_verdicts'], only
    subprocess.run([sys.executable, '-B', ROOT / 'lsp/tests/stdio.py', server], check=True)
    subprocess.run([sys.executable, '-B', ROOT / 'examples/warehouse/demo.py', '--server', server], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--llvm', type=Path, help='optional, path to the roscopeco rattle-arm64 translator')
    parser.add_argument('--samples', action='store_true', help='also run the upstream first_programs fixtures')
    parser.add_argument('--package', type=Path, help='also test an extracted ARM64 launcher (needs binfmt on x86)')
    args = parser.parse_args()
    QEMU = shutil.which('qemu-aarch64-static')
    if not QEMU:
        parser.error('install qemu-aarch64-static')
    with TemporaryDirectory(dir=OUT) as work:
        stock(Path(work), args.llvm)
        runtime(Path(work))
        if args.samples:
            first_programs(Path(work))
    if args.package:
        packaged(args.package)
