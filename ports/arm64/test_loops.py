#!/usr/bin/env -S python3 -E -s -S -B
# SPDX-License-Identifier: Apache-2.0
"""Check automatic ARM64 loop vectorization and its scalar fallback under QEMU."""

import argparse
import re
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from build import ROOT, dev, prepare_link


TESTS = Path(__file__).with_name('tests')
CC = ['clang', '--target=aarch64-linux-android28', '-c']


def exercise(work, linker, qemu, fallback):
    source = TESTS / ('loops_fallback.rt' if fallback else 'loops.rt')
    graph = [(dev.Target('', 'loop_checks'), '/standalone.rt', [dev.CORE])]
    command, bodies = prepare_link(ROOT, graph, 'aarch64-obj', work, source_file=source)
    if linker:
        command[command.index('/link') - 1] = linker
    target = command.index('aarch64-obj')

    def emit(mode):
        command[target] = 'aarch64-' + mode
        subprocess.run(command + bodies, check=True)
        return (work / 'program').replace(work / mode)

    def link(obj):
        image = work / 'probe'
        subprocess.run(['ld.lld', '-static', work / 'driver.o', obj, '-o', image], check=True)
        return image

    def text(obj):
        output = work / 'code'
        subprocess.run(['llvm-objcopy', '-O', 'binary', '--only-section=.text', link(obj), output], check=True)
        return output.read_bytes()

    def driver(trap):
        subprocess.run([*CC, '-O2', '-ffreestanding', '-fno-stack-protector', '-fno-vectorize', '-fno-slp-vectorize',
                        f'-DFALLBACK={int(fallback)}', f'-DTRAP={int(trap)}', TESTS / 'loops.c', '-o', work / 'driver.o'],
                       check=True)

    def run(obj, trap=False):
        result = subprocess.run([*dev.SANDBOX, '--ro-bind', link(obj), '/probe', '--ro-bind', qemu, '/qemu',
                                 '/qemu', '-cpu', 'cortex-a53', '/probe'], capture_output=True, timeout=10)
        if trap:
            assert result.returncode == 133 and b'overflow' in result.stderr, result
        else:
            assert result.returncode == 0, (source.name, obj.name, result)

    driver(False)
    plain = emit('obj')
    run(plain)
    for _ in range(2):
        assert emit('obj-incremental').read_bytes() == plain.read_bytes()
        (work / 'next.codegen').replace(work / 'previous.codegen')
    optimized = emit('obj-opt')
    run(optimized)
    # Reference assembler and direct ELF must agree even when the vector
    # prefix introduces new local branches and shifts subsequent calls.
    assembled = work / 'reference.o'
    subprocess.run([*CC, '-x', 'assembler', emit('scalar-opt'), '-o', assembled], check=True)
    assert text(assembled) == text(optimized), source
    asm = subprocess.check_output(['llvm-objdump', '-d', optimized], text=True)
    if fallback:
        assert not re.search(r'\buadalp\b|\baddp\s+d\d+,|\b(?:add|sub)\s+v\d+\.16b', asm), asm
        driver(True)
        run(optimized, trap=True)
    else:
        for op in ('uaddlp', 'uadalp', 'addp', 'cmeq', 'cmhi', 'add', 'mul', 'eor', 'sub'):
            assert re.search(rf'\b{op}\s+[vd]\d+', asm), op


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--linker', type=Path, help='private test build of arm64-link')
    args = parser.parse_args()
    qemu = shutil.which('qemu-aarch64-static')
    if not qemu:
        parser.error('install qemu-aarch64-static')
    for fallback in (False, True):
        with TemporaryDirectory() as folder:
            exercise(Path(folder), args.linker, qemu, fallback)
    print('ARM64 loops: reductions, masks and in-place maps; guarded tails, aliasing and checked overflow')
