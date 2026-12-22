#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Link native Windows tools from the Rattle backend's page-aligned sections."""
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

PORT = Path(__file__).resolve().parent
OUT = PORT.parents[1] / 'build/windows'
CC = 'x86_64-w64-mingw32-gcc'


def link(name, work):
    plan = OUT / (name + '.sections')
    with plan.open('rb') as file:
        entry, text, data, bss, end, align = struct.unpack('<6Q', file.read(48))
    if not (4096 <= text <= entry < data <= bss <= end and align == 4096
            and plan.stat().st_size == bss - 4096 + 48 and not (text | data | bss) % 4096):
        raise ValueError(f'unexpected section layout: {name}')
    # All references in the linked MIR are relative to the first page. PE
    # relocations cover the platform gate; Rattle initializes its own statics.
    asm = work / 'program.S'
    layout = work / 'layout.ld'
    sections = [('rtro', 'dr', 0, text), ('rtcode', 'xr', text, data),
                ('rtdata', 'dw', data, bss), ('rtbss', 'bw', bss, end)]
    with asm.open('w') as out, layout.open('w') as script:
        print('SECTIONS {', file=script)
        for section, flags, start, stop in sections:
            print(f'  .{section} ALIGN(4096) : {{ *(.{section}) }}', file=script)
            print(f'.section .{section},"{flags}"', file=out)
            if start == 0:
                print('.global rt_base\nrt_base:\n.quad rt_gate\n.zero 4088', file=out)
                start = 4096
            if section == 'rtcode':
                print(f'.global rt_entry\n.set rt_entry, . + {entry - text}', file=out)
            if section == 'rtbss':
                print(f'.space {stop - start}', file=out)
            else:
                print(f'.incbin "{plan.name}", {48 + start - 4096}, {stop - start}', file=out)
        print('} INSERT AFTER .bss;', file=script)
        for section, _, start, _ in sections[1:]:
            print(f'ASSERT(ADDR(.{section}) - ADDR(.rtro) == {start}, "invalid {section} displacement")', file=script)
    exe = work / (name + '.exe')
    subprocess.run([CC, '-s', '-static', '-municode', '-Wl,--no-insert-timestamp,--nxcompat,--dynamicbase',
                    '-T', layout, asm, work / 'gate.o', work / 'host.o', '-lsynchronization', '-lbcrypt', '-o', exe],
                   check=True, cwd=OUT)
    os.replace(exe, OUT / exe.name)


if __name__ == '__main__':
    with TemporaryDirectory(dir=OUT) as tmp:
        for source in ('gate.S', 'host.c'):
            subprocess.run([CC, '-std=c11', '-Wall', '-Wextra', '-Werror', '-O2', '-c', PORT / source,
                            '-o', Path(tmp) / Path(source).with_suffix('.o')], check=True)
        for name in ('arm64-link', 'rattle-lsp'):
            link(name, Path(tmp))
