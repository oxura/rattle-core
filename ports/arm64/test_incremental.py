#!/usr/bin/env -S python3 -E -s -S -B
# SPDX-License-Identifier: Apache-2.0
"""Compare edited ARM64 assembly and ELF objects byte-for-byte with clean links."""

import argparse
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from build import OUT, ROOT, dev, prepare_link


SOURCE = '''#![dialect(Rust)]
#[repr(C)]
struct Pair { small: u8, wide: u64 }
static OFFSET: u64 = 11;
const STEP: u64 = 3;
unsafe extern "C" { fn first(v: u64) -> u64; fn second(v: u64) -> u64; }

fn same<T>(x: T) -> T { x }
fn leaf(x: u64) -> u64 { x.wrapping_add(STEP) }
fn other(x: u64) -> u64 { unsafe { first(same(x as u16) as u64) } }
fn stable(x: u64) -> u64 {
    let pair = same(Pair { small: same(x as u8), wide: leaf(x) });
    let sum = pair.wide.wrapping_add(pair.small as u64).wrapping_add(OFFSET);
    unsafe { second(sum) }
}
pub fn rattle_entry(_p: *mut u8, n: u64, a: u32, _b: u32) -> u64 {
    stable(n).wrapping_add(same(a) as u64)
}
'''


def exercise(work, linker, target):
    source = work / 'edit.rt'
    graph = [(dev.Target('', 'edit'), '/standalone.rt', [dev.CORE])]
    previous = work / 'previous.codegen'

    def link(text):
        source.write_text(text)
        command, bodies = prepare_link(ROOT, graph, target, work, source_file=source)
        if linker:
            command[command.index('/link') - 1] = linker
        subprocess.run(command + bodies, check=True)
        program = work / 'program'
        clean = program.read_bytes()
        program.unlink()
        command[command.index(target)] = target + '-incremental'
        subprocess.run(command + bodies, check=True)
        assert clean == program.read_bytes(), f'cached {target} diverged from a clean link'
        (work / 'next.codegen').replace(previous)
        counts = dict(line.split() for line in (work / 'codegen.stats').read_text().splitlines())
        return clean, int(counts['reused']), int(counts['emitted'])

    original, hits, total = link(SOURCE)
    assert hits == 0 and total > 0
    assert link(SOURCE) == (original, total, 0)
    # Reorder both function and import discovery; the old stable() still calls
    # leaf(), same::<Pair>(), same::<u8>() and second() under different labels.
    edit = SOURCE.replace('stable(n)', 'other(n).wrapping_add(stable(n))')
    changed, hits, emitted = link(edit)
    assert changed != original and hits and emitted
    constant = edit.replace('STEP: u64 = 3', 'STEP: u64 = 5')
    updated, hits, emitted = link(constant)
    assert updated != changed and hits and emitted
    data = constant.replace('OFFSET: u64 = 11', 'OFFSET: u64 = 13')
    refreshed, hits, _ = link(data)
    assert refreshed != updated and hits
    # Keep the MIR call target, but redirect its C symbol. Cached calls
    # must use a newly emitted adapter, not the previous symbol table.
    alias = data.replace('fn second', '#[link_name = "replacement"] fn second')
    redirected, hits, _ = link(alias)
    assert redirected != refreshed and hits and b'replacement' in redirected
    layout = alias.replace('small: u8, wide: u64', 'wide: u64, small: u8')
    reordered, hits, emitted = link(layout)
    assert reordered != redirected and hits == 0 and emitted
    # An interrupted record is a cold start, not a source of partial code.
    previous.write_bytes(previous.read_bytes()[:-1])
    assert link(layout) == (reordered, 0, emitted)
    # Only the projection changes. Both fields have the same type and the
    # same caller MIR: a layout-only guard would replay the wrong offset.
    fields = layout + '''
#[repr(C)]
struct Sides<T> { left: T, right: T }
fn take<T: Copy>(p: Sides<T>) -> T { p.left }
fn consume(n: u64) -> u64 { take(Sides { left: n, right: !n }) }
'''
    fields = fields.replace('stable(n)', 'stable(consume(n))')
    left = link(fields)[0]
    right = fields.replace('p.left', 'p.right')
    updated, hits, emitted = link(right)
    assert updated != left and hits and emitted
    effect = right.replace('p.right', 'unsafe { first(7); } p.right')
    assert link(effect)[0] != updated
    assert link(fields)[0] == left
    print(f'{target}: edited functions, generic calls, imports, constants, statics and layout match clean links')


def resident(work, linker):
    # Only the private leaf changes. Cached wrappers must not retain its
    # old instruction, or replace a side-effecting call with a constant.
    app = work / 'main.rt'
    (work / 'entry.rt').write_text('''#![dialect(Rust)]
pub fn rattle_entry(p: *mut u8, n: u64, a: u32, _b: u32) -> u64 {
    app::forward(p, n) ^ (a as u64)
}
''')
    box = dev.SANDBOX + ['--ro-bind', dev.SDK, '/sdk', '--ro-bind', linker or OUT / 'arm64-link', '/link',
                         '--bind', work, '/work', '--ro-bind', work, '/app', '--chdir', '/work']
    core = dev.SDK_LIBS[dev.CORE]
    common = ['bodies', '--library-crates', dev.LIBS, '--interface', core + '.rti',
              '--codegen-interface', core + '.rtc', '--crate-name']
    session = [*box, '/link', 'android-session', core + '.rtb', *common, 'app', '--output', 'app.rtb', '/app/main.rt']
    with subprocess.Popen(session, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
        def request(command):
            process.stdin.write(command)
            process.stdin.flush()
            response = process.stdout.readline()
            assert response == b'ok\n', response

        def edit(body, declarations='', *, reindex=False, startup=False, rejected=False):
            app.write_text('''#![dialect(Rust)]
pub fn forward(p: *mut u8, n: u64) -> u64 { next(p, n) }
fn next(p: *mut u8, n: u64) -> u64 { leaf(p, n) }
fn leaf(p: *mut u8, n: u64) -> u64 { ''' + body + ' }\n' + declarations)
            if rejected:
                process.stdin.write(b'F')
                process.stdin.flush()
                assert process.stdout.readline() == b'failed\n'
                return
            request(b'F')
            # Compare against a fresh compiler, not just a fresh link of
            # potentially stale incremental MIR, including after diagnostics.
            subprocess.run([*box, '/sdk/bin/rattle', *common, 'app', '--output', 'clean.rtb', '/app/main.rt'], check=True)
            subprocess.run([*box, '/sdk/bin/rattle', *common, 'android_entry', '--interface', 'app.rti',
                            '--codegen-interface', 'app.rtc', '--output', 'android_entry.rtb', 'entry.rt'], check=True)
            request(b'H' if startup else b'L')
            stats = dict(line.split() for line in (work / 'codegen.stats').read_text().splitlines())
            assert (int(stats['indexed']) > 0) == reindex, (body, declarations, stats)
            program = (work / 'program').read_bytes()
            target = 'aarch64-startup' if startup else 'aarch64-model'
            subprocess.run([*box, '/link', target, 'android_entry', 'clean', core + '.rtb',
                            'clean.rtb', 'android_entry.rtb'], check=True)
            assert program == (work / 'clean').read_bytes(), body
            return program, int(stats['reused']), int(stats['folded'])

        original, _, initial = edit('n', reindex=True)
        constant, hits, folded = edit('37')
        assert original != constant and hits and initial and folded
        edit('false', rejected=True)
        edit('missing(n)', rejected=True)
        assert edit('37')[0] == constant
        changed, hits, folded = edit('unsafe { *p = n as u8; } 37')
        assert changed != constant and hits and not folded
        restored, hits, folded = edit('n')
        assert restored == original and hits and folded

        # Hold the function IDs fixed while changing static bytes, the import
        # adapter and the layout. Only ordinary data may reuse the same tables.
        declarations = '''
#[repr(C)]
struct Pair { small: u8, wide: u64 }
fn inspect(pair: Pair) -> u64 { pair.wide ^ (pair.small as u64) }
static STEP: u64 = 11;
unsafe extern "C" { fn convert(n: u64) -> u64; }
'''
        body = 'unsafe { convert(inspect(Pair { small: 2, wide: n }) ^ STEP) }'
        model, _, _ = edit(body, declarations, reindex=True)
        startup, hits, _ = edit(body, declarations, startup=True)
        assert hits and model != startup and b'rattle_startup' in startup
        declarations = declarations.replace('11', '13')
        data, hits, _ = edit(body, declarations, startup=True)
        assert hits and data != startup
        declarations = declarations.replace('fn convert', '#[link_name = "renamed"] fn convert')
        redirected, hits, _ = edit(body, declarations, startup=True, reindex=True)
        assert hits and redirected != data and b'renamed' in redirected
        declarations = declarations.replace('small: u8, wide: u64', 'wide: u64, small: u8')
        layout, hits, _ = edit(body, declarations, startup=True, reindex=True)
        assert not hits and layout != redirected
        assert edit('n', reindex=True)[0] == original

        # Changes confined to a callee must invalidate any use of its old
        # comparison in an otherwise unchanged wrapper. Moving a checked
        # operation to a later line also changes its embedded panic report.
        helper = 'fn smaller(n: u64, x: u64) -> bool { n < x }'
        call = 'if smaller(n, 7) { n / (n & 3) } else { 17 }'
        one = edit(call, helper, reindex=True)[0]
        two = edit(call, helper.replace('n < x', 'n >= x'))[0]
        assert one != two
        effect = helper.replace('n < x', 'n / x < 2')
        assert edit(call, effect)[0] != two
        relocated = edit('\n' + call, effect)[0]
        assert relocated != edit(call, effect)[0]

        # A translator request is the disk hand-off. Its bodies must
        # track the latest edit even after multiple direct object links.
        assert not (work / 'app.rtb').exists()
        request(b'I')
        subprocess.run([*box, '/link', 'aarch64-model', 'android_entry', 'translated', core + '.rtb',
                        'app.rtb', 'android_entry.rtb'], check=True)
        assert (work / 'translated').read_bytes() == (work / 'clean').read_bytes()
    print('aarch64-model/startup: cached wrappers, edited data, imports and layouts match clean links')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--linker', type=Path, help='private test build of arm64-link')
    args = parser.parse_args()
    for target in ('aarch64-scalar', 'aarch64-obj'):
        with TemporaryDirectory() as folder:
            exercise(Path(folder), args.linker, target)
    with TemporaryDirectory() as folder:
        resident(Path(folder), args.linker)
