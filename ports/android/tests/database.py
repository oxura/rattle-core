# SPDX-License-Identifier: Apache-2.0
"""Exercise ARM64 models against host SQLite. Pass --forma ROWS [ROWS ...] for the ledger."""
import argparse
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

TESTS = Path(__file__).resolve().parent
sys.path.insert(0, str(TESTS.parent))
import apk


def model(work, name):
    arm = apk.arm64
    dev = arm.dev
    graph = list(arm.sources(apk.ROOT, '//sdk/ui:ui', False, scalar=True))
    ui = graph[-1][0]
    app = dev.Target('', 'app')
    graph.append((app, '/app/main.rt', [dev.CORE, dev.STD, ui]))
    graph.append((dev.Target('', 'android_entry'), '/src/ports/android/src/entry.rt', [dev.CORE, dev.STD, ui, app]))
    command, bodies = arm.prepare_link(apk.ROOT, graph, 'aarch64-obj-opt', work,
                                      source_file=apk.ROOT / 'examples' / name, combined=True)
    apk.run(*command, *bodies)
    obj = work / 'model.o'
    (work / 'program').replace(obj)
    wrap = ['-Wl,--wrap=rattle_alloc,--wrap=rattle_realloc,--wrap=rattle_free'] if name == 'forma' else []
    apk.run(apk.clang(apk.ARM), '-O2', '-static', '-DNATIVE_ACTIVITY', *wrap, TESTS / f'database_{name}.c',
            obj, apk.PORT / 'bridge.c', '-o', work / name)


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--forma', nargs='+', type=int)
args = parser.parse_args()
if args.forma and any(n < 64 or n % 2 or n > 10000000 for n in args.forma):
    parser.error('use an even row count between 64 and 10000000')
name = 'forma' if args.forma else 'atlas'
with TemporaryDirectory() as folder:
    work = Path(folder)
    driver = work / 'db-test'
    apk.run('cc', '-O2', '-Wall', '-Wextra', '-Werror', TESTS / 'database.c', '-lsqlite3', '-lz', '-o', driver)
    apk.run(driver)
    model(work, name)
    command = apk.arm64.dev.SANDBOX + ['--ro-bind', shutil.which('qemu-aarch64-static'), '/qemu',
                                       '--ro-bind', work / name, '/model', '/qemu', '-cpu', 'cortex-a53', '/model']
    for count in args.forma or [None]:
        with TemporaryDirectory(dir=work) as tables:
            options = ['--forma', Path(tables) / 'ledger.db', str(count)] if count else ['--pipe']
            with subprocess.Popen([driver, *options], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as db:
                try:
                    subprocess.run(command, stdin=db.stdout, stdout=db.stdin, check=True, timeout=180 if count else 15)
                finally:
                    db.stdin.close()
                if db.wait(timeout=10):
                    raise RuntimeError('SQLite driver failed')
print(f'Passed: {name} ARM64 model, real SQLite and page transactions')
