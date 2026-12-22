# SPDX-License-Identifier: Apache-2.0
"""Exercise the Atlas model under QEMU against host SQLite, without an AVD."""
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

TESTS = Path(__file__).resolve().parent
sys.path.insert(0, str(TESTS.parent))
import apk


def model(work):
    arm = apk.arm64
    dev = arm.dev
    graph = list(arm.sources(apk.ROOT, '//sdk/ui:ui', False, scalar=True))
    ui = graph[-1][0]
    app = dev.Target('', 'app')
    graph.append((app, '/app/main.rt', [dev.CORE, dev.STD, ui]))
    graph.append((dev.Target('', 'android_entry'), '/src/ports/android/src/entry.rt', [dev.CORE, dev.STD, ui, app]))
    command, bodies = arm.prepare_link(apk.ROOT, graph, 'aarch64-obj-opt', work,
                                      source_file=apk.ROOT / 'examples/atlas', combined=True)
    apk.run(*command, *bodies)
    obj = work / 'model.o'
    (work / 'program').replace(obj)
    apk.run(apk.clang(apk.ARM), '-O2', '-static', '-DNATIVE_ACTIVITY', TESTS / 'database_atlas.c',
            obj, apk.PORT / 'bridge.c', '-o', work / 'atlas')


with TemporaryDirectory() as folder:
    work = Path(folder)
    driver = work / 'db-test'
    apk.run('cc', '-O2', '-Wall', '-Wextra', '-Werror', TESTS / 'database.c', '-lsqlite3', '-lz', '-o', driver)
    apk.run(driver)
    model(work)
    command = apk.arm64.dev.SANDBOX + ['--ro-bind', shutil.which('qemu-aarch64-static'), '/qemu',
                                       '--ro-bind', work / 'atlas', '/atlas', '/qemu', '-cpu', 'cortex-a53', '/atlas']
    with subprocess.Popen([driver, '--pipe'], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as db:
        try:
            subprocess.run(command, stdin=db.stdout, stdout=db.stdin, check=True, timeout=15)
        finally:
            db.stdin.close()
        if db.wait(timeout=5):
            raise RuntimeError('SQLite driver failed')
print('Passed: SQLite migration, 10,021 trips, keyset paging, filtering, edits, recovery and conflicts')
