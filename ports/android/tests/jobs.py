# SPDX-License-Identifier: Apache-2.0
"""Exercise Rattle workers with static Bionic under QEMU, without an AVD or JVM."""
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

TESTS = Path(__file__).resolve().parent
sys.path.insert(0, str(TESTS.parent))
import apk


def run(work):
    arm = apk.arm64
    dev = arm.dev
    graph = list(arm.sources(apk.ROOT, '//sdk/ui:ui', False, scalar=True))
    ui = graph[-1][0]
    app = dev.Target('', 'app')
    graph.append((app, '/standalone.rt', [dev.CORE, dev.STD, ui]))
    graph.append((dev.Target('', 'android_entry'), '/src/ports/android/src/entry.rt', [dev.CORE, dev.STD, ui, app]))
    command, bodies = arm.prepare_link(apk.ROOT, graph, 'aarch64-obj-opt', work,
                                      source_file=TESTS / 'jobs.rt', combined=True)
    apk.run(*command, *bodies)
    apk.run(apk.clang(apk.ARM), '-O2', '-Wall', '-Wextra', '-Werror', '-ffunction-sections', '-Wl,--gc-sections',
            '-static', '-DNATIVE_ACTIVITY', '-I', apk.NDK_ROOT / 'sources/android/native_app_glue',
            TESTS / 'jobs.c', work / 'program', apk.PORT / 'bridge.c', '-o', work / 'jobs')
    command = dev.SANDBOX + ['--ro-bind', shutil.which('qemu-aarch64-static'), '/qemu',
                             '--ro-bind', work / 'jobs', '/jobs', '/qemu', '-cpu', 'cortex-a53', '/jobs']
    subprocess.run(command, check=True, timeout=10)


with TemporaryDirectory() as folder:
    run(Path(folder))
print('Passed: worker cancellation, group and lane replacement, page exit, DB ordering, hot safety and shutdown')
