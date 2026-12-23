# SPDX-License-Identifier: Apache-2.0
"""Drive an actual Rattle model and Android recorder with a deterministic frame clock."""
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

TESTS = Path(__file__).resolve().parent
sys.path.insert(0, str(TESTS.parent))
import apk


with TemporaryDirectory() as folder:
    work = Path(folder)
    arm = apk.arm64
    dev = arm.dev
    graph = list(arm.sources(apk.ROOT, '//sdk/ui:ui', False, scalar=True))
    ui = graph[-1][0]
    app = dev.Target('', 'app')
    entry, renderer, native = apk.runtime_graph('vulkan')
    graph.append((app, '/standalone.rt', [dev.CORE, dev.STD, ui]))
    graph.append((entry[0], '/src/ports/android/src/entry.rt', [dev.CORE, dev.STD, ui, app]))
    graph.extend([renderer, native])
    command, bodies = arm.prepare_link(apk.ROOT, graph, 'aarch64-obj-opt', work,
                                       source_file=TESTS / 'animation.rt', combined=True)
    apk.run(*command, *bodies)
    exe = work / 'animation'
    apk.run(apk.clang(apk.ARM), '-std=gnu23', '-O2', '-Wall', '-Wextra', '-Werror', '-static', '-DNATIVE_ACTIVITY',
            '-I', apk.NDK_ROOT / 'sources/android/native_app_glue', TESTS / 'animation.c', work / 'program',
            '-Wl,--wrap=rattle_alloc,--wrap=rattle_realloc',
            apk.PORT / 'bridge.c', '-o', exe)
    subprocess.run(dev.SANDBOX + ['--ro-bind', shutil.which('qemu-aarch64-static'), '/qemu',
                                 '--ro-bind', exe, '/animation', '/qemu', '-cpu', 'cortex-a53', '/animation'],
                   check=True, timeout=10)
