# SPDX-License-Identifier: Apache-2.0
"""Exercise the Android recorder and texture cache under QEMU, without a GPU or AVD."""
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
    # Both native backends receive the same packed stream. Observe it at the
    # Vulkan FFI, after the real page reader, cache, culling and geometry packer.
    command, bodies = apk.arm64.prepare_link(apk.ROOT, apk.runtime_graph('vulkan'), 'aarch64-obj-opt',
                                            work, combined=True)
    apk.run(*command, *bodies)
    obj = work / 'recorder.o'
    (work / 'program').replace(obj)
    exe = work / 'render'
    apk.run(apk.clang(apk.ARM), '-std=gnu23', '-O2', '-Wall', '-Wextra', '-Werror', '-static', '-DNATIVE_ACTIVITY',
            '-DRATTLE_VULKAN', '-I', apk.NDK_ROOT / 'sources/android/native_app_glue', '-ffunction-sections',
            '-Wl,--gc-sections,--wrap=rattle_images,--wrap=rattle_images_close,--wrap=rattle_alloc,--wrap=rattle_realloc,--wrap=rattle_free',
            TESTS / 'render.c', obj, apk.PORT / 'bridge.c', '-o', exe)
    sandbox = apk.arm64.dev.SANDBOX + ['--ro-bind', shutil.which('qemu-aarch64-static'), '/qemu',
                                      '--ro-bind', exe, '/render', '/qemu', '-cpu', 'cortex-a53', '/render']
    subprocess.run(sandbox, check=True, timeout=10)
