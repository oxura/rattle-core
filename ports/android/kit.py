# SPDX-License-Identifier: Apache-2.0
"""Build the ARM64 host DSOs on the release machine. No sample app is linked."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import sys

# Import the staged tools rather than the checkout's compiler configuration.
sys.path.insert(0, 'ports/android')
import apk


def package():
    out = apk.KIT
    out.mkdir()
    glue = apk.NDK_ROOT / 'sources/android/native_app_glue'
    shutil.copyfile(glue / 'NOTICE', out / 'NOTICE.android_native_app_glue')
    apk.compile_spirv(out)
    cc = [apk.CLANG, apk.target(apk.ARM), '-O2', '-fPIC', '-I', glue]
    port = apk.PORT
    with TemporaryDirectory() as scratch:
        work = Path(scratch)
        apk.run(*cc, '-DNDEBUG', '-DANativeActivity_onCreate=rattle_glue_start', '-c',
                glue / 'android_native_app_glue.c', '-o', work / 'glue.o')
        cc.extend(['-Wall', '-Wextra', '-Werror'])
        # Export only the allocator pair from the bridge, never a model entry.
        apk.run(*cc, '-DNATIVE_ACTIVITY', '-DRATTLE_REPORT', '-c', port / 'bridge.c', '-o', work / 'bridge.o')
        for name, flags in [('app', ['-DRATTLE_APP']), ('hot', ['-DRATTLE_APP', '-DRATTLE_HOT']),
                            ('update', ['-DRATTLE_UPDATE'])]:
            apk.run(*cc, *flags, '-fvisibility=hidden', '-c', port / 'kit.c',
                    '-o', out / (name + '.o'))

        def host(variant):
            backend, hot = variant
            folder = out / (backend + ('-hot' if hot else ''))
            folder.mkdir()
            flags = ['-DRATTLE_KIT', '-DANativeActivity_onCreate=rattle_begin', '-fvisibility=hidden']
            sources = ['activity.c', 'masks.c', 'editor.c', 'images.c', 'jobs.c', 'kit.c']
            graphics = ['-lGLESv3', '-lEGL']
            if hot:
                flags.append('-DRATTLE_HOT')
                sources.append('reload.c')
            if backend == 'vulkan':
                flags.append('-DRATTLE_VULKAN')
                sources.append('vulkan.c')
                graphics = ['-lvulkan']
            apk.run(*cc, *flags, '-shared', '-s', '-Wl,-soname,librattle_host.so,-z,defs,-z,max-page-size=16384',
                    '-Wl,--wrap=write,-z,now,-z,relro,--build-id=sha1,--icf=safe,--pack-dyn-relocs=android',
                    out.parent / (backend + '.o'), work / 'glue.o', work / 'bridge.o',
                    *(port / name for name in sources), '-ljnigraphics', '-lz', *graphics, '-landroid', '-llog',
                    '-o', folder / 'librattle_host.so')

        with ThreadPoolExecutor(max_workers=4) as pool:
            for _ in pool.map(host, [(b, hot) for b in ('gpu', 'vulkan') for hot in (False, True)]):
                pass
    apk.HOST_STAMP.write_text(apk.host_digest() + '\n')


if __name__ == '__main__':
    apk.package_runtimes()
    package()
