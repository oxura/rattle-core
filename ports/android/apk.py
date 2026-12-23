#!/usr/bin/env -S python3 -E -s -S -B
# SPDX-License-Identifier: Apache-2.0
"""Build a local 64-bit Android test APK. No network, Gradle, installation or release keys."""

import argparse
import base64
import hashlib
import os
import re
import shutil
import struct
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, contextmanager, nullcontext
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

import app_files
import incremental
import relink

PORT = Path(__file__).resolve().parent
ROOT = PORT.parents[1]
OUT = ROOT / 'build/android'
ARM = 'arm64-v8a'
X64 = 'x86_64'
TRIPLES = {ARM: 'aarch64', X64: 'x86_64'}
WINDOWS = os.name == 'nt'
EXE = '.exe' if WINDOWS else ''
HOST = 'windows-x86_64' if WINDOWS else 'linux-x86_64'
HOME = Path(os.getenv('LOCALAPPDATA', Path.home() / 'AppData/Local')) if WINDOWS else Path.home()
SDK = Path(os.getenv('ANDROID_HOME') or HOME / 'Android/Sdk').resolve()
TOOLS = SDK / 'build-tools/36.0.0'
NDK_ROOT = SDK / 'ndk/28.2.13676358'
NDK = NDK_ROOT / 'toolchains/llvm/prebuilt' / HOST / 'bin'
CLANG = NDK / ('clang' + EXE)
LD = NDK / ('ld.lld' + EXE)
GLSLC = NDK_ROOT / 'shader-tools' / HOST / ('glslc' + EXE)
ADB = SDK / 'platform-tools' / ('adb' + EXE)
AAPT2 = TOOLS / ('aapt2' + EXE)
ZIPALIGN = TOOLS / ('zipalign' + EXE)
APKSIGNER = TOOLS / 'lib/apksigner.jar'
D8 = TOOLS / 'lib/d8.jar'
ANDROID = SDK / 'platforms/android-36/android.jar'
KIT_LD = TOOLS / 'lld-bin' / ('lld' + EXE)
KIT = ROOT / 'sdk/android/host'
PACKAGED = KIT.parent.is_dir()
HOST_STAMP = KIT.parent / 'host.sha256'
TEXT_ROOT = OUT
DEVICE = {'camera': 1, 'gallery': 2, 'notifications': 4, 'location': 8, 'maps': 16, 'accessibility': 32, 'haptics': 64, 'rich_text': 128, 'documents': 256}
BRIDGE = [PORT / 'src/DeviceActivity.java', PORT / 'src/SceneAccess.java', PORT / 'src/EditTools.java']
CAPABILITIES = frozenset(('sqlite', 'internet', 'cleartext', *DEVICE))
sys.path.insert(0, str(ROOT / 'ports/arm64'))
import build as arm64


def jdk(command):
    if WINDOWS and os.getenv('JAVA_HOME'):
        path = Path(os.environ['JAVA_HOME']) / 'bin' / (command + EXE)
        if not path.is_file():
            raise ValueError(f'missing {path}; check JAVA_HOME points to a JDK (17 or later)')
        return path
    path = shutil.which(command + EXE)
    if not path:
        raise ValueError(f'missing {command}; install a JDK (17 or later) and add its bin directory to PATH')
    return Path(path)


def capabilities(config):
    for key in CAPABILITIES & config.keys():
        if type(config[key]) is not bool:
            raise ValueError(f'{key} must be a boolean')
    if config.get('cleartext') and not config.get('internet'):
        raise ValueError('cleartext requires internet = true')
    return frozenset(key for key in CAPABILITIES if config.get(key))


def activity_class(features):
    return 'org.oxura.rattle.DeviceActivity' if not DEVICE.keys().isdisjoint(features) else 'android.app.NativeActivity'


def clang(abi, api=26):
    return NDK / (f'{TRIPLES[abi]}-linux-android{api}-clang' + ('.cmd' if WINDOWS else ''))


def target(abi, api=26):
    # Invoke Clang itself, not a shell or cmd.exe driver. This also preserves
    # quoted C definitions and project paths containing spaces on Windows.
    return f'--target={TRIPLES[abi]}-linux-android{api}'


def text_dir(abi):
    return TEXT_ROOT / ('text' if abi == ARM else 'text-x86_64')


def text_libraries(abi):
    root = text_dir(abi)
    return ['-Wl,--gc-sections,--exclude-libs,ALL', root / 'harfbuzz.o', root / 'bidi.o', root / 'libfreetype.a', '-lm']


def text_flags(abi):
    return ['-DRATTLE_NATIVE_TEXT', '-I', text_dir(abi) / 'include', PORT / 'text.c', *text_libraries(abi)]


def apk_suffix(abi, activity, llvm, native_text, vulkan=False):
    suffix = '-native' if activity else ''
    if llvm:
        suffix += '-llvm'
    if native_text:
        suffix += '-text'
    if vulkan:
        suffix += '-vulkan'
    return suffix if abi == ARM else suffix + '-' + abi


def run(*command):
    subprocess.run(command, check=True)


def llvm_object(tool, abi, name, bodies, folder, imports, obj, optimize, session):
    # Translate exactly the inputs checked by the direct linker's import pass.
    dev = arm64.dev
    box = dev.SANDBOX + ['--ro-bind', '/usr', '/usr', '--ro-bind', '/lib', '/lib',
                         '--ro-bind', '/lib64', '/lib64', '--ro-bind', tool, '/translate',
                         '--ro-bind', dev.SDK / 'lib', '/sdk/lib', '--ro-bind', dev.ANDROID_STD, arm64.ANDROID_BODY,
                         '--bind', folder, '/work',
                         '--chdir', '/work']
    # The translator can report unsupported MIR on stderr even on exit 0.
    mode = 'android-ir' if abi == ARM else 'android-x86_64-ir'
    dest = folder / ('app.ll' if optimize else 'ir')
    if not optimize:
        # A shorter program may emit fewer modules than the previous edit.
        if dest.exists():
            shutil.rmtree(dest)
        dest.mkdir()
    args = [name, dest.name, *bodies]
    if session:
        session.translate(box + ['/translate', mode + '-watch', *args])
    else:
        result = subprocess.run(box + ['/translate', mode, *args], stderr=subprocess.PIPE, text=True, timeout=60)
        if result.returncode or result.stderr:
            raise ValueError(f'LLVM translation failed for {abi}; check llvm.patch\n{result.stderr.strip()}')
    if optimize:
        run(clang(abi), '-O2', '-fPIC', '-Werror', '-c', dest, '-o', obj)
    else:
        # The translator emits the data and declarations separately. Keep an
        # object only if Clang's complete input is identical, not just its name.
        parts = incremental.Objects(session.platform / 'ir' if session else None, [Path(__file__)])
        flags = [target(abi), '-O0', '-fPIC', '-Werror']

        def emit(source):
            part = source.with_suffix('.o')
            with parts.compiling(part, tools=[CLANG], flags=flags, inputs=[source]) as needed:
                if needed:
                    run(CLANG, *flags, '-c', source, '-o', part)
            return part

        with ThreadPoolExecutor(max_workers=4) as workers:
            objects = list(workers.map(emit, sorted(dest.glob('*.ll'))))
        run(LD, '-r', *objects, '-o', obj)
    # Do not let an unmapped translator shim silently bind to a symbol in
    # an extension library. Optimization can legitimately remove imports.
    mapping = dict(line.split() for line in imports.read_text().splitlines())
    symbols = subprocess.check_output([NDK / 'llvm-nm', '--undefined-only', '--just-symbol-name', obj], text=True)
    missing = {s for s in symbols.splitlines() if s.startswith('rattle_shim_')} - mapping.keys()
    if missing:
        raise ValueError(f'no Rattle crossing for LLVM import: {", ".join(sorted(missing))}')
    run(NDK / 'llvm-objcopy', '--redefine-syms', imports, obj)
    return obj


def runtime_graph(backend):
    dev = arm64.dev
    entry, gpu = dev.Target('', 'android_entry'), dev.Target('', 'scene_gpu')
    return [(entry, '/src/ports/android/src/model.rt', [dev.CORE, dev.STD]),
            (gpu, f'/src/ports/android/src/{backend}.rt', [dev.CORE, dev.STD]),
            (dev.Target('', 'native_activity'), '/src/ports/android/src/native.rt', [dev.CORE, dev.STD, entry, gpu])]


def runtime_digest(obj, linker=arm64.LINKER):
    # Portable SDK object, not a mutable build cache. Match both the shipped
    # bytes and their sources even if the user modifies an unpacked SDK.
    digest = hashlib.sha256()
    dev = arm64.dev
    for path in [obj, Path(__file__), Path(arm64.__file__), linker,
                 arm64.OUT / 'listings.rt', dev.ANDROID_STD, *sorted((dev.SDK / 'lib').glob('*.rt[ibc]')),
                 *sorted((PORT / 'src').rglob('*.rt'))]:
        digest.update(os.fsencode(path.name) + b'\0')
        digest.update(incremental.digest(path))
    return digest.hexdigest()


def ui_prefix(folder, graph):
    dest = ROOT / 'sdk/android'
    stamp = dest / 'ui.sha256'
    if not stamp.is_file():
        return 0
    try:
        if stamp.read_text().strip() != arm64.dev.android_ui_digest():
            return 0
    except FileNotFoundError:
        return 0
    for label, _, _ in graph:
        for ext in ('.rti', '.rtc', '.rtb'):
            name = label.name + ext
            shutil.copyfile(dest / name, folder / name)
    return len(graph)


def package_runtimes():
    dest = ROOT / 'sdk/android'
    dest.mkdir()
    # Ship immutable UI interfaces, layouts and MIR alongside the renderer.
    # The final entry crate depends on the application and is always rebuilt.
    graph = list(arm64.sources(ROOT, '//sdk/ui:ui', False, scalar=True))
    with TemporaryDirectory(dir=dest) as folder:
        stage = Path(folder)
        arm64.prepare_link(ROOT, graph + [runtime_graph('gpu')[0]], 'aarch64-model', stage, combined=True)
        for label, _, _ in graph:
            for suffix in ('.rti', '.rtc', '.rtb'):
                (stage / (label.name + suffix)).replace(dest / (label.name + suffix))
    (dest / 'ui.sha256').write_text(arm64.dev.android_ui_digest() + '\n')
    # Compile Android callbacks once per kit, not once per user's first build.
    # The bridge has no generated resources, project name or app permissions.
    OUT.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=dest) as folder:
        dex = runtime_dex(Path(folder))
    (dest / 'device.dex').write_bytes(dex)
    (dest / 'device.sha256').write_text(bridge_digest(dex) + '\n')
    (OUT / 'device.cache').unlink()
    for backend in ('gpu', 'vulkan'):
        obj = dest / (backend + '.o')
        with TemporaryDirectory(dir=dest) as folder:
            command, bodies = arm64.prepare_link(ROOT, runtime_graph(backend), 'aarch64-obj-opt', Path(folder),
                                                 combined=True)
            run(*command, *bodies)
            (Path(folder) / 'program').replace(obj)
        obj.with_suffix('.sha256').write_text(runtime_digest(obj) + '\n')


def host_files():
    return sorted(p for p in KIT.rglob('*') if p.is_file())


def host_digest():
    inputs = [*host_files(), Path(__file__), *PORT.glob('*.c'), *PORT.glob('*.h'),
              *(PORT / 'src').glob('*.rt'), *(PORT / 'res/raw').glob('*.glsl')]
    return arm64.dev._digest(sorted(inputs, key=lambda path: path.as_posix())).hex()


def check_host():
    if not HOST_STAMP.is_file() or HOST_STAMP.read_text().strip() != host_digest():
        raise ValueError('packaged Android host has changed; reinstall the SDK or build from source')


def link_kit(work, obj, backend, hot, session, release):
    # Build Tools 36 includes an ELF linker on both hosts. Only the tiny
    # application entry and Rattle model are linked per app. The second DSO
    # carries the platform imports, renderer and Android lifecycle code.
    update = hot and hot.device
    host = KIT / (backend + ('-hot' if hot else '')) / 'librattle_host.so'
    name = 'librattle-update.so' if update else 'librattle.so'
    entry = 'update.o' if update else 'hot.o' if hot else 'app.o'
    lib = work / name
    command = [KIT_LD, '-flavor', 'gnu', '-m', 'aarch64linux', '-shared', '--no-threads', '-s',
               '-z', 'defs', '-z', 'now', '-z', 'relro', '-z', 'noexecstack', '-z', 'max-page-size=16384',
               '--soname=' + name, '--pack-dyn-relocs=android', '--wrap=write',
               KIT / entry, obj, host, '-o', lib]
    if update:
        command.append('--gc-sections')
    elif hot:
        # The channel belongs to this install only, never to a shared SDK.
        (work / 'channel').write_bytes(hot.channel.encode('ascii') + b'\0')
        command.extend(['-b', 'binary', 'channel'])
    if release:
        subprocess.run([*command, '--icf=safe', '--build-id=sha1'], cwd=work, check=True)
    else:
        def invoke():
            # LLD 9 predates AArch64 relaxation and the --no-relax flag.
            subprocess.run([*command, '--icf=none', '--build-id=0x' + '00' * 20], cwd=work, check=True)
        relink.link(session if not hot or update else None, obj, lib, invoke)
    return [lib] if update else [lib, host]


def native(work, project, probe, optimize, c_sources=(), *, activity=False, llvm=None, native_text=False, abi=ARM,
           vulkan=False, cache=False, split=False, session=None, hot=None, app_tree=False, features=(),
           portable=False, release=False):
    dev = arm64.dev
    # A low-level probe must always exercise both emitters, never a saved object.
    cached = cache and activity and not probe and not c_sources and project.is_file()
    variant = abi + apk_suffix(ARM, activity, llvm, native_text, vulkan)
    if hot:
        variant += '-hot'
    if hot and hot.device:
        # Updates have no reason to queue behind unrelated APK builds. All
        # mutable inputs (including the entry crate cache) must be private.
        cached = cached and session is not None
        objects_dir = session.platform / 'updates' if cached else None
    else:
        objects_dir = OUT / 'objects' / variant if cached else None
    scripts = (Path(__file__), Path(incremental.__file__), Path(arm64.__file__))
    open_cache = session.cache if session else incremental.Objects
    cache_files = open_cache(objects_dir, scripts)
    ui = dev._label('//sdk/ui:ui')
    standalone = project if project.is_file() else None
    if standalone:
        app = dev.Target('', 'app')
        if session and session.ui is not None:
            units = list(session.ui)
        else:
            units = list(arm64.sources(ROOT, str(ui), False, scalar=True))
            if session:
                session.ui = tuple(units)
        if app_tree:
            standalone = project.parent
        units.append((app, '/app/main.rt' if app_tree else '/standalone.rt', [dev.CORE, dev.STD, ui]))
    else:
        app = dev.Target(project.relative_to(ROOT).as_posix(), 'app')
        units = list(arm64.sources(ROOT, str(app), False, scalar=True))
        if ui not in units[-1][2]:
            raise ValueError(f'{app} must depend on {ui}')
    backend = 'vulkan' if vulkan else 'gpu'
    model, renderer, activity_root = runtime_graph(backend)
    units.append((model[0], '/src/ports/android/src/entry.rt', [dev.CORE, dev.STD, ui, app]))
    emission = 'aarch64-obj-opt' if optimize else 'aarch64-obj'
    cc = target(abi)
    flags = ['-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-fvisibility=hidden']

    def compile_units(graph, folder, source=None, backend=llvm, *, model_only=False):
        mode = emission
        if backend:
            mode = 'aarch64-llvm-imports'
        elif model_only:
            # The portable host is prebuilt, but Release still sees the
            # complete app, UI and model graph for MIR specialization.
            mode = 'aarch64-model-opt' if release else 'aarch64-startup' if hot else 'aarch64-model'
        # The two programs use different android_entry roots and must not
        # evict or race each other's frontend records.
        sdk_cache = None
        if cached:
            sdk_cache = open_cache(objects_dir / graph[-1][0].name, scripts)
        compiler = session if model_only else None
        snapshot = None
        if compiler:
            folder = compiler.work
            if not backend and source == compiler.sources.folder:
                snapshot = (mode, compiler.sources.snapshot())
                if snapshot in compiler.models:
                    if os.getenv('RATTLE_BUILD_STATS'):
                        print('reused checked model', file=sys.stderr)
                    return compiler.models[snapshot]
        prefix = 0
        if model_only and source and not (compiler and compiler.process):
            prefix = ui_prefix(folder, graph[:-2])
        command, bodies = arm64.prepare_link(ROOT, graph, mode, folder, source_file=source,
                                             sdk_cache=sdk_cache, session=compiler, combined=True, prefix=prefix)
        obj = folder / ('model.o' if model_only else 'renderer.o' if split else 'app.o')
        if compiler:
            # F always checks edits, but only I materializes the translator's
            # app.rtb. Direct emission does not need the disk cache inputs.
            compiler.link(bool(backend), bool(hot))
            if not backend:
                program = folder / 'program'
                if snapshot is not None:
                    return compiler.remember(snapshot, program)
                program.replace(obj)
                return obj
        paths = [dev.ANDROID_STD if path == arm64.ANDROID_BODY else
                 dev.SDK / path.removeprefix('/sdk/') if path.startswith('/sdk/') else folder / path
                 for path in bodies]
        tools = [arm64.LINKER]
        if backend:
            tools.extend([backend, clang(abi), CLANG, NDK / 'llvm-nm', NDK / 'llvm-objcopy'])
            if model_only:
                tools.append(LD)
        flags = [abi, mode, graph[-1][0].name, obj.name, *bodies]

        def fingerprint(path):
            if compiler and (path.parent == dev.SDK / 'lib' or path == dev.ANDROID_STD):
                return compiler.sdk_digest(path)
            return incremental.digest(path)

        with cache_files.compiling(obj, tools=tools, flags=flags, inputs=paths, fingerprint=fingerprint) as needed:
            if needed:
                if not compiler:
                    run(*command, *bodies)
                program = folder / 'program'
                if backend:
                    llvm_object(backend, abi, graph[-1][0].name, bodies, folder, program, obj, not model_only, compiler)
                    if model_only:
                        entry_name = 'rattle_startup' if hot else 'rattle_model'
                        run(NDK / 'llvm-objcopy', '--redefine-sym', f'rattle_entry={entry_name}', obj)
                else:
                    program.replace(obj)
        return obj

    if portable:
        obj = compile_units(units, work, standalone, model_only=True)
        return link_kit(work, obj, backend, hot, session, release)

    def shared(name, *inputs, model=None):
        lib = work / name
        linker = target(abi, 29) if native_text else cc
        graphics = ['-lvulkan'] if vulkan else ['-lGLESv3', '-lEGL']
        # For small split builds, starting LLD's worker pool costs more than
        # the link itself. Leave larger (including native text) links alone.
        scheduling = ['-Wl,--threads=1'] if split and not native_text else []
        direct = split and not llvm and not native_text
        policy = '--build-id=0x' + '00' * 20 + ',--no-relax,--icf=none' if direct else '--build-id=sha1,--icf=safe'

        def invoke():
            run(CLANG, linker, '-shared', *scheduling, *(['-Wl,--wrap=write'] if host_bridge else []),
                f'-Wl,-soname,{name},-z,defs,-z,max-page-size=16384,-z,now,-z,relro',
                f'-Wl,{policy},--pack-dyn-relocs=android', '-s', *flags, *inputs, '-Wl,--as-needed',
                *graphics, '-landroid', '-llog', '-o', lib)

        if direct:
            # The initial --hot APK includes the renderer. Its layout cannot
            # be used for the model-only DSOs sent to the running process.
            owner = session if not hot or hot.device else None
            relink.link(owner, model, lib, invoke)
        else:
            invoke()
        return lib

    def extensions(folder, arch):
        objects = []
        for i, source in enumerate([PORT / 'bridge.c', *c_sources]):
            obj = folder / f'extension{i}.o'
            defines = ['-DNATIVE_ACTIVITY'] if activity and not i else []
            run(CLANG, target(arch), *flags, *defines, '-c', source, '-o', obj)
            objects.append(obj)
        return objects

    # Standalone activities can compile the C bridge alongside their platform
    # sources. Probes also consume these objects before the platform is built.
    host_bridge = activity and not probe and not c_sources
    if not host_bridge:
        objects = extensions(work, abi)
        adapters = []
        if llvm:
            adapter = work / 'llvm.o'
            run(CLANG, cc, *flags, '-c', PORT / 'llvm.c', '-o', adapter)
            adapters.append(adapter)
        support = [*objects, *adapters]
    if not activity or probe:
        model = compile_units(units, work, standalone)
    if probe:
        def exercise(arch, obj, libraries, output=None):
            test = obj.parent / 'probe'
            defines = ['-DRATTLE_COMPARE'] if llvm else []
            run(clang(arch), '-O2', '-static', *defines, probe, obj, *libraries, '-o', test)
            # A static x86-64 Bionic probe runs on the Linux build host.
            # Keep it in the same isolated sandbox as the ARM64 reference.
            command = dev.SANDBOX + ['--ro-bind', test, '/test']
            if arch == ARM:
                command.extend(['--ro-bind', shutil.which('qemu-aarch64-static'), '/qemu',
                                '/qemu', '-cpu', 'cortex-a53'])
            subprocess.run([*command, '/test'], stdout=output, check=True, timeout=20)
        if llvm:
            direct = work / 'reference'
            direct.mkdir()
            baseline = compile_units(units, direct, standalone, backend=None)
            # A full warehouse run emits hundreds of thousands of frames.
            with (work / 'llvm.out').open('w+b') as a, (work / 'direct.out').open('w+b') as b:
                exercise(abi, model, support, a)
                exercise(ARM, baseline, objects if abi == ARM else extensions(direct, ARM), b)
                a.seek(0)
                b.seek(0)
                offset = 0
                while True:
                    left, right = a.read(65536), b.read(65536)
                    if left != right:
                        offset += next((i for i, (x, y) in enumerate(zip(left, right)) if x != y),
                                       min(len(left), len(right)))
                        raise ValueError(f'LLVM and direct probe outputs differ at byte {offset}')
                    if not left:
                        break
                    offset += len(left)
            print(f'Passed: {probe} with both backends ({offset} identical output bytes)')
        else:
            exercise(abi, model, objects)
            print(f'Passed: {probe} with the application model')

    platform_dir = session.platform if session else work
    draw = platform_dir / 'draw'
    draw.mkdir(exist_ok=True)
    if activity:
        if split:
            # The debug host crosses the same four-word boundary as a model
            # probe. A model edit no longer regenerates the renderer or looper.
            model_graph = units
            units = [model]
        units.extend([renderer, activity_root])
        glue = NDK_ROOT / 'sources/android/native_app_glue'
        sources = [glue / 'android_native_app_glue.c', PORT / 'activity.c', PORT / 'masks.c',
                   PORT / 'editor.c', PORT / 'images.c', PORT / 'jobs.c']
        defines = ['-I', glue]
        mask = sum(DEVICE.get(name, 0) for name in features)
        if mask:
            defines.append(f'-DRATTLE_DEVICE={mask}')
            sources.append(PORT / 'device.c')
        if 'sqlite' in features:
            defines.append('-DRATTLE_SQLITE')
            sources.append(PORT / 'database.c')
        if 'internet' in features:
            defines.append('-DRATTLE_HTTP')
            sources.append(PORT / 'http.c')
        if 'cleartext' in features:
            defines.append('-DRATTLE_CLEARTEXT')
        if host_bridge:
            bridge = [PORT / 'bridge.c']
            if llvm:
                bridge.append(PORT / 'llvm.c')
            if split:
                sources.extend(bridge)
        if hot:
            defines.append('-DRATTLE_HOT')
            sources.append(PORT / 'reload.c')
        if vulkan:
            defines.append('-DRATTLE_VULKAN')
            sources.append(PORT / 'vulkan.c')
        text = []
        if native_text:
            defines.extend(['-DRATTLE_NATIVE_TEXT', '-I', text_dir(abi) / 'include'])
            sources.append(PORT / 'text.c')
            text = text_libraries(abi)

        def host_object(path):
            if path.parent == glue:
                compiler = cc
                options = ['-O2', '-fPIC', '-fvisibility=hidden']
                headers = ['-DNDEBUG', '-DANativeActivity_onCreate=rattle_glue_start', '-I', glue]
            else:
                compiler = target(abi, 29) if native_text else cc
                options, headers = flags, defines
                if path.name in ('bridge.c', 'llvm.c'):
                    compiler = cc
                    headers = ['-DNATIVE_ACTIVITY', '-DRATTLE_REPORT'] if path.name == 'bridge.c' else []
                    if hot and path.name == 'bridge.c':
                        headers.append('-DRATTLE_HOT')
                elif path.name == 'reload.c':
                    headers = [*defines, f'-DRATTLE_CHANNEL="{hot.channel}"']
            obj = platform_dir / (path.stem + '.o')
            if not cached:
                run(CLANG, compiler, *options, *headers, '-c', path, '-o', obj)
                return obj
            # Hash and compile exactly the same preprocessed bytes, including
            # transitive NDK headers, target macros and any include overrides.
            source = obj.with_suffix('.i')
            run(CLANG, compiler, *options, *headers, '-E', path, '-o', source)
            with cache_files.compiling(obj, tools=[CLANG], flags=[compiler, *options, *headers],
                                       inputs=[source]) as needed:
                if needed:
                    run(CLANG, compiler, *options, '-x', 'cpp-output', '-c', source, '-o', obj)
            return obj

        if hot and hot.device:
            # No renderer, packaging or signing on this path.
            if session:
                adapters = [obj for obj in session.host[1] if obj.name in ('bridge.o', 'llvm.o')]
            else:
                adapters = [host_object(PORT / 'bridge.c')]
                if llvm:
                    adapters.append(host_object(PORT / 'llvm.c'))
            obj = compile_units(model_graph, work, standalone, model_only=True)
            # A direct update has no constructors or TLS. Omit CRT finalizers
            # and discard unreachable sections, including unused allocator
            # statics. A live writable segment still prevents code reuse.
            startup = ['-nostartfiles', '-Wl,--gc-sections'] if not llvm and not native_text else []
            return [shared('librattle-update.so', obj, *adapters, *startup, '-Wl,-Bsymbolic', model=obj)]

        if session and session.host:
            code, objects = session.host
            glue_obj, *platform = objects
            support = [compile_units(model_graph, work, standalone, model_only=True)]
        else:
            def runtime():
                obj = ROOT / 'sdk/android' / (backend + '.o')
                checksum = obj.with_suffix('.sha256')
                if not llvm and abi == ARM and optimize and obj.is_file() and checksum.is_file():
                    if checksum.read_text().strip() == runtime_digest(obj):
                        return obj
                return compile_units(units, draw)

            with ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 4)) as workers:
                if split:
                    fixed = workers.submit(runtime)
                elif host_bridge:
                    # Keep the release link order, but reuse the same checked
                    # objects as debug instead of serially rebuilding them.
                    support = workers.map(host_object, bridge)
                host = workers.map(host_object, sources)
                if split:
                    support = [compile_units(model_graph, work, standalone, model_only=True)]
                    code = fixed.result()
                else:
                    code = compile_units(units, draw, standalone)
                glue_obj, *platform = host
            if session:
                session.host = code, [glue_obj, *platform]
        return [shared('librattle.so', code, *support, glue_obj, *platform, *text, '-ljnigraphics', '-lz',
                       model=support[0] if split else None)]

    # Keep EGL out of the startup path of ordinary widget applications.
    return [shared('librattle.so', model, *support),
            shared('libscene.so', compile_units([renderer], draw), *adapters, PORT / 'gpu.c')]


def bridge_digest(data):
    return hashlib.sha256(b''.join(incremental.digest(path) for path in BRIDGE) + data).hexdigest()


def runtime_dex(work, resources=None):
    # The widget host and the optional NativeActivity callback bridge
    # are disjoint. Ordinary native apps include neither.

    packaged = ROOT / 'sdk/android/device.dex'
    if resources is None and packaged.is_file() and packaged.with_suffix('.sha256').is_file():
        data = packaged.read_bytes()
        if bridge_digest(data) == packaged.with_suffix('.sha256').read_text().strip():
            return data
    sources = BRIDGE if resources is None else [
        *sorted(p for p in (PORT / 'src').glob('*.java') if p not in BRIDGE), resources]
    javac, java = jdk('javac').resolve(), jdk('java').resolve()
    digest = hashlib.sha256()
    for path in (Path(__file__), *sources, ANDROID, D8, java, javac, javac.parents[1] / 'release'):
        with path.open('rb') as file:
            digest.update(hashlib.file_digest(file, 'sha256').digest())
    key = digest.digest()
    cache = OUT / ('device.cache' if resources is None else 'runtime.cache')
    if cache.is_file():
        with cache.open('rb') as file:
            if file.read(32) == key:
                checksum = file.read(32)
                data = file.read()
                if checksum == hashlib.sha256(data).digest():
                    return data

    classes = work / 'classes'
    classes.mkdir()
    run(javac, '--release', '11', '-encoding', 'UTF-8', '-classpath', ANDROID, '-d', classes, *sources)
    run(java, '-Xmx2G', '-cp', D8, 'com.android.tools.r8.D8',
        '--release', '--lib', ANDROID, '--min-api', '26', '--output', work,
        *sorted(classes.rglob('*.class')))
    data = (work / 'classes.dex').read_bytes()
    # The project staging directory may be on another filesystem.
    with TemporaryDirectory(dir=OUT) as folder:
        temp = Path(folder) / cache.name
        with temp.open('wb') as file:
            file.write(key)
            file.write(hashlib.sha256(data).digest())
            file.write(data)
        temp.replace(cache)
    return data


def compile_spirv(work):
    assets = work / 'spirv'
    assets.mkdir()

    def compile_shader(stem):
        # Share the GLES sources. glslc defines VULKAN for this target.
        shader = (PORT / 'res/raw' / (stem + '.glsl')).read_bytes()
        stage = stem.split('_')[1]
        subprocess.run([GLSLC, '-O', '--target-env=vulkan1.0', '-fauto-map-locations',
                        '-fauto-bind-uniforms', '-fshader-stage=' + stage, '-o', assets / (stem + '.spv'), '-'],
                       input=shader.replace(b'#version 300 es', b'#version 310 es', 1), check=True)

    with ThreadPoolExecutor(max_workers=4) as workers:
        for _ in workers.map(compile_shader, ('scene_vert', 'scene_frag', 'blur_vert', 'blur_frag')):
            pass
    return assets


def image_assets(folder):
    if not folder.is_dir():
        raise ValueError(f'expected an image directory: {folder}')
    files = []
    for path in sorted(folder.iterdir()):
        if path.is_symlink() or not path.is_file() or not re.fullmatch(r'[A-Za-z0-9_-]+\.(?:png|jpe?g|webp)', path.name):
            raise ValueError(f'expected a PNG, JPEG or WebP file with a simple name: {path.name}')
        if len(path.name) > 96 or not 0 < path.stat().st_size <= 8 * 1024 * 1024:
            raise ValueError(f'image exceeds the 96-character or 8 MiB limit, or is empty: {path.name}')
        files.append(path)
    if not files:
        raise ValueError('empty image directory')
    return files


def resources_apk(work, name, package_id, activity, native_text, vulkan, version, cache, hot=False, features=()):
    unsigned = work / 'unsigned.apk'
    if cache:
        files = sorted(p for p in (PORT / 'res').rglob('*') if p.is_file())
        flags = [name, package_id, str(native_text), repr(version), str(hot), str(vulkan), *sorted(features),
                 *(p.relative_to(ROOT) for p in files)]
        tools = [AAPT2, ANDROID]
        if vulkan:
            if PACKAGED:
                files.extend(sorted((KIT / 'spirv').glob('*.spv')))
            else:
                tools.append(GLSLC)
        resources = incremental.Objects(OUT / 'objects', [Path(__file__), Path(incremental.__file__)])
        with resources.compiling(unsigned, tools=tools, flags=flags,
                                 inputs=[PORT / 'NativeManifest.xml', *files]) as needed:
            if needed:
                link_resources(work, unsigned, name, package_id, activity, native_text, vulkan, version, hot, features)
    else:
        link_resources(work, unsigned, name, package_id, activity, native_text, vulkan, version, hot, features)
    return unsigned


def link_resources(work, unsigned, name, package_id, activity, native_text, vulkan, version, hot, features):
    res, gen = work / 'resources.zip', work / 'gen'
    gen.mkdir()
    manifest = work / 'AndroidManifest.xml'
    template = PORT / ('NativeManifest.xml' if activity else manifest.name)
    xml = template.read_text().replace('@string/app_name', name.replace('-', ' ').title())
    permissions = []
    if not DEVICE.keys().isdisjoint(features):
        xml = xml.replace('android:hasCode="false"', 'android:hasCode="true"')
        xml = xml.replace('android:name="android.app.NativeActivity"',
                          f'android:name="{activity_class(features)}" android:configChanges="orientation|screenSize|keyboardHidden"')
        if 'camera' in features:
            xml = xml.replace('</application>', '<provider android:name="org.oxura.rattle.DeviceActivity$Capture" '
                              f'android:authorities="{package_id}.rattle.capture" android:exported="false" '
                              'android:grantUriPermissions="true"/>\n    </application>')
        if 'location' in features:
            permissions.extend(['ACCESS_COARSE_LOCATION', 'ACCESS_FINE_LOCATION'])
        if 'notifications' in features:
            permissions.append('POST_NOTIFICATIONS')
    if 'internet' in features:
        permissions.append('INTERNET')
        policy = 'true' if 'cleartext' in features else 'false'
        xml = xml.replace('<application ', f'<application android:usesCleartextTraffic="{policy}" ')
    for name in permissions:
        xml = xml.replace('<application ', f'<uses-permission android:name="android.permission.{name}"/>\n    <application ')
    if hot:
        xml = xml.replace('<application ', '<application android:debuggable="true" ', 1)
    if native_text:
        xml = xml.replace('android:minSdkVersion="26"', 'android:minSdkVersion="29"')
    if vulkan:
        xml = xml.replace('android:glEsVersion="0x00030000"',
                          'android:name="android.hardware.vulkan.version" android:version="4194304"')
    manifest.write_text(xml)
    resources = PORT / 'res'
    if activity:
        # The native host reads GLSL through AAssetManager, not generated R IDs.
        resources = work / 'res'
        shutil.copytree(PORT / 'res', resources, ignore=shutil.ignore_patterns('raw'))
    run(AAPT2, 'compile', '--dir', resources, '-o', res)
    shaders = PORT / 'res/raw'
    if vulkan:
        shaders = KIT / 'spirv' if PACKAGED else compile_spirv(work)
    options = ['-A', shaders, '--rename-resources-package', package_id] if activity else ['--java', gen]
    if version:
        code, label = version
        options.extend(['--replace-version', '--version-code', str(code), '--version-name', label])
    run(AAPT2, 'link', '-I', ANDROID, '--manifest', manifest,
        '--rename-manifest-package', package_id, '--custom-package', 'org.oxura.rattle',
        *options, '-o', unsigned, res)


@contextmanager
def debug_session(cache, *, watch=False, single=False):
    """Overlap keystore loading with compilation. Only local debug builds use this JVM."""
    java = jdk('java')
    jar = APKSIGNER
    source = PORT / 'DebugSigner.java'
    OUT.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=OUT) as folder, ExitStack() as session:
        def start():
            # The portable SDK ships the host tool, not a per-project class.
            classpath = PORT / 'DebugSigner.jar'
            packaged = classpath.is_file()
            if not packaged:
                javac = jdk('javac')
                classpath = folder
                classes = incremental.Objects(OUT / 'objects' if cache else None, [Path(__file__)])
                with classes.compiling(Path(folder) / 'DebugSigner.class', tools=[javac, jar],
                                       flags=['17'], inputs=[source]) as needed:
                    if needed:
                        run(javac, '-J-XX:TieredStopAtLevel=1', '-proc:none', '--release', '17',
                            '-cp', jar, '-d', folder, source)
            # C1 shortens a single invocation, but leaves signature checks
            # several times slower when the same process signs many APKs.
            vm = [] if watch else ['-XX:TieredStopAtLevel=1', '-XX:+UseSerialGC', '-Xms32m']
            # A jlink runtime may have no base archive. Requesting a
            # dynamic dump there aborts the VM before the signer starts.
            base = java.resolve().parents[1] / ('bin' if WINDOWS else 'lib') / 'server/classes.jsa'
            if packaged and not watch and base.is_file():
                # HotSpot shares class metadata, not an app or a running
                # signer. A different runtime or JAR must never reuse it.
                tools = [java, base, classpath, jar]
                key = hashlib.sha256(os.fsencode(repr([incremental.identity(p) for p in tools]))).hexdigest()
                archive = OUT / 'signer.jsa'
                stamp = OUT / 'signer.key'
                if archive.is_file() and stamp.is_file() and stamp.read_text() == key:
                    vm.extend(['-Xshare:auto', f'-XX:SharedArchiveFile={archive}'])
                else:
                    generated = Path(folder) / 'signer.jsa'

                    # Like CDS, prepare these host-only imports once in the
                    # installed SDK. Validate source hashes, not mtimes: two
                    # same-size edits in one second must not run stale code.
                    import py_compile
                    for module in (__file__, incremental.__file__, app_files.__file__, relink.__file__,
                                   arm64.__file__, arm64.dev.__file__):
                        py_compile.compile(module, invalidation_mode=py_compile.PycInvalidationMode.CHECKED_HASH)

                    def publish():
                        if generated.is_file() and generated.stat().st_size:
                            generated.replace(archive)
                            stamp.write_text(key)
                    session.callback(publish)
                    vm.extend(['-Xlog:disable', '-Xlog:all=warning:stderr', '-Xlog:cds*=error:stderr',
                               f'-XX:ArchiveClassesAtExit={generated}'])
            command = [java, *vm, '-cp', os.pathsep.join((str(classpath), str(jar))),
                       'DebugSigner', OUT / 'debug.p12']
            return session.enter_context(subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE))

        def sign(work):
            # A single-entry cache in the trusted SDK, never in the app tree.
            # Validate the full unsigned ZIP, signing inputs and signed bytes;
            # never consult the previous APK supplied by a project.
            if reuse:
                with signed.compiling(work / 'signed.apk', tools=[java, jar], flags=[],
                                      inputs=[work / 'unsigned.apk', OUT / 'debug.p12']) as needed:
                    if needed:
                        request(work)
            else:
                request(work)

        def request(work):
            worker = ready.result() if ready else start()
            worker.stdin.write(base64.b64encode(os.fsencode(work)) + b'\n')
            worker.stdin.flush()
            if worker.stdout.readline() not in (b'verified\n', b'verified\r\n'):
                raise RuntimeError('Android debug signer failed')

        # A clean build must not wait for javac before starting native code.
        # Join the starter before closing the child's pipes, even on compile errors.
        with ThreadPoolExecutor(max_workers=1) as starter:
            reuse = single and cache
            defer = False
            if reuse:
                helper = PORT / 'DebugSigner.jar'
                signed = incremental.Objects(OUT / 'objects', [Path(__file__), helper if helper.is_file() else source])
                previous = signed.directory / 'signed.apk.cache'
                # Only predict whether to overlap startup. A hit always requires
                # matching bytes, even for nested modules and restored mtimes.
                if previous.is_file() and Path('main.rt').is_file():
                    info = Path('main.rt').stat()
                    changed = info.st_mtime_ns if WINDOWS else info.st_ctime_ns
                    defer = changed <= previous.stat().st_mtime_ns
            ready = None if defer else starter.submit(start)
            yield sign


def create_debug_key():
    # The SDK lock serializes first use. Generate beside the destination:
    # the app may be on another filesystem and must never see a private key.
    with TemporaryDirectory(dir=OUT) as tmp:
        key = Path(tmp) / 'debug.p12'
        run(jdk('keytool'), '-genkeypair', '-keystore', key, '-storetype', 'PKCS12',
            '-alias', 'debug', '-storepass', 'android', '-keyalg', 'RSA', '-keysize', '2048',
            '-dname', 'CN=Rattle local debug', '-validity', '3650')
        key.replace(OUT / key.name)


def alignment_key(path):
    # zipalign -c checks data offsets, not CRCs or payloads. Reuse its
    # verdict only for an identical sequence of names, methods and offsets.
    # The extra field in a *local* header can differ from the directory.
    entries = []
    with path.open('rb') as file, ZipFile(file) as archive:
        for entry in archive.infolist():
            file.seek(entry.header_offset)
            header = file.read(30)
            if header[:4] != b'PK\x03\x04' or len(header) != 30:
                raise ValueError('invalid local APK header')
            name, extra = struct.unpack_from('<HH', header, 26)
            entries.append((entry.filename, entry.compress_type, entry.header_offset + 30 + name + extra))
    return entries


def package(work, libs, name, package_id, *, activity=False, llvm=False, native_text=False, abi=ARM,
            vulkan=False, images=(), release=False, signing=None, output=None, unsigned=None, debug_signer=None,
            device_dex=None, session=None, prefix_key=None):
    if unsigned is None:
        unsigned = resources_apk(work, name, package_id, activity, native_text, vulkan, None, False)
    aligned = work / 'aligned.apk'
    def add_assets(archive):
        for notice in ('LICENSE', 'NOTICE'):
            archive.writestr(ZipInfo('assets/' + notice), (ROOT / notice).read_bytes(), ZIP_DEFLATED)
        if activity:
            if device_dex is not None:
                archive.writestr(ZipInfo('classes.dex'), device_dex)
            for image in images:
                archive.writestr(ZipInfo('assets/images/' + image.name), image.read_bytes())
            notice = KIT / 'NOTICE.android_native_app_glue' if PACKAGED else NDK_ROOT / 'sources/android/native_app_glue/NOTICE'
            archive.writestr(ZipInfo('assets/NOTICE.android_native_app_glue'), notice.read_bytes(), ZIP_DEFLATED)
            if native_text:
                archive.writestr(ZipInfo('assets/NOTICE.text'), (text_dir(abi) / 'NOTICE.text').read_bytes(), ZIP_DEFLATED)
        else:
            dex = runtime_dex(work, work / 'gen/org/oxura/rattle/R.java')
            archive.writestr(ZipInfo('classes.dex'), dex)

    if prefix_key and (not session.archive or session.archive[0] != prefix_key):
        with ZipFile(unsigned, 'a') as archive:
            add_assets(archive)
        session.archive = prefix_key, unsigned.read_bytes()
    with ZipFile(unsigned, 'a') as archive:
        if not prefix_key:
            add_assets(archive)
        for lib in libs:
            archive.writestr(ZipInfo(f'lib/{abi}/{lib.name}'), lib.read_bytes())
    # The resident debug signer aligns libraries while writing the APK.
    # Check each distinct layout independently with the SDK's zipalign.
    if release or not debug_signer:
        run(ZIPALIGN, '-P', '16', '4', unsigned, aligned)

    if not release:
        # Always use the SDK's disposable identity, never a project-supplied key.
        key = OUT / 'debug.p12'
        if debug_signer:
            debug_signer(work)
            aligned = work / 'signed.apk'
        else:
            signing = (key, 'debug', {'RATTLE_STORE_PASSWORD': 'android'})
    if signing:
        key, alias, passwords = signing
        signed = work / 'signed.apk'
        key_pass = 'RATTLE_KEY_PASSWORD' if 'RATTLE_KEY_PASSWORD' in passwords else 'RATTLE_STORE_PASSWORD'
        # Bypass .bat argument expansion for paths and key aliases. Keep
        # normal JIT optimization for the more CPU-intensive signing step.
        java = jdk('java')
        signer = ['-Xmx1024M', '-jar', APKSIGNER]
        try:
            subprocess.run([java, *signer, 'sign', '--ks', key, '--ks-key-alias', alias,
                            '--ks-pass', 'env:RATTLE_STORE_PASSWORD', '--key-pass', 'env:' + key_pass,
                            '--v4-signing-enabled', 'false', '--out', signed, aligned],
                           env={**os.environ, **passwords}, check=True)
            run(java, '-XX:TieredStopAtLevel=1', *signer, 'verify', '--verbose', signed)
        except subprocess.CalledProcessError as error:
            raise ValueError(f'apksigner failed (exit {error.returncode})') from None
        aligned = signed
    layout = alignment_key(aligned) if session else None
    if not session or layout != session.alignment:
        run(ZIPALIGN, '-c', '-P', '16', '4', aligned)
        if session:
            session.alignment = layout
    if output is None:
        suffix = apk_suffix(abi, activity, llvm, native_text, vulkan)
        output = OUT / f'{name}{suffix}.apk'
    with aligned.open('rb') as src:
        digest = hashlib.file_digest(src, 'sha256').hexdigest()
    if WINDOWS and not str(output.parent).isascii():
        # The staging directory can be on another drive. Do not expose a
        # partial APK even when the user cancels the copy.
        with TemporaryDirectory(dir=output.parent) as tmp:
            published = Path(tmp) / output.name
            shutil.copyfile(aligned, published)
            published.replace(output)
    else:
        aligned.replace(output)
    print(digest, output, flush=True)
    return digest


def build(project, name, package_id, *, abi=ARM, llvm=None, activity=False, native_text=False, vulkan=False,
          images=None, probe=None, optimize=True, c_sources=(), version=None, release=False, signing=None,
          output=None, cache=False, debug_signer=None, session=None, hot=None, features=()):
    split = activity and not release and output is not None and not probe and not c_sources
    if hot and not split:
        raise ValueError('hot reload needs a standalone debug build')
    if WINDOWS and (abi != ARM or llvm or probe):
        raise ValueError('the Windows SDK requires an ARM64 device and the direct backend (no --llvm or --probe)')
    portable = (PACKAGED and activity and output is not None and abi == ARM and optimize
                and not (features or llvm or native_text or probe or c_sources))
    if PACKAGED and (not session or not session.process):
        check_host()
    tools = [KIT_LD] if portable else [CLANG, LD]
    if PACKAGED and not portable and not CLANG.is_file():
        raise ValueError('this configuration needs the NDK; run rattle doctor --full --install-android')
    for path in (ANDROID, AAPT2, ZIPALIGN, *tools):
        if not path.is_file():
            raise ValueError(f'missing {path}; check ANDROID_HOME and the Android SDK packages')
    if not arm64.LINKER.is_file():
        raise ValueError('missing ARM64 compiler; reinstall the SDK' if WINDOWS else 'run ./ports/arm64/setup.sh first')
    if llvm and (not llvm.is_file() or not os.access(llvm, os.X_OK)):
        raise ValueError(f'expected an executable translator with the Android IR patch: {llvm}')
    if native_text and not (text_dir(abi) / 'NOTICE.text').is_file():
        if WINDOWS:
            raise ValueError('the optional --native-text libraries are not included in the Windows SDK')
        raise ValueError(f'run ./ports/android/setup-text.sh {abi} first')
    updating = hot and hot.device
    assets = image_assets(images) if images and not updating else ()
    OUT.mkdir(parents=True, exist_ok=True)
    # Stage beside the destination: publish by rename even for projects on another filesystem.
    dest = output.parent if output else OUT
    guard = nullcontext() if updating else incremental.lock(OUT)
    # AAPT2 for Windows still opens some paths through a narrow API. Keep
    # Unicode projects usable without changing their names or their contents.
    scratch = OUT if WINDOWS and not str(dest).isascii() else dest
    with guard, TemporaryDirectory(dir=scratch) as folder:
        stage = Path(folder)
        # All passes see the same read-only tree, even on editor renames.
        app_tree = output is not None or (project.name == 'main.rt' and (project.parent / 'rattle.toml').is_file())
        if app_tree:
            if output is None:
                import tomllib
                with (project.parent / 'rattle.toml').open('rb') as manifest:
                    features = capabilities(tomllib.load(manifest))
                if features and not activity:
                    raise ValueError('Android project capabilities require --native')
            sources = session.sources if session else app_files.Sources(stage / 'app')
            project = sources.capture(project.parent)
        # Assets, DEX and native text bring additional mutable inputs. Only
        # retain the resource/notice prefix for an ordinary watch session.
        prefix_key = None
        if session and not (hot or images or native_text or features) and (OUT / 'debug.p12').is_file():
            prefix_key = (name, package_id, version, vulkan)
        reuse = prefix_key and session.archive and session.archive[0] == prefix_key
        context = nullcontext() if updating or reuse else ThreadPoolExecutor(max_workers=2)
        with context as worker:
            key = dex = None
            if worker:
                if not DEVICE.keys().isdisjoint(features):
                    dex = worker.submit(runtime_dex, stage)
                if not release and not (OUT / 'debug.p12').exists():
                    key = worker.submit(create_debug_key)
                resources = worker.submit(resources_apk, stage, name, package_id, activity, native_text, vulkan,
                                          version, cache and activity, bool(hot), features)
            libs = native(stage, project, probe, optimize, c_sources, activity=activity, llvm=llvm,
                          native_text=native_text, abi=abi, vulkan=vulkan, cache=cache, split=split,
                          session=session, hot=hot, app_tree=app_tree, features=features,
                          portable=portable, release=release)
            if key:
                key.result()
        if updating:
            hot.send(libs[0])
            return
        if reuse:
            unsigned = stage / 'unsigned.apk'
            unsigned.write_bytes(session.archive[1])
        else:
            unsigned = resources.result()
        digest = package(stage, libs, name, package_id, activity=activity, llvm=bool(llvm), native_text=native_text,
                abi=abi, vulkan=vulkan, images=assets, release=release, signing=signing, output=output,
                unsigned=unsigned, debug_signer=debug_signer, device_dex=dex.result() if dex else None,
                session=session, prefix_key=prefix_key)
        if app_tree and not release and not hot:
            return digest, sources.snapshot()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path, help='single .rt file or application directory in this checkout')
    parser.add_argument('--c-source', action='append', type=Path, default=[],
                        help='compile a trusted C source with the NDK and link it into the app (repeatable)')
    parser.add_argument('--abi', choices=TRIPLES, default=ARM, help='target ABI (x86_64 requires --llvm)')
    parser.add_argument('--probe', type=Path, help='run a static Bionic test; compare LLVM output with direct ARM64 under QEMU')
    parser.add_argument('--native', action='store_true', help='use NativeActivity for scene-only apps (no DEX)')
    parser.add_argument('--images', type=Path, help='package a flat PNG/JPEG/WebP directory with --native')
    parser.add_argument('--native-text', action='store_true', help='use the optional API 29+ shaping stack with --native')
    parser.add_argument('--vulkan', action='store_true', help='use experimental Vulkan 1.0 instead of GLES with --native')
    parser.add_argument('--llvm', type=Path, help='use the experimental patched rattle-arm64 translator for both model and GPU')
    parser.add_argument('--optimize', action=argparse.BooleanOptionalAction, default=True,
                        help='run upstream MIR optimization before ARM64 emission (default: enabled)')
    args = parser.parse_args()
    if args.abi == X64 and not args.llvm:
        parser.error('--abi x86_64 requires --llvm with the Android x86-64 patch')
    if args.images and not args.native:
        parser.error('--images requires --native')
    if args.native_text and not args.native:
        parser.error('--native-text requires --native')
    if args.vulkan and not args.native:
        parser.error('--vulkan requires --native')
    if args.llvm:
        if not args.optimize:
            parser.error('--llvm uses Clang -O2; it cannot be combined with --no-optimize')
        args.llvm = args.llvm.resolve()
    project = args.project.resolve()
    if project.is_file() and project.suffix == '.rt':
        name = project.stem
    elif project.is_dir() and project.is_relative_to(ROOT):
        name = project.name.removesuffix('-android')
    else:
        parser.error('expected a .rt file or project directory in this checkout')
    if not re.fullmatch('[a-z][a-z0-9_]*', name):
        parser.error('name must match [a-z][a-z0-9_]*')
    if args.probe and not shutil.which('qemu-aarch64-static'):
        parser.error('install qemu-aarch64-static to run the probe')
    for source in args.c_source:
        if not source.is_file() or source.suffix != '.c':
            parser.error(f'expected a C source file: {source}')
    os.umask(0o077)
    prefix = 'org.oxura.rattle.scene.' if args.native else 'org.oxura.rattle.'
    try:
        build(project, name, prefix + name, abi=args.abi, llvm=args.llvm, activity=args.native,
              native_text=args.native_text, vulkan=args.vulkan, images=args.images, probe=args.probe,
              optimize=args.optimize, c_sources=[p.resolve() for p in args.c_source])
    except subprocess.CalledProcessError as error:
        sys.exit(f'Android build failed at {Path(error.cmd[0]).name} (exit {error.returncode})')
    except (OSError, subprocess.TimeoutExpired, ValueError) as error:
        sys.exit(f'Android build failed: {error}')
