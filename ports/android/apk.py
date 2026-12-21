#!/usr/bin/env -S python3 -E -s -S -B
# SPDX-License-Identifier: Apache-2.0
"""Build a local arm64-v8a test APK. No network, Gradle, installation or release keys."""

import argparse
import fcntl
import hashlib
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

PORT = Path(__file__).resolve().parent
ROOT = PORT.parents[1]
OUT = ROOT / 'build/android'
SDK = Path(os.environ.get('ANDROID_HOME', Path.home() / 'Android/Sdk')).resolve()
TOOLS = SDK / 'build-tools/36.0.0'
NDK = SDK / 'ndk/28.2.13676358/toolchains/llvm/prebuilt/linux-x86_64/bin'
ANDROID = SDK / 'platforms/android-36/android.jar'
sys.path.insert(0, str(ROOT / 'ports/arm64'))
import build as arm64


def run(*command):
    subprocess.run(command, check=True)


def native(work, project, probe, optimize, c_sources=()):
    dev = arm64.dev
    ui = dev._label('//sdk/ui:ui')
    standalone = project if project.is_file() else None
    if standalone:
        app = dev.Target('', 'app')
        units = list(arm64.sources(ROOT, str(ui), False, scalar=True))
        units.append((app, '/standalone.rt', [dev.CORE, dev.STD, ui]))
    else:
        app = dev.Target(project.relative_to(ROOT).as_posix(), 'app')
        units = list(arm64.sources(ROOT, str(app), False, scalar=True))
        if ui not in units[-1][2]:
            raise ValueError(f'{app} must depend on {ui}')
    units.append((dev.Target('', 'android_entry'), '/src/ports/android/src/entry.rt', [dev.CORE, dev.STD, ui, app]))
    target = 'aarch64-scalar-opt' if optimize else 'aarch64-scalar'
    asm = arm64.build(ROOT, units, target, work, source_file=standalone).rename(work / 'app.s')
    cc = NDK / 'aarch64-linux-android26-clang'
    objects = [work / 'app.o', work / 'bridge.o']
    run(cc, '-c', asm, '-o', objects[0])
    run(cc, '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-fvisibility=hidden',
        '-c', PORT / 'bridge.c', '-o', objects[1])
    for i, source in enumerate(c_sources):
        obj = work / f'extension{i}.o'
        run(cc, '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-fvisibility=hidden', '-c', source, '-o', obj)
        objects.append(obj)
    # Loading the model must not pull in EGL, GLES or the native window
    # stack for widget applications. Each DSO has its own hidden entry.
    gpu = work / 'gpu'
    gpu.mkdir()
    units = [(dev.Target('', 'scene_gpu'), '/src/ports/android/src/gpu.rt', [dev.CORE])]
    draw = arm64.build(ROOT, units, target, gpu).rename(gpu / 'draw.s')
    run(cc, '-c', draw, '-o', gpu / 'draw.o')
    libs = work / 'librattle.so', work / 'libscene.so'
    for lib, inputs in zip(libs, (objects, (gpu / 'draw.o', PORT / 'gpu.c'))):
        run(cc, '-shared', f'-Wl,-soname,{lib.name},-z,defs,-z,max-page-size=16384,-z,now,-z,relro',
            '-Wl,--build-id=sha1', '-s', *inputs,
            '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-fvisibility=hidden',
            '-Wl,--as-needed', '-lGLESv3', '-lEGL', '-landroid', '-llog', '-o', lib)
    if probe:
        test = work / 'probe'
        run(cc, '-O2', '-static', probe, *objects, '-o', test)
        subprocess.run(arm64.dev.SANDBOX + ['--ro-bind', shutil.which('qemu-aarch64-static'), '/qemu',
                       '--ro-bind', test, '/test', '/qemu', '-cpu', 'cortex-a53', '/test'], check=True, timeout=20)
        print(f'Passed: {probe} with the APK native objects')
    return libs


def runtime_dex(work, resources):
    # Rattle code is always rebuilt. Cache just the platform classes, including
    # the generated resource IDs. A corrupt or stale local cache is a miss.
    sources = sorted((PORT / 'src').glob('*.java'))
    compiler = shutil.which('javac')
    if not compiler:
        raise ValueError('install a JDK and put javac on PATH')
    javac = Path(compiler).resolve()
    digest = hashlib.sha256()
    for path in (Path(__file__), *sources, resources, ANDROID, TOOLS / 'd8', TOOLS / 'lib/d8.jar',
                 javac, javac.parents[1] / 'release'):
        with path.open('rb') as file:
            digest.update(hashlib.file_digest(file, 'sha256').digest())
    key = digest.digest()
    cache = OUT / 'runtime.cache'
    if cache.is_file():
        with cache.open('rb') as file:
            if file.read(32) == key:
                checksum = file.read(32)
                data = file.read()
                if checksum == hashlib.sha256(data).digest():
                    return data

    classes = work / 'classes'
    classes.mkdir()
    run(javac, '--release', '11', '-encoding', 'UTF-8', '-classpath', ANDROID, '-d', classes, *sources, resources)
    run(TOOLS / 'd8', '--release', '--lib', ANDROID, '--min-api', '26', '--output', work,
        *sorted(classes.rglob('*.class')))
    data = (work / 'classes.dex').read_bytes()
    with (work / cache.name).open('wb') as file:
        file.write(key)
        file.write(hashlib.sha256(data).digest())
        file.write(data)
    (work / cache.name).replace(cache)
    return data


def package(work, libs, name, package_id):
    res, gen = work / 'resources.zip', work / 'gen'
    gen.mkdir()
    unsigned, aligned = work / 'unsigned.apk', work / 'aligned.apk'
    manifest = work / 'AndroidManifest.xml'
    manifest.write_text((PORT / manifest.name).read_text().replace('@string/app_name', name.title()))
    run(TOOLS / 'aapt2', 'compile', '--dir', PORT / 'res', '-o', res)
    run(TOOLS / 'aapt2', 'link', '-I', ANDROID, '--manifest', manifest,
        '--rename-manifest-package', package_id, '--custom-package', 'org.oxura.rattle',
        '--java', gen, '-o', unsigned, res)
    dex = runtime_dex(work, gen / 'org/oxura/rattle/R.java')
    with ZipFile(unsigned, 'a') as archive:
        for notice in ('LICENSE', 'NOTICE'):
            archive.writestr(ZipInfo('assets/' + notice), (ROOT / notice).read_bytes(), ZIP_DEFLATED)
        archive.writestr(ZipInfo('classes.dex'), dex)
        for lib in libs:
            archive.writestr(ZipInfo(f'lib/arm64-v8a/{lib.name}'), lib.read_bytes())
    run(TOOLS / 'zipalign', '-P', '16', '4', unsigned, aligned)

    # A throwaway developer identity, never the user's Android or release keystore.
    key = OUT / 'debug.p12'
    if not key.exists():
        run('keytool', '-genkeypair', '-keystore', work / key.name, '-storetype', 'PKCS12',
            '-alias', 'debug', '-storepass', 'android', '-keyalg', 'RSA', '-keysize', '2048',
            '-dname', 'CN=Rattle local debug', '-validity', '3650')
        (work / key.name).replace(key)
    apk = work / (name + '.apk')
    run(TOOLS / 'apksigner', 'sign', '--ks', key, '--ks-pass', 'pass:android',
        '--v4-signing-enabled', 'false', '--out', apk, aligned)
    run(TOOLS / 'apksigner', 'verify', '--verbose', apk)
    run(TOOLS / 'zipalign', '-c', '-P', '16', '4', apk)
    result = apk.replace(OUT / apk.name)
    print(hashlib.sha256(result.read_bytes()).hexdigest(), result)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path, help='single .rt file or application directory in this checkout')
    parser.add_argument('--c-source', action='append', type=Path, default=[],
                        help='compile a trusted C source with the NDK and link it into the app (repeatable)')
    parser.add_argument('--probe', type=Path, help='also link a static Bionic test and run it under QEMU')
    parser.add_argument('--optimize', action=argparse.BooleanOptionalAction, default=True,
                        help='run upstream MIR optimization before ARM64 emission (default: enabled)')
    args = parser.parse_args()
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
    for path in (ANDROID, TOOLS / 'aapt2', NDK / 'aarch64-linux-android26-clang', NDK / 'llvm-objcopy'):
        if not path.is_file():
            parser.error(f'missing {path}; check ANDROID_HOME and the Android SDK packages')
    if not (arm64.OUT / 'arm64-link').is_file():
        parser.error('run ./ports/arm64/setup.sh first')
    os.umask(0o077)
    OUT.mkdir(parents=True, exist_ok=True)
    try:
        with (OUT / '.lock').open('w') as lock, TemporaryDirectory(dir=OUT) as folder:
            fcntl.flock(lock, fcntl.LOCK_EX)
            stage = Path(folder)
            libs = native(stage, project, args.probe, args.optimize, [p.resolve() for p in args.c_source])
            package(stage, libs, name, 'org.oxura.rattle.' + name)
    except subprocess.CalledProcessError as error:
        sys.exit(f'Android build failed at {Path(error.cmd[0]).name} (exit {error.returncode})')
    except (OSError, subprocess.TimeoutExpired, ValueError) as error:
        sys.exit(f'Android build failed: {error}')
