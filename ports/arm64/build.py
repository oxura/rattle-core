#!/usr/bin/env -S python3 -E -s -S -B
"""Experimental ARM64 build using Rattle's frontend on x86-64 or Linux ARM64."""

import argparse
import os
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'build/arm64'
LINKER = OUT / ('arm64-link.exe' if os.name == 'nt' else 'arm64-link')
sys.path.insert(0, str(ROOT / 'lsp'))
import dev

ANDROID_BODY = '/android-std.rtb'


def sources(workspace, target, server, *, scalar=False):
    if server:
        graph = dev.crates(dev.UPSTREAM, dev.DIRECT)
        for label, crate in graph.items():
            path = '/listings.rt' if label.name == 'table_listings' else f'/src/language/rattle/{crate.root}'
            yield label, path, crate.deps
        yield dev.Target('', 'rattle_lsp'), '/src/lsp/src/main.rt', [dev.CORE, dev.STD, *dev.DIRECT]
    else:
        selected = dev._label(target)
        graph = dev.crates(workspace, [selected])
        if scalar and graph[selected].binary:
            raise ValueError(f'{selected}: scalar export requires a library')
        if not scalar and not graph[selected].binary:
            raise ValueError(f'{selected} is not a program')
        for label, crate in graph.items():
            if crate.proof_unsupported:
                options = crate.proof_unsupported.removeprefix('unsupported proof configuration: ')
                raise ValueError(f'{label}: unsupported cross-build options: {options}')
            yield label, f'/src/{crate.root.as_posix()}', crate.deps


def prepare_link(workspace, units, platform, folder, *, hosted=False, source_file=None, sdk_cache=None, session=None,
                 combined=False, prefix=0):
    """Run the frontend and return the linker invocation and its ordered MIR inputs."""
    mounts = [('/src', workspace), ('/sdk/lib', dev.SDK / 'lib'), ('/listings.rt', OUT / 'listings.rt')]
    # Linux model tests also use the combined compiler, but not Android's libc.
    android = combined and platform not in ('aarch64-linux', 'arm64-macos')
    if android:
        if not dev.ANDROID_STD.is_file():
            raise ValueError('missing Android std; rebuild with ports/arm64/setup.sh or reinstall the SDK')
        mounts.append((ANDROID_BODY, dev.ANDROID_STD))
    if source_file is not None:
        mounts.append(('/app' if source_file.is_dir() else '/standalone.rt', source_file))
    frontend, linker = dev.SDK / 'bin/rattle', LINKER
    if os.name == 'nt':
        if hosted or not combined:
            raise ValueError('the Windows SDK supports the combined Android compiler only')
        # Virtual names keep compiler inputs identical; these are not a sandbox.
        link = [linker]
        for virtual, path in mounts:
            link.extend(['--mount', virtual, path])
        link.extend(['--mount', '/work', folder, '--cwd', '/work', '--'])
    else:
        box = dev.SANDBOX.copy()
        for virtual, path in mounts:
            box.extend(['--ro-bind', path, virtual])
        box.extend(['--bind', folder, '/work', '--chdir', '/work'])
        emulator = []
        if hosted:
            frontend, linker = OUT / 'host/rattle-front', OUT / 'host/arm64-link'
            if os.uname().machine != 'aarch64':
                qemu = shutil.which('qemu-aarch64-static')
                if not qemu:
                    raise ValueError('install qemu-aarch64-static for --hosted on a non-ARM64 host')
                box.extend(['--ro-bind', qemu, '/qemu'])
                emulator = ['/qemu', '-cpu', 'cortex-a53']
        if not combined:
            box.extend(['--ro-bind', frontend, '/front'])
        box.extend(['--ro-bind', linker, '/link', *emulator])
        link = box + ['/link']
    libs = [dev.CORE]
    if any(dep in dev.SDK_LIBS and dep != dev.CORE for _, _, deps in units for dep in deps):
        libs = list(dev.SDK_LIBS)
    bodies = [ANDROID_BODY if android and label == dev.STD else dev.SDK_LIBS[label] + '.rtb' for label in libs]
    main = units[-1][0]
    names = set(dev.LIBS.split(','))
    for index, (label, path, deps) in enumerate(units):
        name = label.name
        if name in names:
            raise ValueError(f'duplicate or reserved crate name: {name}')
        names.add(name)
        if index < prefix:
            bodies.append(name + '.rtb')
            continue
        flags = ['--threads', '4', '--library-crates', dev.LIBS, '--crate-name', name]
        for dep in deps:
            stem = dev.SDK_LIBS.get(dep, dep.name)
            flags.extend(['--interface', stem + '.rti', '--codegen-interface', stem + '.rtc'])
        application = path in ('/standalone.rt', '/app/main.rt')
        if session is not None and application:
            session.frontend(link, flags, bodies)
            bodies.append(name + '.rtb')
            continue
        bodies.append(name + '.rtb')
        # The session pins the SDK graph and keeps its outputs in this
        # sandbox. The final crate depends on app's interface, so recheck it.
        if session is not None:
            if label != main:
                if session.process:
                    continue
            else:
                # Only the application interfaces are mutable for the life
                # of this SDK graph. Keep the already checked entry bodies
                # in the private workspace until either interface changes.
                signature = session.entry_key()
                if session.entry == signature:
                    continue

        def compile_crate():
            if combined:
                subprocess.run(link + ['android-crate', 'bodies', *flags, '--output', bodies[-1], path],
                               check=True)
                return
            if label != main:
                subprocess.run(box + ['/front', 'interface', *flags, '--output', name + '.rti',
                                      '--codegen-output', name + '.rtc', path], check=True)
            subprocess.run(box + ['/front', 'bodies', *flags, '--output', bodies[-1], path], check=True)

        if sdk_cache is None or (application and (path != '/app/main.rt' or not combined)):
            compile_crate()
            continue
        # /app is a private snapshot, never the editor's live source tree.
        # Include every file and relative path: adding a sibling can change
        # module resolution without touching any previously loaded module.
        base_dir = source_file if application else workspace
        directory = source_file if application else (workspace / path.removeprefix('/src/')).parent
        sources = sorted(p for p in directory.rglob('*') if p.is_file())
        inputs = list(sources)
        for dep in deps:
            base = dev.SDK / 'lib' if dep in dev.SDK_LIBS else folder
            inputs.extend(base / (dep.name + ext) for ext in ('.rti', '.rtc'))
        outputs = [] if label == main else [folder / (name + ext) for ext in ('.rti', '.rtc')]
        key = [path, *flags, *(p.relative_to(base_dir) for p in sources)]
        if session is not None and label == main:
            session.entry = None
        tool = linker if combined else frontend
        with sdk_cache.compiling(folder / bodies[-1], companions=outputs, tools=[tool],
                                 flags=key, inputs=inputs) as needed:
            if needed:
                compile_crate()
        if session is not None and label == main:
            session.entry = signature
    return link + [platform, main.name, 'program'], bodies


def build(workspace, units, platform, folder, *, hosted=False, source_file=None):
    command, bodies = prepare_link(workspace, units, platform, folder, hosted=hosted, source_file=source_file)
    subprocess.run(command + bodies, check=True)
    return Path(folder) / 'program'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument('--target', metavar='//PACKAGE:NAME')
    source.add_argument('--server', action='store_true', help='compile this checkout’s semantic server')
    parser.add_argument('--workspace', type=Path, default=Path.cwd())
    parser.add_argument('--hosted', action='store_true', help='run both compiler steps and linker on Linux ARM64')
    parser.add_argument('--platform', choices=['aarch64-linux', 'arm64-macos', 'aarch64-scalar'], default='aarch64-linux')
    args = parser.parse_args()
    scalar = args.platform == 'aarch64-scalar'
    if scalar and args.server:
        parser.error('scalar export requires --target')
    if not (OUT / ('host/arm64-link' if args.hosted else 'arm64-link')).is_file():
        parser.error('run ports/arm64/setup.sh first')
    root = ROOT if args.server else args.workspace.resolve()
    try:
        units = list(sources(root, args.target, args.server, scalar=scalar))
        output = OUT / args.platform / (units[-1][0].name + ('.s' if scalar else ''))
        output.parent.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=OUT) as folder:
            build(root, units, args.platform, folder, hosted=args.hosted).replace(output)
        print(f'Built {output} (unproved)', file=sys.stderr)
    except subprocess.CalledProcessError as exc:
        sys.exit(f'ARM64 build failed (exit {exc.returncode}); no output installed')
    except (OSError, ValueError, SyntaxError) as exc:
        sys.exit(str(exc))


if __name__ == '__main__':
    main()
