#!/usr/bin/env -S python3 -E -s -S -B
"""Rattle language server and semantic toolkit."""

import argparse
import ast
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent
SDK = ROOT / '.toolchain/rattle'
SOURCES = ROOT.parent / 'language'
UPSTREAM = SOURCES / 'rattle'
OUT = ROOT / 'build'
# Experimental packages carry only the cross-built engine. Never select it over a source build.
ARM_ENGINE = OUT / 'rattle-lsp-aarch64'
ARM_PACKAGE = ARM_ENGINE.is_file() and not (ROOT / 'src/main.rt').is_file()
WIN = os.name == 'nt'
ENGINE = ARM_ENGINE if ARM_PACKAGE else OUT / ('rattle-lsp.exe' if WIN else 'rattle-lsp')
ANDROID_STD = ROOT.parent / 'build/arm64/android-std.rtb'
ANDROID_PACKAGE = (ROOT.parent / 'ports/android/VERSION').is_file() and not (ROOT / 'src/main.rt').is_file()
INTERFACES = ROOT.parent / 'sdk/android' if ANDROID_PACKAGE else OUT / 'interfaces'
LIBS = 'core,os,access,heap,global,alloc,std'
SANDBOX = ['bwrap', '--unshare-all', '--die-with-parent', '--new-session', '--clearenv',
           '--dev', '/dev', '--proc', '/proc', '--tmpfs', '/tmp']


class Target(NamedTuple):
    package: str
    name: str

    def __str__(self):
        return f'//{self.package}:{self.name}'


def _relative(path):
    return ':' not in path and all(part not in ('', '.', '..') for part in path.split('/'))


def _crate_name(name):
    return (name.isascii() and name.isidentifier()
            and name not in ('_', 'self', 'Self', 'crate', 'extern', 'super'))


def _label(text, package=''):
    if text.startswith('//'):
        package, colon, name = text[2:].partition(':')
        if not colon:
            name = package.rsplit('/', 1)[-1]
    else:
        name = text.removeprefix(':')
    if (package and not _relative(package)) or not _crate_name(name):
        raise ValueError(f'invalid Rattle target {text!r}')
    return Target(package, name)


SDK_LIBS = {Target(f'library/{name}', name): f'/sdk/lib/{name}' for name in LIBS.split(',')}
CORE = _label('//library/core')
STD = _label('//library/std')
UI = _label('//sdk/ui')
# Shared by the executable build and the project that checks the server itself.
DIRECT = tuple(_label(label) for label in (
    '//compiler/base', '//compiler/syntax', '//tools/format', '//compiler/driver',
    '//compiler/driver/files', '//compiler/engine', '//compiler/cli/header:file_header',
    '//compiler/limits', '//compiler/pool', '//compiler/resolve',
    '//compiler/types', '//compiler/typeck', '//compiler/backend/bodies:mir_library',
    '//compiler/backend/link/versions:link_versions', '//compiler/traits',
))


class Crate(NamedTuple):
    root: Path
    deps: list[Target]
    const_eval: bool
    binary: bool
    proof_unsupported: str
    test: bool = False


def _proof_config(kind, fields, root):
    # Only options with no effect on this crate's proof can be ignored.
    # In particular, don't silently drop a custom logic, cfg, axiom or selection.
    supported = {'name', 'root', 'deps', 'uses_core', 'const_eval', 'tags', 'visibility',
                 'testonly', 'test_deps', 'unproved_tests', 'threads', 'large', 'proof_megabytes'}
    if kind == 'program_test':
        # tests/defs.bzl forwards the remaining kwargs to rattle_binary.
        supported.update(('status', 'input', 'output', 'interpret', 'optimize_too', 'loopback',
                          'ulimits', 'arguments', 'variables', 'signal'))
    unsupported = []
    for key, node in fields.items():
        try:
            value = ast.literal_eval(node)
        except (ValueError, TypeError):
            unsupported.append(key)
            continue
        if (key in supported or key == 'proved' and value is True
                or key in ('axioms', 'unproved') and value == []
                or key == 'srcs' and value == [root]):
            continue
        unsupported.append(key)
    if unsupported:
        return 'unsupported proof configuration: ' + ', '.join(sorted(unsupported))
    return ''


def _manifest(repo, path, manifests):
    if not path.resolve().is_relative_to(repo) or not path.is_file():
        raise ValueError(f'missing or out-of-workspace package: {path}')
    with path.open('rb') as source:
        data = source.read(1024 * 1024 + 1)
    if len(data) > 1024 * 1024:
        raise ValueError(f'{path} exceeds 1 MiB')
    text = data.decode('utf-8')
    if manifests is not None:
        manifests[path.relative_to(repo).as_posix()] = text
    return text


def _rules(repo, package, manifests=None):
    # Parse only top-level declarations. In particular, never load .bzl files,
    # evaluate expressions, or invoke Bazel on a workspace supplied by the client.
    path = repo / package / 'BUILD.bazel'
    text = _manifest(repo, path, manifests)
    results = {}
    for statement in ast.parse(text, filename=str(path)).body:
        if not isinstance(statement, ast.Expr) or not isinstance(statement.value, ast.Call):
            continue
        call = statement.value
        kind = call.func.id if isinstance(call.func, ast.Name) else None
        generated = kind == 'printed_crate' and repo == UPSTREAM
        if kind not in ('rattle_library', 'rattle_binary', 'program_test') and not generated:
            continue
        where = f'{path}:{call.lineno}'

        def string(node):
            if not isinstance(node, ast.Constant) or not isinstance(node.value, str):
                raise ValueError(f'{where}: expected a literal string for name, root or dependency')
            return node.value

        fields = {kw.arg: kw.value for kw in call.keywords}
        if len(call.args) > 2 or None in fields or len(fields) != len(call.keywords):
            raise ValueError(f'{where}: expected a static {kind} declaration')
        positional = ('name', 'status') if kind == 'program_test' else ('name', 'deps')
        for key, node in zip(positional, call.args):
            if key in fields:
                raise ValueError(f'{where}: duplicate {key}')
            fields[key] = node
        name = string(fields.get('name'))
        target = _label(f'//{package}:{name}')
        if target in results:
            raise ValueError(f'{where}: duplicate target {target}')
        if 'uses_core' in fields and not (isinstance(fields['uses_core'], ast.Constant)
                                         and fields['uses_core'].value is True):
            raise ValueError(f'{where}: only crates using core are supported')
        deps = []
        if 'deps' in fields:
            if not isinstance(fields['deps'], ast.List):
                raise ValueError(f'{where}: deps must be a literal list of labels')
            deps = [_label(string(item), package) for item in fields['deps'].elts]
        if len({dep.name for dep in deps}) != len(deps):
            raise ValueError(f'{where}: duplicate dependency name for {target}')
        if CORE not in deps:
            deps.insert(0, CORE)
        binary = kind in ('rattle_binary', 'program_test')
        root = 'src/main.rt' if binary else 'src/lib.rt'
        if 'root' in fields:
            root = string(fields['root']).removeprefix(':')
        if not _relative(root) or not root.endswith('.rt'):
            raise ValueError(f'{where}: expected a package-relative .rt root, got {root!r}')
        relative = Path(package) / root
        if not (repo / relative).resolve().is_relative_to(repo):
            raise ValueError(f'{where}: source root escapes workspace')
        const_eval = fields.get('const_eval', ast.Constant(False))
        if not isinstance(const_eval, ast.Constant) or type(const_eval.value) is not bool:
            raise ValueError(f'{where}: const_eval must be a boolean literal')
        results[target] = Crate(relative, deps, const_eval.value, binary, _proof_config(kind, fields, root),
                                kind == 'program_test')
    return results


def crates(repo, targets, package='', manifests=None):
    """Return the selected source crates, with each dependency before its users."""
    graph = {}
    active = set()
    packages = {}

    def rules(folder):
        if folder not in packages:
            packages[folder] = _rules(repo, folder, manifests)
        return packages[folder]

    def visit(target):
        if target in SDK_LIBS or target in graph:
            return
        if target in active:
            raise ValueError(f'dependency cycle at {target}')
        declarations = rules(target.package)
        if target not in declarations:
            raise ValueError(f'no Rattle declaration for {target}')
        active.add(target)
        crate = declarations[target]
        for dep in crate.deps:
            visit(dep)
        active.remove(target)
        graph[target] = crate

    for target in targets or rules(package):
        visit(target)
    if not graph:
        raise ValueError('no source crates selected; specify --target //package:name')
    return graph


def _digest(paths):
    result = hashlib.sha256()
    for path in paths:
        result.update(path.relative_to(ROOT.parent).as_posix().encode('utf-8') + b'\0')
        with path.open('rb') as source:
            result.update(hashlib.file_digest(source, 'sha256').digest())
    return result.digest()


def _compiler_root(target, source):
    return '/out/listings.rt' if target.name == 'table_listings' else f'/up/rattle/{source}'


def _interfaces(box, graph, repo=UPSTREAM):
    # Like the pinned Bazel rules, produce layouts too for constant evaluation.
    INTERFACES.mkdir(exist_ok=True)
    # Don't hash the entire compiler on each app query. The trusted installation's
    # identity changes on replacement or in-place writes, even with a restored mtime.
    compiler = (_digest([SDK / 'bin/rattle']) if repo == UPSTREAM else
                json.dumps(_stat_identity(SDK / 'bin/rattle')).encode())
    products = {target: _digest([SDK / 'lib' / (target.name + ext) for ext in ('.rti', '.rtc')])
                for target in SDK_LIBS}
    with TemporaryDirectory(dir=OUT) as temp:
        sandbox = box + ['--ro-bind', OUT, '/out', '--bind', temp, '/emit']
        for target, crate in graph.items():
            name, root, deps = target.name, crate.root, crate.deps
            outputs = [INTERFACES / (name + ext) for ext in ('.rti', '.rtc')]
            stamp = INTERFACES / (name + '.stamp')
            command = ['/sdk/bin/rattle', 'interface', '--threads', '8',
                       '--library-crates', LIBS, '--crate-name', name,
                       '--output', f'/emit/{name}.rti', '--codegen-output', f'/emit/{name}.rtc']
            for dep in deps:
                base = SDK_LIBS.get(dep, f'/out/interfaces/{dep.name}')
                command.extend(['--interface', base + '.rti', '--codegen-interface', base + '.rtc'])
            path = _compiler_root(target, root) if repo == UPSTREAM else f'/src/{root}'
            command.append(path)
            if path == '/out/listings.rt':
                sources = [OUT / 'listings.rt']
            else:
                sources = sorted(p for p in (repo / root.parent).rglob('*') if p.is_file())
            key = hashlib.sha256(compiler + _digest(sources) + '\0'.join(command).encode())
            for dep in deps:
                key.update(products[dep])
            # Check both the inputs and the actual outputs. An interrupted build
            # must never leave a partial pair that passes the next cache lookup.
            if stamp.is_file() and all(path.is_file() for path in outputs):
                product = _digest(outputs)
                if stamp.read_bytes() == key.digest() + product:
                    products[target] = product
                    continue
            subprocess.run(sandbox + command, check=True, stdin=subprocess.DEVNULL, stdout=sys.stderr)
            for path in outputs:
                (Path(temp) / path.name).replace(path)
            products[target] = _digest(outputs)
            stamp.write_bytes(key.digest() + products[target])


def build():
    OUT.mkdir(exist_ok=True)
    box = SANDBOX + ['--ro-bind', SDK, '/sdk', '--ro-bind', SOURCES, '/up']
    # AnTT reads transitive modules from the editable language tree. An old
    # listing alone is not evidence that the current ABI tables match it.
    tables = 'compiler/backend/abi/tables'
    header = (UPSTREAM / tables / 'listings/line.rt').read_bytes()
    result = subprocess.check_output(box + [
        '--chdir', '/up/rattle', '--setenv', 'ANTT_HOME', '/up/antt',
        '/sdk/bin/antt', 'nf', '--whole', '--no-cache', f'{tables}/assembly/src/Print.antt', 'text',
    ])
    (OUT / 'listings.rt').write_bytes(header + result.replace(b'"', b''))
    graph = crates(UPSTREAM, DIRECT)
    _interfaces(box, graph)
    words = [f'{target.name}={base}.rti' for target, base in SDK_LIBS.items()]
    for target, crate in graph.items():
        path = _compiler_root(target, crate.root)
        words.append(f'{target.name}={path},' + ','.join(dep.name for dep in crate.deps))
    words.append('rattle_lsp=/src/main.rt,core,std,' + ','.join(dep.name for dep in DIRECT))
    # This build does not prove the server. Project proofs run separately.
    subprocess.run(box + [
        '--ro-bind', ROOT / 'src', '/src', '--bind', OUT, '/out',
        '/sdk/bin/rattle', 'build', '--unproved', '--threads', '8',
        '--crate-name', 'rattle_lsp', '--output', '/out/rattle-lsp',
        '--library-crates', LIBS, *words,
    ], check=True)


def _plain(workspace):
    name = re.sub('[^a-zA-Z0-9_]', '_', workspace.name)
    if not _crate_name(name) or name in ('core', 'std'):
        name = 'project'
    units = []
    for file in ('lib.rt', 'main.rt'):
        roots = [path for path in (Path('src') / file, Path(file)) if (workspace / path).is_file()]
        if not roots:
            continue
        if len(roots) > 1:
            raise ValueError(f'ambiguous {file}: specify the roots in BUILD.bazel')
        if not (workspace / roots[0]).resolve().is_relative_to(workspace):
            raise ValueError(f'{roots[0]} escapes workspace')
        units.append(dict(name=name + ('_main' if units else ''), root=Path(roots[0]).as_posix(), package='',
                          binary=file == 'main.rt', deps=[0] if units else [], interfaces=[], std=True))
    if not units:
        raise ValueError('no lib.rt or main.rt in workspace or src/; specify --target //package:name')
    return units


def android_ui_digest(linker=None):
    # One identity for the editor and the Android compiler. The kit contains
    # the combined frontend, not another copy of the bootstrap compiler.
    repo = ROOT.parent
    dest = repo / 'sdk/android'
    if linker is None:
        linker = repo / 'build/arm64' / ('arm64-link.exe' if WIN else 'arm64-link')
    inputs = [repo / 'ports/android/apk.py', repo / 'ports/arm64/build.py', linker, ANDROID_STD,
              repo / UI.package / 'BUILD.bazel', *sorted((SDK / 'lib').glob('*.rt[ic]')),
              *sorted((repo / UI.package).rglob('*.rt'))]
    for label in crates(repo, [UI]):
        inputs.extend(dest / (label.name + ext) for ext in ('.rti', '.rtc', '.rtb'))
    return _digest(inputs).hex()


def _mount_interfaces(box, deps):
    interfaces = []
    for dep in deps:
        for ext in ('.rti', '.rtc'):
            path = INTERFACES / (dep.name + ext)
            if not path.is_file() or path.is_symlink():
                raise ValueError(f'missing trusted interface {path}; run ./dev.py build')
            box.extend(['--ro-bind', path, f'/interfaces/{path.name}'])
        interfaces.append(f'/interfaces/{dep.name}.rti')
    return interfaces


def _android(workspace, box):
    manifests = {}
    _manifest(workspace, workspace / 'rattle.toml', manifests)
    if not (workspace / 'main.rt').resolve().is_relative_to(workspace):
        raise ValueError('main.rt escapes workspace')

    # Only trusted SDK sources participate in interface generation. Serialize
    # cold starts so another launcher cannot consume a half-published pair.
    repo = ROOT.parent
    if ANDROID_PACKAGE:
        if (INTERFACES / 'ui.sha256').read_text().strip() != android_ui_digest():
            raise ValueError('Android SDK interfaces have changed; reinstall the SDK or rebuild from source')
    else:
        import fcntl
        compiler = SANDBOX + ['--ro-bind', SDK, '/sdk', '--ro-bind', repo / 'sdk', '/src/sdk']
        lock = os.open(OUT, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            fcntl.flock(lock, fcntl.LOCK_EX)
            _interfaces(compiler, crates(repo, [UI]), repo)
        finally:
            os.close(lock)
    app = dict(name='app', root='main.rt', package='', binary=False, deps=[], std=True, android=True,
               interfaces=_mount_interfaces(box, [UI]),
               proof_unsupported='Android UI interfaces are not available to proof stages')
    return workspace, [app], manifests, False


def _project(workspace, targets, box):
    if not workspace.is_dir() or workspace == workspace.parent:
        raise ValueError('choose a workspace directory other than /')
    if workspace == ROOT and (ROOT / 'src/main.rt').is_file():
        if any(target != Target('', 'rattle_lsp') for target in targets):
            raise ValueError('the server target is //:rattle_lsp')
        return workspace, [dict(name='rattle_lsp', root='src/main.rt', deps=[], package='', binary=True,
                                proof_unsupported='server compiler interfaces are not available to proof stages',
                                interfaces=_mount_interfaces(box, DIRECT), std=True)], {}, False
    if not targets and not (workspace / 'BUILD.bazel').is_file():
        # Standalone language-server releases have no compiler or Android SDK.
        if ((workspace / 'rattle.toml').is_file() and (workspace / 'main.rt').is_file()
                and (ROOT.parent / UI.package / 'BUILD.bazel').is_file()
                and (ANDROID_PACKAGE or (SDK / 'bin/rattle').is_file())):
            return _android(workspace, box)
        return workspace, _plain(workspace), {}, True

    # A package may name siblings via // labels. Only inspect marker files,
    # never walk the monorepo. Explicit targets are relative to --workspace.
    repo = workspace
    if not targets:
        for folder in (workspace, *workspace.parents):
            if folder == folder.parent:
                break
            if any((folder / marker).is_file() for marker in ('MODULE.bazel', 'WORKSPACE.bazel', 'WORKSPACE')):
                repo = folder
                break
            if (folder / '.git').exists():
                break
    package = workspace.relative_to(repo).as_posix() if workspace != repo else ''
    manifests = {}
    graph = crates(repo, targets, package, manifests)
    indices = {}
    units = []
    for target, crate in graph.items():
        indices[target] = len(units)
        units.append(dict(name=target.name, package=target.package, root=crate.root.as_posix(), binary=crate.binary, test=crate.test,
                          std=STD in crate.deps, const_eval=crate.const_eval, proof_unsupported=crate.proof_unsupported,
                          deps=[indices[dep] for dep in crate.deps if dep not in SDK_LIBS],
                          interfaces=[SDK_LIBS[dep] + '.rti' for dep in crate.deps
                                      if dep in SDK_LIBS and dep not in (CORE, STD)]))
    return repo, units, manifests, False


def _stat_identity(path):
    info = path.stat()
    return [info.st_dev, info.st_ino, info.st_size, info.st_ctime_ns, info.st_mtime_ns]


def _fingerprint(plan):
    # Stat identities keep agent startup cheap while binding the plan to the
    # trusted compiler and exactly the interface files consumed by its units.
    identities = {'server': _stat_identity(ENGINE)}
    for target in (CORE, STD):
        for extension in ('.rti', '.rtc'):
            path = SDK / 'lib' / (target.name + extension)
            if path.is_file():
                identities[f'/sdk/lib/{target.name}{extension}'] = _stat_identity(path)
    for unit in plan['crates']:
        for interface in unit.get('interfaces', []):
            if interface.startswith('/sdk/lib/'):
                path = SDK / 'lib' / interface.removeprefix('/sdk/lib/')
            elif interface.startswith('/interfaces/'):
                path = INTERFACES / interface.removeprefix('/interfaces/')
            else:
                continue
            identities[interface] = _stat_identity(path)
            layouts = path.with_suffix('.rtc')
            if layouts.is_file():
                identities[interface[:-1] + 'c'] = _stat_identity(layouts)
    payload = json.dumps([plan, identities], sort_keys=True, separators=(',', ':')).encode('utf-8')
    return hashlib.sha256(payload).hexdigest()


def _launch(workspace, targets, mode=None, params=None):
    box = []
    if workspace is None:
        if WIN:
            sys.exit(subprocess.call([ENGINE, '--mount', '/sdk/lib', SDK / 'lib', '--', '/sdk/lib']))
        os.execvp('bwrap', SANDBOX + ['--ro-bind', SDK / 'lib', '/sdk/lib', '--ro-bind', ENGINE,
                                     '/rattle-lsp', '/rattle-lsp', '/sdk/lib'])

    repo, units, manifests, plain = _project(workspace.resolve(), targets, box)
    if mode is not None and units[0].get('android') and (repo / 'test.rt').is_file():
        if (repo / 'test.rt').is_symlink():
            raise ValueError('test.rt must be a regular project file')
        # Mirror rattle test: a separate binary importing the app library,
        # never a module injected into the production application.
        units.append(dict(name='app_test', root='test.rt', package='', binary=True, deps=[0], test=True,
                          std=True, interfaces=units[0]['interfaces'], proof_unsupported=units[0]['proof_unsupported']))
    plan = dict(root=repo.as_uri() + '/', crates=units)
    if mode is not None:
        plan['manifests'] = [{'path': path, 'text': text} for path, text in sorted(manifests.items())]
        plan['plain'] = plain
        plan['fingerprint'] = _fingerprint(plan)
    if WIN:
        # Keep the launcher alive until the PE has consumed the plan. These
        # path mappings do not provide Linux namespace or proof isolation.
        with TemporaryDirectory() as tmp:
            src = Path(tmp) / 'project.json'
            src.write_bytes(json.dumps(plan, separators=(',', ':')).encode())
            cmd = [ENGINE, '--mount', '/sdk/lib', SDK / 'lib', '--mount', '/workspace', repo,
                   '--mount', '/project.json', src]
            for i in range(0, len(box), 3):
                cmd.extend(['--mount', box[i+2], box[i+1]])
            cmd.extend(['--cwd', '/workspace', '--', '/sdk/lib', '/project.json'])
            cmd.extend(arg for arg in (mode, params) if arg is not None)
            sys.exit(subprocess.call(cmd))
    box = SANDBOX + ['--ro-bind', SDK / 'lib', '/sdk/lib', '--ro-bind', ENGINE, '/rattle-lsp'] + box
    if mode in ('verify', 'proof', 'edit', 'mcp'):
        sys.dont_write_bytecode = True
        import proof_host
        box.extend(proof_host.attach(SANDBOX, LIBS, allow_proofs=not ARM_PACKAGE))
    with os.fdopen(os.memfd_create('project'), 'w', encoding='utf-8') as plan_file:
        json.dump(plan, plan_file, separators=(',', ':'))
        plan_file.seek(0)
        os.set_inheritable(plan_file.fileno(), True)
        box.extend(['--ro-bind', repo, '/workspace', '--ro-bind-data', str(plan_file.fileno()), '/project.json'])
        server = ['/rattle-lsp', '/sdk/lib', '/project.json']
        if mode is not None:
            server.append(mode)
            if params is not None:
                server.append(params)
        os.execvp('bwrap', box + server)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    operations = ('search', 'inspect', 'context', 'diagnostics', 'impact', 'preview', 'verify', 'proof', 'edit')
    actions = ['mcp', *operations]
    if not ARM_PACKAGE and not WIN:
        actions.insert(0, 'setup-proof')
    if not WIN and (ROOT / 'src/main.rt').is_file():
        actions.insert(0, 'build')
    platform = 'aarch64-linux experimental' if ARM_PACKAGE else 'x86_64-linux'
    if WIN:
        platform = 'x86_64-windows'
    parser.add_argument('--version', action='version', version=f'rattle-lsp 0.1.0 (Rattle 3237c14, {platform})')
    parser.add_argument('action', nargs='?', choices=actions)
    parser.add_argument('--stdio', action='store_true', help='serve LSP on standard input/output (default)')
    parser.add_argument('--workspace', type=Path, help='read-only project directory or Bazel package')
    parser.add_argument('--target', action='append', default=[], metavar='//PACKAGE:NAME',
                        help='select a Bazel target and its dependencies; repeat for several targets')
    parser.add_argument('--params', help='JSON object passed to an agent operation, or - to read JSON from stdin')
    args = parser.parse_args()
    try:
        if args.action in ('build', 'setup-proof'):
            if args.stdio or args.workspace or args.target or args.params is not None:
                parser.error(f'{args.action} does not take server options')
            if args.action == 'setup-proof':
                os.execl(ROOT / 'setup-proof.sh', 'setup-proof.sh')
            build()
        elif args.action == 'mcp' or args.action in operations:
            if args.stdio or not args.workspace:
                parser.error('agent mode requires --workspace and does not use --stdio')
            if args.action == 'mcp' and args.params is not None:
                parser.error('mcp does not take --params')
            _launch(args.workspace, [_label(label) for label in args.target], args.action, args.params)
        else:
            if args.params is not None:
                parser.error('--params requires an agent operation')
            if args.target and not args.workspace:
                parser.error('--target requires --workspace')
            _launch(args.workspace, [_label(label) for label in args.target])
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
    except (OSError, SyntaxError, ValueError) as error:
        if args.action in operations:
            print(json.dumps({'error': str(error)}))
            sys.exit(1)
        sys.exit(f'{parser.prog}: {error}')
