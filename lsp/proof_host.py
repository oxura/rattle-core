"""Private, bounded transport for the Rattle server's proof-stage commands."""

import hashlib
import json
import os
import re
import resource
import select
import shutil
import socket
import stat
import subprocess
import sys
import tempfile
import time
from functools import lru_cache
from pathlib import Path

# SHA256 of the compiler and setup-proof.sh's regular files, in sha256sum
# format, sorted by relative path after the compiler. Never read a checksum
# or cache supplied by a project. The 3 GiB library is shared read-only.
PIN = '63dbaaf986a6b1973815e9cba301dceb69155990add4cc15eee3891555cb801c'
SDK = Path(__file__).resolve().parent / '.toolchain/rattle'
BUILD_COMPILER = SDK / 'bin/rattle'
USE_BUILD_COMPILER = BUILD_COMPILER.is_file()
TREES = ('checked', 'library', 'logic', 'sdk')
MAX_LOG = 128 * 1024
MAX_LINE = 32 * 1024 * 1024
SECONDS = 120
HOST_ERRORS = (OSError, ValueError, RecursionError, subprocess.SubprocessError)
EXTENSIONS = {'interface': 'rti', 'contracts': 'contracts', 'theorem': 'theorem',
              'typing': 'typed', 'verdict': 'verdict'}


@lru_cache(maxsize=8192)
def _digest(path, identity):
    # Cache only inside this launcher, invalidating even on mtime restoration.
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def _regular(path):
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode):
        raise ValueError(f'not a regular file: {path}')
    return info


def _tree(folder):
    if folder.is_symlink():
        raise ValueError(f'unexpected link in proof inputs: {folder}')
    for entry in folder.iterdir():
        if entry.is_dir():
            yield from _tree(entry)
        else:
            yield entry


def _compiler(root):
    # Source builds already have the compiler. The small package keeps it
    # with the optional proof inputs. Both must match the same environment pin.
    return BUILD_COMPILER if USE_BUILD_COMPILER else root / 'rattle'


def _check_environment(root):
    if not root.is_absolute():
        raise ValueError('RATTLE_PROOF_DIR must be absolute')
    result = hashlib.sha256()

    def checksum(path):
        s = _regular(path)
        return _digest(path, (s.st_dev, s.st_ino, s.st_size, s.st_ctime_ns, s.st_mtime_ns))

    compiler = _compiler(root)
    result.update(f'{checksum(compiler)}  rattle\n'.encode())
    if not os.access(compiler, os.X_OK):
        raise ValueError('pinned proof compiler is not executable')
    for tree in TREES:
        for path in sorted(_tree(root / tree), key=str):
            digest = checksum(path)
            # A valid cache may predate a local rebuild of the analysis SDK.
            if tree == 'sdk' and checksum(SDK / path.relative_to(root / tree)) != digest:
                raise ValueError('analysis SDK differs from the pinned proof SDK')
            result.update(f'{digest}  {path.relative_to(root)}\n'.encode())
    if result.hexdigest() != PIN:
        raise ValueError('proof toolchain checksum mismatch; reinstall with setup-proof.sh')


def _relative(path):
    return (isinstance(path, str) and '\0' not in path
            and all(part not in ('', '.', '..') for part in path.split('/')))


def _input_digest(files):
    # Length-prefixed UTF-8 path, then length-prefixed original bytes.
    digest = hashlib.sha256()
    for name in sorted(files):
        key = name.encode()
        digest.update(len(key).to_bytes(8, 'big'))
        digest.update(key)
        with files[name].open('rb') as stream:
            digest.update(os.fstat(stream.fileno()).st_size.to_bytes(8, 'big'))
            hashlib.file_digest(stream, lambda: digest)
    return digest.hexdigest()


def _validate(stage, args, output, files, products, libs):
    if (not isinstance(stage, str) or stage not in EXTENSIONS or not isinstance(output, str)
            or not isinstance(args, list) or not all(isinstance(arg, str) for arg in args)):
        raise ValueError('invalid stage command')
    trial = stage == 'theorem' and '--trial' in args
    extension = '(trial|goals)' if trial else EXTENSIONS[stage]
    if not re.fullmatch(r'u[0-9]+\.' + extension, output):
        raise ValueError('invalid stage output')
    sdk = libs.split(',')
    codegen = None
    words = iter(args)
    for word in words:
        if (word == '--mir' and stage == 'verdict') or (word == '--trial' and trial):
            continue
        if stage in ('interface', 'contracts', 'theorem'):
            if word.startswith('/workspace/') and word.removeprefix('/workspace/') in files and word.endswith(('.rt', '.rs')):
                continue
        # Never take a serialized compiler product from the submitted files.
        elif word in products and word.endswith(('.theorem', '.typed')):
            continue
        elif stage == 'verdict' and any(word == f'/library/{name}/{name}.theorem' for name in sdk):
            continue
        value = next(words, '')
        if word == '--crate-name' and value.isascii() and value.isidentifier() and value not in sdk:
            continue
        if word == '--library-crates' and stage == 'contracts' and value in ('core', libs):
            continue
        if word == '--contracts' and (value in products and value.endswith('.contracts')
                or any(value == f'/library/{name}/{name}.contracts' for name in sdk)):
            continue
        if word in ('--interface', '--codegen-interface'):
            suffix = '.rti' if word == '--interface' else '.rtc'
            if (value in products and value.endswith(suffix)
                    or any(value == f'/sdk/lib/{name}{suffix}' for name in sdk)):
                continue
        if word == '--codegen-output' and stage == 'interface' and codegen is None:
            if value == '/out/' + output.removesuffix('.rti') + '.rtc':
                codegen = value
                continue
        if word == '--antt' and stage in ('contracts', 'theorem'):
            name, _, source = value.partition('=')
            # Upstream's virtual name for specs supplied by proofs/Impls.
            if name == '../proofs/Impls.antt' or name.startswith('../proofs/Impls/'):
                name = name[3:]
            if (_relative(name) and name.endswith('.antt') and source.startswith('/workspace/')
                    and source.removeprefix('/workspace/') in files and source.endswith('.antt')):
                continue
        raise ValueError(f'unsupported proof argument: {word[:128]}')
    return codegen


def _limits():
    for limit, value in ((resource.RLIMIT_AS, 12 << 30), (resource.RLIMIT_FSIZE, 1 << 30),
                         (resource.RLIMIT_CPU, SECONDS), (resource.RLIMIT_CORE, 0)):
        resource.setrlimit(limit, (value, value))


def _sample(pid):
    # wait4(bwrap) measures the launcher, not its sandboxed grandchildren.
    # Read the compiler's own high-water mark. A very short stage can be missed.
    todo = [pid]
    while todo:
        proc = Path('/proc') / str(todo.pop())
        try:
            status = (proc / 'status').read_bytes()
            if status.startswith(b'Name:\trattle\n'):
                for line in status.splitlines():
                    if line.startswith(b'VmHWM:'):
                        return int(line.split()[1])
            todo.extend((proc / 'task' / proc.name / 'children').read_text().split())
        except (ProcessLookupError, FileNotFoundError, PermissionError):
            continue
    return 0


def _execute(command, parent):
    # Drain both streams without ever buffering the entire compiler output.
    start = time.monotonic()
    log = bytearray()
    truncated = False
    peak = 0
    with subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, preexec_fn=_limits) as child:
        done = os.pidfd_open(child.pid)
        watched = [parent, done, child.stdout]
        try:
            while len(watched) > 1:
                remaining = max(0, start + SECONDS - time.monotonic())
                if not remaining:
                    raise TimeoutError(f'proof stage exceeded {SECONDS}s')
                ready, _, _ = select.select(watched, [], [], min(remaining, 0.02))
                if done in watched:
                    peak = max(peak, _sample(child.pid))
                if parent in ready:
                    raise ConnectionAbortedError('server exited')
                if done in ready:
                    child.wait()
                    watched.remove(done)
                if child.stdout in ready:
                    chunk = os.read(child.stdout.fileno(), 65536)
                    if not chunk:
                        watched.remove(child.stdout)
                    room = MAX_LOG - len(log)
                    truncated |= len(chunk) > room
                    log.extend(chunk[:room])
        finally:
            os.close(done)
            if child.returncode is None:
                child.kill()
    if child.returncode and log.startswith(b'bwrap: '):
        raise ValueError(log.decode('utf-8', 'replace').rstrip())
    return dict(code=child.returncode, log=log.decode('utf-8', 'replace'), truncated=truncated,
                elapsed_ms=int((time.monotonic() - start) * 1000), sampled_peak_kib=peak)


def _run(box, root, parent, stage, args, output, codegen, products, out):
    command = box + ['/tools/rattle', stage, '--threads', '4', '--output', '/out/' + output]
    if stage != 'interface':
        command.extend(['--logic-hashes', '/logic/hashes', '--checked-logic', '/checked'])
        for library in (root / 'logic/libraries').read_text().splitlines():
            command.extend(['--logic', library])
    result = _execute(command + args, parent)
    target = out / output
    artifact = target.exists() and _regular(target).st_size > 0
    sha256 = axioms = ''
    if artifact:
        with target.open('rb') as stream:
            sha256 = hashlib.file_digest(stream, 'sha256').hexdigest()
        if result['code'] == 0:
            products.add('/out/' + output)
            if codegen and _regular(out / Path(codegen).name).st_size:
                products.add(codegen)
    sidecar = out / (output + '.axioms')
    if stage == 'verdict' and sidecar.exists():
        if _regular(sidecar).st_size > MAX_LOG:
            raise ValueError('verdict axiom list exceeds output limit')
        axioms = sidecar.read_text(encoding='utf-8')
    return dict(ok=True, artifact=artifact, sha256=sha256, axioms=axioms, **result)


def _session(connection, directory, root, sandbox, libs, parent, cache):
    inputs, out = directory / 'input', directory / 'out'
    files = {}
    size = 0
    used, products = set(), set()
    begun = False
    # One complete successful trace per launcher, never files or executable
    # products. No deserialization from the project or another server.
    scope = ''
    replay = None
    trace = []
    trace_size = 0
    connection.settimeout(SECONDS)
    with connection.makefile('rb') as stream:
        while line := stream.readline(MAX_LINE + 1):
            if len(line) > MAX_LINE or not line.endswith(b'\n'):
                raise ValueError('oversized or incomplete proof command')
            request = json.loads(line)
            if not isinstance(request, dict):
                raise ValueError('expected a proof command')
            op = request.get('op')
            if not begun and op in ('hash', 'seal'):
                # Content only, never a server-supplied path. Static plans do
                # not need a proof installation or its multi-GiB integrity scan.
                if op == 'hash':
                    data = request.get('text')
                    if not isinstance(data, str):
                        raise ValueError('expected UTF-8 text')
                else:
                    if not isinstance(request.get('plan'), dict):
                        raise ValueError('expected a record to seal')
                    data = json.dumps(request['plan'], ensure_ascii=False, sort_keys=True,
                                      allow_nan=False, separators=(',', ':'))
                response = dict(ok=True, sha256=hashlib.sha256(data.encode()).hexdigest())
            elif not begun and op == 'begin':
                if root is None:
                    raise ValueError('proof execution is unavailable in the experimental ARM64 package')
                if not root.is_dir():
                    raise ValueError('proof runtime unavailable; run setup-proof.sh')
                _check_environment(root)
                scope = request.get('scope', '')
                if not isinstance(scope, str) or any(ch not in 'pl-' for ch in scope):
                    raise ValueError('invalid verification scope')
                inputs.mkdir()
                out.mkdir()
                # Match file!() paths in preview. Never mount the live workspace.
                box = sandbox + ['--ro-bind', _compiler(root), '/tools/rattle',
                                 '--ro-bind', inputs, '/workspace', '--bind', out, '/out', '--chdir', '/out']
                for tree in TREES:
                    box.extend(['--ro-bind', root / tree, '/' + tree])
                begun = True
                response = dict(ok=True, environment=PIN)
            elif begun and op == 'file' and not used:
                path, text = request.get('path'), request.get('text')
                if not _relative(path) or not isinstance(text, str):
                    raise ValueError('invalid proof input')
                data = text.encode()
                size += len(data)
                if size > 128 << 20 or len(files) >= 16384:
                    raise ValueError('proof inputs exceed session limit')
                target = inputs / path
                target.parent.mkdir(parents=True, exist_ok=True)
                with target.open('xb') as dest:
                    dest.write(data)
                files[path] = target
                response = dict(ok=True)
            elif begun and op == 'run':
                stage, args, output = request.get('stage'), request.get('args'), request.get('output')
                if not used:
                    digest = _input_digest(files)
                    key = (PIN, scope, digest)
                    if scope:
                        replay = cache.get(key)
                if replay is not None:
                    # Never combine old evidence with newly run stages. All
                    # commands incl. order, flags and output names must match.
                    if len(used) >= len(replay) or replay[len(used)][0] != request:
                        raise ValueError('proof command differs from verified trace')
                    response = dict(replay[len(used)][1], reused=True, elapsed_ms=0, sampled_peak_kib=0)
                    used.add(output)
                else:
                    try:
                        codegen = _validate(stage, args, output, files, products, libs)
                        if output in used:
                            raise ValueError('duplicate proof output')
                        used.add(output)
                        _check_environment(root)
                        response = _run(box, root, parent, stage, args, output, codegen, products, out)
                        _check_environment(root)
                    except HOST_ERRORS as error:
                        response = dict(ok=False, error=str(error)[:4096])
                    response.update(inputs=digest, reused=False)
                    if scope and response['ok']:
                        trace_size += len(line) + len(response['log']) + 1024
                        if (trace_size <= 2 << 20 and not response['code'] and response['artifact']
                                and not response['axioms'] and not response['truncated'] and '--trial' not in args):
                            trace.append((request, response))
            elif begun and op == 'finish' and used and scope:
                # The Rattle side asks only after *all* units passed. Recheck
                # the trust root even on a hit, before releasing any verdict.
                _check_environment(root)
                if replay is not None:
                    if len(used) != len(replay):
                        raise ValueError('incomplete proof replay')
                elif len(trace) == len(used) and trace[-1][0]['stage'] in ('typing', 'verdict'):
                    cache.clear()
                    cache[key] = trace
                response = dict(ok=True)
            else:
                raise ValueError('unexpected proof command')
            connection.sendall(json.dumps(response, ensure_ascii=False).encode() + b'\n')
            if op == 'finish' or not response['ok']:
                return


def _serve(listener, folder, root, sandbox, libs, parent):
    cache = {}
    while parent not in select.select([listener, parent], [], [])[0]:
        connection, _ = listener.accept()
        with connection, tempfile.TemporaryDirectory(dir=folder) as directory:
            try:
                _session(connection, Path(directory), root, sandbox, libs, parent, cache)
            except HOST_ERRORS as error:
                try:
                    connection.sendall(json.dumps(dict(ok=False, error=str(error)[:4096])).encode() + b'\n')
                except OSError:
                    pass  # The server may have closed its side during a stage.


def attach(sandbox, libs, *, allow_proofs):
    """Keep dev.py's exec/stdio lifecycle. Watch its PID even across exec and SIGKILL."""
    cache = Path(os.environ.get('XDG_CACHE_HOME') or Path.home() / '.cache')
    root = Path(os.environ.get('RATTLE_PROOF_DIR') or cache / 'rattle-lsp/proof-3237c14')
    folder = Path(tempfile.mkdtemp(prefix='rattle-proof-', dir='/tmp'))
    path = folder / 'proof.sock'
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as listener:
        listener.bind(str(path))
        listener.listen(1)
        parent = os.pidfd_open(os.getpid())
        if os.fork():
            os.close(parent)
            return ['--ro-bind', path, '/proof.sock']
        try:
            # Never hold the client's stdin/stdout pipes open after the server dies.
            with open(os.devnull, 'r+b') as null:
                for fd in (0, 1, 2):
                    os.dup2(null.fileno(), fd)
            _serve(listener, folder, root if allow_proofs else None, sandbox, libs, parent)
        finally:
            shutil.rmtree(folder)
            os._exit(0)


if __name__ == '__main__':
    try:
        _check_environment(Path(sys.argv[1]))
    except (OSError, ValueError) as error:
        sys.exit(f'proof_host.py: {error}')
