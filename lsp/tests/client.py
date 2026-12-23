"""python3 tests/client.py ./dev.py — single-file, cooperating Linux clients only."""

import fcntl
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from threading import Barrier

from agents import Client
from project import library

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import plan_client
from plan_client import Refused, canonical, materialize, read_input, require, seal


@contextmanager
def disposable(source):
    source = Path(source).resolve()
    with tempfile.TemporaryDirectory(prefix='client λ ') as directory:
        yield shutil.copytree(source, Path(directory).resolve() / source.name, symlinks=True)


@contextmanager
def mcp(command, root, *options):
    args = [*command, '--workspace', str(root), *options, 'mcp']
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
        try:
            client = Client(process)
            client.begin()
            yield client.call
        finally:
            process.stdin.close()
            process.wait(timeout=5)
        assert process.returncode == 0


def approve(request, receipt):
    pinned = plan_client.approve(request, receipt)
    require(len({edit['file'] for edit in receipt['plan']['edits']}) == 1, 'only one output supported')
    return pinned


@contextmanager
def applying(root, call, request, plan_id, dirty):
    """Use only on a disposable copy. All writers/editors share the directory lock.

    Inspect the staged file inside the block. Only a clean exit publishes it.
    """
    lock = os.open(root, os.O_DIRECTORY)
    try:
        fcntl.flock(lock, fcntl.LOCK_EX)
        require(not dirty, 'dirty buffers')
        replay = call('edit', plan_id=plan_id, **request)
        require(approve(request, replay) == plan_id, 'unapproved replay')
        files = replay['provenance']['files']
        edits = replay['plan']['edits']
        name = edits[0]['file']
        require(len({f['file'] for f in files}) == len(files)
                and [f['file'] for f in files if 'after_sha256' in f] == [name]
                and all(f.get('resolved') != name for f in files), 'invalid manifest')
        output = next(f for f in files if f['file'] == name)
        data = materialize(root, output, edits)
        path = root / name
        with tempfile.TemporaryDirectory(dir=path.parent) as staging:
            candidate = Path(staging) / 'candidate'
            candidate.write_bytes(data)
            candidate.chmod(path.stat().st_mode & 0o777)
            yield candidate
            require(not dirty, 'dirty buffers')
            for entry in files:
                read_input(root, entry)
            # A newly added proof module has no prior file entry to compare.
            # Rediscover inventory under the lock, after staging.
            require(call('diagnostics', snapshot=request['snapshot'])['snapshot'] == request['snapshot'],
                    'stale inventory')
            require(candidate.is_file() and not candidate.is_symlink() and candidate.stat().st_nlink == 1
                    and candidate.read_bytes() == data, 'staging changed')
            os.replace(candidate, path)
    finally:
        os.close(lock)


API = 'pub fn decode(x: u8) -> u8 { x }\n'
APP = '''use data::decode;
mod detail;
pub fn first() -> u8 { /* λ */ 1 }
pub fn second() -> u8 { 2 }
pub fn run() -> u8 { decode(first()) + second() }
'''
SOURCE = 'app/src/lib.rt'
DEPENDENCY = 'data/src/lib.rt'


def body(call, snapshot, target, text):
    info = call('inspect', target=target, sites=True, snapshot=snapshot)
    site, = [s for s in info['sites']['results'] if s['part'] == 'body']
    return dict(target=info['entity']['id'], part='body', expected=site['text'], text=text)


def proposal(call, number):
    snapshot = call('diagnostics')['snapshot']
    first, second = f'{{ /* π */ {number} }}', f'{{ {number + 1} }}'
    request = dict(snapshot=snapshot, constraints={'no_new_dependencies': True}, changes=[
        body(call, snapshot, 'first', first), body(call, snapshot, 'second', second)])
    expected = APP.replace('{ /* λ */ 1 }', first).replace('{ 2 }', second).encode()
    return request, call('edit', **request), expected


@contextmanager
def rejected(reason):
    try:
        yield
    except (Refused, AssertionError) as error:
        assert reason in str(error), error
    else:
        raise AssertionError(f'expected refusal: {reason}')


def tree(root):
    return {str(p.relative_to(root)): p.read_bytes() for p in root.rglob('*') if p.is_file()}


def exercise(root, alice, bob):
    original = tree(root)
    request, receipt, expected = proposal(alice, 10)
    other, alternative, competing = proposal(bob, 99)
    pinned = approve(request, receipt)
    rival = approve(other, alternative)
    assert original.keys() <= {entry['file'] for entry in receipt['provenance']['files']}
    assert tree(root) == original

    multi = dict(request, changes=[*request['changes'], body(alice, request['snapshot'], 'decode', '{ 0 }')])
    with rejected('only one output'):
        approve(multi, alice('edit', **multi))
    extra = dict(request, changes=[body(alice, request['snapshot'], 'first', '{ decode(3) }')])
    blocked = alice('edit', **extra)
    assert 'dependency_added' in blocked['reasons'], blocked
    with rejected('not a ready'):
        approve(extra, blocked)

    forged = deepcopy(receipt)
    forged['plan']['edits'][0]['text'] = '{ 42 }'
    with rejected('receipt checksum'):
        approve(request, forged)
    forged['plan_id'] = seal(forged)
    with rejected('proposal checksum'):
        approve(request, forged)
    forged['provenance']['proposal_sha256'] = sha256(canonical(forged['plan'])).hexdigest()
    forged['plan_id'] = seal(forged)
    with rejected('unrequested change'):
        approve(request, forged)
    relaxed = dict(request, constraints={'no_new_dependencies': False})
    with rejected('changed constraints'):
        approve(relaxed, receipt)

    dirty = set()
    def attempt(params=request, plan_id=pinned):
        return applying(root, bob, params, plan_id, dirty)

    with rejected('stale plan_id'), attempt(relaxed):
        raise AssertionError('accepted changed policy')
    with rejected('stale plan_id'), attempt(plan_id=forged['plan_id']):
        raise AssertionError('accepted a resealed forgery')
    dirty.add(DEPENDENCY)
    with rejected('dirty buffers'), attempt():
        raise AssertionError('replayed against an unsaved editor')
    dirty.clear()
    with rejected('dirty buffers'), attempt():
        dirty.add(SOURCE)
    dirty.clear()
    with rejected('staging changed'), attempt() as candidate:
        candidate.write_bytes(b'tampered')
    assert tree(root) == original

    api = root / DEPENDENCY
    changed = API.replace('{ x }', '{ 0 }').encode()
    api.write_bytes(changed)
    with rejected('stale snapshot'), attempt():
        raise AssertionError('accepted stale input')
    assert tree(root) == original | {DEPENDENCY: changed}
    api.write_bytes(original[DEPENDENCY])

    # External changes after successful replay, before the final comparison.
    for name, data, reason in [(DEPENDENCY, changed, 'input changed'), (DEPENDENCY, None, 'missing'),
                               (SOURCE, b'unsaved work', 'input changed'),
                               ('data/BUILD.bazel', b'# local edit\n', 'input changed'),
                               ('data/specs/Lib.antt', b'-- local edit\n', 'input changed'),
                               ('app/src/detail.rt', b'// new module\n', 'appeared')]:
        path = root / name
        wanted = original.copy()
        with rejected(f'{reason}: {name}'), attempt() as candidate:
            assert candidate.read_bytes() == expected
            if data is None:
                path.unlink()
                del wanted[name]
            else:
                path.write_bytes(data)
                wanted[name] = data
        assert tree(root) == wanted
        if name in original:
            path.write_bytes(original[name])
        else:
            path.unlink()

    added = root / 'data/specs/Added.antt'
    with rejected('stale snapshot'), attempt():
        added.write_text('-- introduced after replay\\n')
    assert tree(root) == original | {'data/specs/Added.antt': added.read_bytes()}
    added.unlink()

    # Same bytes through a different path still violate the read set.
    moved = api.with_name('moved.rt')
    with rejected(f'alias: {DEPENDENCY}'), attempt():
        api.rename(moved)
        api.symlink_to(moved.name)
    assert api.is_symlink() and moved.read_bytes() == original[DEPENDENCY]
    moved.replace(api)
    assert tree(root) == original

    start = Barrier(2)
    def race(call, params, plan_id, output):
        start.wait(timeout=5)
        try:
            with applying(root, call, params, plan_id, dirty) as candidate:
                assert candidate.read_bytes() == output and (root / SOURCE).read_bytes() == original[SOURCE]
        except AssertionError as error:
            assert 'stale snapshot' in str(error), error
            return None
        return output

    # Replay each approval on the other independent MCP connection.
    with (root / SOURCE).open('rb') as reader, ThreadPoolExecutor(2) as pool:
        jobs = [pool.submit(race, alice, other, rival, competing), pool.submit(race, bob, request, pinned, expected)]
        winner, = [data for job in jobs if (data := job.result()) is not None]
        assert reader.read() == original[SOURCE]  # replaced, never modified in place
    assert tree(root) == original | {SOURCE: winner}
    assert alice('diagnostics')['total'] == bob('diagnostics')['total'] == 0


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / 'original'
        library(source, 'data', '', API)
        (source / 'data/specs').mkdir()
        (source / 'data/specs/Lib.antt').write_text('-- read-only input\n')
        app = library(source, 'app', '"//data",', APP)
        (app / 'detail').mkdir()
        (app / 'detail/mod.rs').write_text('pub fn untouched() -> u8 { 0 }\n')
        before = tree(source)
        with disposable(source) as root:
            args = (sys.argv[1:], root, '--target', '//app')
            with mcp(*args) as alice, mcp(*args) as bob:
                exercise(root, alice, bob)
        assert tree(source) == before
