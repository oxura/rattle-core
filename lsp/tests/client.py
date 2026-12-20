"""python3 tests/client.py ./dev.py — single-file, cooperating Linux clients only."""

import fcntl
import json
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


class Refused(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Refused(reason)


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


def seal(receipt):
    return sha256(canonical({k: v for k, v in receipt.items() if k != 'plan_id'})).hexdigest()


def approve(request, receipt):
    """Return the immutable ID to keep separately from the editable JSON."""
    require(seal(receipt) == receipt['plan_id'], 'receipt checksum')
    require(receipt['operation'] == 'edit' and receipt['basis'] == 'disk' and receipt['applied'] is False
            and receipt['snapshot'] == request['snapshot'] and receipt['status'] == 'ready'
            and not receipt['reasons'], 'not a ready disk proposal')
    require(set(receipt['client_requires']) == {'lock_workspace', 'no_dirty_buffers', 'replay_plan_id',
            'compare_all_inputs', 'atomic_replace_not_in_place', 'check_output_hashes'}, 'unknown obligations')
    provenance, plan = receipt['provenance'], receipt['plan']
    require(provenance['scheme'] == 'sha256-sorted-compact-utf8-json-v1'
            and sha256(canonical(plan)).hexdigest() == provenance['proposal_sha256'], 'proposal checksum')
    require(plan['coordinates'] == 'base_utf8_half_open' and plan['order'] == 'descending_per_file', 'coordinates')
    requested = sorted(map(canonical, request['changes']))
    proposed = sorted(canonical({k: v for k, v in edit.items() if k not in ('file', 'start', 'end')})
                      for edit in plan['edits'])
    require(requested == proposed, 'unrequested change')
    require(len({edit['file'] for edit in plan['edits']}) == 1, 'only one output supported')

    policy = dict(preserve_api=True, no_new_dependencies=False, require='check') | request.get('constraints', {})
    require(canonical(policy) == canonical(receipt['constraints']), 'changed constraints')
    preview = receipt['preview']
    diagnostics = preview['diagnostics']
    require(preview['status'] == 'checked' and preview['contracts']['written'] == 'unchanged'
            and diagnostics['after'] == diagnostics['not_observed'] == 0
            and diagnostics['removed'] == diagnostics['before'], 'unsafe preview')
    if policy['preserve_api']:
        require(preview['interfaces']['changed'] == preview['interfaces']['unavailable'] == 0, 'API drift')
    if policy['no_new_dependencies']:
        require(preview['dependencies']['added'] == preview['partial_comparisons'] == preview['indirect_sites'] == 0,
                'dependency drift')
    proof = receipt['proof']
    if policy['require'] == 'check':
        require(proof is None, 'unexpected proof')
    else:
        allowed = {'trial': ('trial_passed',), 'verify': ('typed_theorems', 'mir_verdict')}
        require(proof and proof['scope'] == 'all_plan_units' and proof['axiom_policy'] == 'deny'
                and proof['status'] in allowed[policy['require']]
                and (proof['status'] != 'mir_verdict' or proof['mir_verdicts'] > 0), 'unmet proof requirement')
    return receipt['plan_id']


def local(root, name):
    relative = Path(name)
    require(relative.parts and not relative.is_absolute() and '..' not in relative.parts
            and relative.as_posix() == name, 'unsafe path')
    return root / relative


def read_input(root, entry):
    name = entry['file']
    path = local(root, name)
    require(path.resolve() == local(root, entry.get('resolved', name)), f'alias: {name}')
    if entry['before_sha256'] is None:
        require(not os.path.lexists(path), f'appeared: {name}')
        return None
    require(path.is_file(), f'missing: {name}')
    if 'after_sha256' in entry:
        require('resolved' not in entry and path.stat().st_nlink == 1, f'aliased output: {name}')
    data = path.read_bytes()
    require(sha256(data).hexdigest() == entry['before_sha256'], f'input changed: {name}')
    return data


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
        data = read_input(root, output)
        require(data is not None and name.endswith(('.rt', '.rs')), 'expected existing source')
        data = bytearray(data)
        limit = len(data)
        for edit in edits:
            start, end = edit['start'], edit['end']
            require(type(start) is type(end) is int and 0 <= start < end <= limit, 'invalid or overlapping edits')
            require(data[start:end] == edit['expected'].encode(), 'old text mismatch')
            data[start:end] = edit['text'].encode()
            limit = start
        require(sha256(data).hexdigest() == output['after_sha256'], 'new text mismatch')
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
