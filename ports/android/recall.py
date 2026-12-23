# SPDX-License-Identifier: Apache-2.0
"""Opt-in, host-local history of semantic anchors, never a source of current evidence."""

from hashlib import sha256
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import incremental
from plan_client import canonical, require


def storage(workspace):
    base = os.getenv('XDG_STATE_HOME') or os.getenv('LOCALAPPDATA') or Path.home() / '.local/state'
    root = workspace.resolve()
    directory = Path(base) / 'rattle' / 'memory' / sha256(os.fsencode(root)).hexdigest()
    require(directory.is_absolute() and not directory.resolve().is_relative_to(root), 'memory must be outside the project')
    return directory


def load(directory):
    file = directory / 'anchors.json'
    if not file.exists():
        return []
    require(file.is_file() and not file.is_symlink() and file.stat().st_size <= 1048576, 'invalid memory file')
    data = json.loads(file.read_bytes())
    require(isinstance(data, dict) and data.get('version') == 1 and isinstance(data.get('entries'), list)
            and sha256(canonical(data['entries'])).hexdigest() == data.get('sha256'), 'damaged project memory')
    return data['entries']


def remember(workspace, operation, result):
    # Store names, outcomes and digests only: no screen text, source bodies,
    # device IDs, unreviewed edit text or executable plans.
    contexts = [result if operation == 'context' else result.get('context')]
    contexts.extend(edge['context'] for edge in result.get('edges', []) if 'context' in edge)
    symbols = {}
    for context in contexts:
        if not context or 'path' not in context:
            continue
        symbols[context['path']] = context['file']
        for row in context['context']:
            if row.get('via') in ('calls', 'call_path') and row.get('evidence') == 'compiler':
                symbols.setdefault(row['path'], None)
        for hop in context.get('static_path', []):
            symbols.setdefault(hop['path'], None)
    item = dict(operation=operation, snapshot=result['snapshot'], outcome=result['status'],
                symbols=dict(list(symbols.items())[:32]))
    if 'reproduction' in result:
        item.update(reproduction=result['reproduction'])
    if operation == 'explore':
        item.update(states=len(result['states']), transitions=len(result['edges']))
    variants = result.get('alternatives', [result])
    item['candidates'] = {v['candidate_id']: v['status'] for v in variants if 'candidate_id' in v}
    directory = storage(workspace)
    directory.mkdir(parents=True, mode=0o700, exist_ok=True)
    with incremental.lock(directory):
        entries = [item] + [old for old in load(directory) if old != item][:47]
        data = canonical(dict(version=1, entries=entries, sha256=sha256(canonical(entries)).hexdigest()))
        require(len(data) <= 1048576, 'semantic history exceeds 1 MiB')
        with TemporaryDirectory(dir=directory) as folder:
            path = Path(folder) / 'anchors'
            path.write_bytes(data)
            path.replace(directory / 'anchors.json')


def recall(workspace, snapshot, query, limit):
    entries = load(storage(workspace))
    terms = query.casefold().split()
    matched = []
    for entry in entries:
        text = ' '.join([entry['operation'], entry['outcome'], *entry['symbols'],
                         *(p for p in entry['symbols'].values() if p)]).casefold()
        if all(term in text for term in terms):
            matched.append(dict(entry, stale=entry['snapshot'] != snapshot))
    return dict(snapshot=snapshot, basis='historical_only', total=len(matched), results=matched[:limit])
