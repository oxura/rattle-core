# SPDX-License-Identifier: Apache-2.0
"""Validate a Rattle edit receipt and materialize file bytes. Never publish them."""

import json
import os
from hashlib import sha256
from pathlib import Path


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


def materialize(root, output, edits):
    name = output['file']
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
    return data
