"""Replay the warehouse diagnosis and validate a proposal without applying it."""

import argparse
import json
import os
import subprocess
import sys
from hashlib import sha256
from pathlib import Path
from time import perf_counter

ROOT = Path(__file__).resolve().parent
MAIN = 'src/main.rt'
INPUTS = ('BUILD.bazel', 'proofs/Lib.antt', 'src/inventory.rt', 'src/journal.rt', MAIN)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def connect(process, samples):
    # Keep the same MCP session for the trial, candidate and exact plan replay.
    serial = 0

    def rpc(method, params, notify=False):
        nonlocal serial
        packet = dict(jsonrpc='2.0', method=method, params=params)
        if not notify:
            serial += 1
            packet['id'] = serial
        print(json.dumps(packet), file=process.stdin, flush=True)
        if notify:
            return
        line = process.stdout.readline()
        require(line, f'server closed the connection during {method}')
        reply = json.loads(line)
        require(reply['id'] == serial, 'unexpected response ID')
        if 'error' in reply:
            raise ValueError(reply['error']['message'])
        return reply['result']

    rpc('initialize', dict(protocolVersion='2025-11-25', capabilities={},
                           clientInfo=dict(name='warehouse-demo', version='1')))
    rpc('notifications/initialized', {}, notify=True)

    def call(operation, **params):
        start = perf_counter()
        result = rpc('tools/call', dict(name='rattle_' + operation, arguments=params))
        samples.append((operation, perf_counter() - start, result['content'][0]['text']))
        if result.get('isError'):
            raise ValueError(f"{operation}: {result['content'][0]['text']}")
        return result['structuredContent']

    return call


def locate(query, source):
    context = query('context', task='delivered held serial qty', max_bytes=2048)
    require(context['path'] == 'warehouse::dispatch', 'unexpected task match')
    info = query('inspect', target=context['id'], sites=True)
    entity = info['entity']
    require(entity['evidence'] == 'compiler' and entity['file'] == MAIN, 'unexpected dispatch target')
    target = entity['id']
    print(f"context: {entity['path']} in {entity['file']}")
    require(info['sites']['next_offset'] is None, 'incomplete dispatch sites')
    sites = info['sites']['results']
    body, = [site['text'] for site in sites if site['part'] == 'body']
    require('let after = post(s, qty);' in body, 'expected the stock update in dispatch')
    print('inspect:', ' '.join(body.split()))

    # Both calls take an s. Use the enclosing expression's byte range, not occurrence order.
    expressions = [site for site in sites if site['part'] == 'expression']
    record, = [site for site in expressions if site['text'] == 'record(s, serial)']
    left, right = record['bytes']
    argument, = [site for site in expressions if site['text'] == 's'
                 and left < site['bytes'][0] < site['bytes'][1] < right]
    start, end = argument['bytes']
    require(source[left:right] == record['text'].encode() and source[start:end] == b's',
            'inspected call does not match disk')

    impact = query('impact', target=target)
    caller, = [edge['source'] for edge in impact['confirmed'] if edge['relation'] == 'calls']
    require(caller['name'] == 'main', 'expected a direct call from main')
    main = query('inspect', target=caller['id'], sites=True)
    declaration, = [s['text'] for s in main['sites']['results'] if s['part'] == 'declaration']
    require('result ≡ 13' in declaration and 'Stock { free: 4, held: 8, sent: 10 }' in declaration
            and 'dispatch(initial, 3, 27)' in declaration, 'expected the warehouse example in main')
    print(f"impact: {caller['path']} calls dispatch. For qty 3, expect 5 held and 13 delivered, not 8 and 10.")
    change = dict(target=target, part='expression', expression=argument['expression'], expected='s', text='after')
    return change, start, end


def proof_digest(files):
    # The prover receives sources and AnTT modules, not the build manifest.
    digest = sha256()
    for name in sorted(files):
        if name.endswith(('.rt', '.antt')):
            for data in (name.encode(), files[name]):
                digest.update(len(data).to_bytes(8, 'big'))
                digest.update(data)
    return digest.hexdigest()


def diagnose(query, target, files):
    response = query('proof', target=target)
    trial, = response['alternatives']
    require(trial['status'] == 'not_verified', f"proof: {trial['status']}: {trial['reason']}")
    require(trial['candidate'] == response['snapshot'] and trial['inputs_sha256'] == proof_digest(files)
            and not response['allowed_axioms'] and not trial['mir_verdicts'], 'unexpected trial inputs or verdict')
    stage = trial['stages'][-1]
    require(stage['stage'] == 'trial' and stage['status'] == 'rejected' and not stage['goals_limited'],
            'expected a rejected trial with complete diagnostics')
    goals = [g for g in stage['goals'] if g['function'] == 'dispatch']
    require(len(goals) == 2 and {g['contracts'][0] for g in goals} == {
        'result.open + qty ≡ s.held', 'result.delivered ≡ s.sent + qty'}, 'unexpected dispatch goals')
    for goal in goals:
        print(f"proof: dispatch {goal['name']} failed: {goal['contracts'][0]}")
    return trial['environment']


def checksum(value):
    text = json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':'), allow_nan=False)
    return sha256(text.encode()).hexdigest()


def check_receipt(result, constraints, expected, environment, candidate):
    require(result['status'] == 'ready' and not result['reasons'], f"edit blocked: {result['reasons']}")
    require(result['operation'] == 'edit' and result['applied'] is False and result['constraints'] == constraints,
            'unexpected edit policy or operation')
    plan = result['plan']
    require(plan['coordinates'] == 'base_utf8_half_open' and plan['edits'] == [expected], 'unexpected edit plan')
    require(checksum(plan) == result['provenance']['proposal_sha256'], 'proposal checksum mismatch')
    require(checksum({k: v for k, v in result.items() if k != 'plan_id'}) == result['plan_id'],
            'plan_id checksum mismatch')
    preview = result['preview']
    require(preview['status'] == 'checked' and preview['diagnostics']['after'] == 0
            and preview['contracts']['written'] == 'unchanged'
            and preview['interfaces']['changed'] == preview['interfaces']['unavailable'] == 0
            and preview['dependencies']['added'] == preview['partial_comparisons'] == preview['indirect_sites'] == 0,
            'incomplete or unsafe preview')
    print('edit: record(after, serial); checked, written contracts and API unchanged, no new dependencies')
    proof = result['proof']
    if constraints['require'] == 'check':
        require(proof is None, 'unexpected proof in check mode')
        print('proof: not requested')
        return
    require(proof['status'] == 'mir_verdict' and proof['mir_verdicts'] == 1 and proof['axiom_policy'] == 'deny'
            and proof['scope'] == 'all_plan_units' and proof['environment'] == environment
            and proof['inputs_sha256'] == proof_digest(candidate), 'wrong verification scope, inputs or verdict')
    stages = proof['stages']
    expected_stages = [('inventory', step) for step in ('interface', 'contracts', 'theorem', 'typing')]
    expected_stages += [('warehouse', step) for step in ('contracts', 'theorem', 'verdict')]
    require([(s['unit'], s['stage']) for s in stages] == expected_stages
            and all(s['status'] == 'passed' and s['artifact'] and len(bytes.fromhex(s['sha256'])) == 32
                    and not s['axioms'] for s in stages), 'incomplete verification evidence')
    print(f"proof: mir_verdict; verdict SHA-256 {stages[-1]['sha256']}")


def check_files(entries, files, output):
    manifest = {entry['file']: entry for entry in entries}
    require(len(entries) == len(manifest), 'duplicate manifest entry')
    for name, data in files.items():
        path = ROOT / name
        require(path.resolve() == path and path.read_bytes() == data, f'input changed: {name}')
        expected = dict(file=name, before_sha256=sha256(data).hexdigest())
        if name == MAIN:
            expected['after_sha256'] = sha256(output).hexdigest()
        require(manifest.pop(name, None) == expected, f'input or output hash mismatch: {name}')
    # Module lookup can also depend on a path *not* existing.
    for name, entry in manifest.items():
        path = ROOT / name
        require(entry == dict(file=name, before_sha256=None) and path.is_relative_to(ROOT)
                and path.resolve() == path and not os.path.lexists(path), f'unexpected input: {name}')


def run(call, verify):
    baseline = call('diagnostics')
    require(baseline['status'] == 'checked' and baseline['total'] == 0, 'expected clean warehouse diagnostics')
    snapshot = baseline['snapshot']
    print(f'diagnostics: checked, 0 errors (snapshot {snapshot})')

    def query(operation, **params):
        answer = call(operation, snapshot=snapshot, **params)
        require(answer['snapshot'] == snapshot and answer['basis'] == 'disk', 'wrong disk snapshot')
        return answer

    files = {name: (ROOT / name).read_bytes() for name in INPUTS}
    source = files[MAIN]
    change, start, end = locate(query, source)
    environment = diagnose(query, change['target'], files) if verify else None
    constraints = dict(preserve_api=True, no_new_dependencies=True, require='verify' if verify else 'check')
    request = dict(changes=[change], constraints=constraints)
    receipt = query('edit', **request)
    output = source[:start] + change['text'].encode() + source[end:]
    expected = dict(change, file=MAIN, start=start, end=end)
    check_receipt(receipt, constraints, expected, environment, files | {MAIN: output})
    require(query('edit', plan_id=receipt['plan_id'], **request) == receipt, 'plan replay differs')
    check_files(receipt['provenance']['files'], files, output)
    require(query('diagnostics') == baseline, 'workspace changed during replay')
    print(f"plan_id: {receipt['plan_id']}")
    print('Replay and file hashes match. Nothing applied.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tokens', action='store_true', help='also count response tokens using optional tiktoken (o200k_base)')
    parser.add_argument('--verify', action='store_true', help='show failed goals and require a MIR verdict')
    parser.add_argument('--server', default=ROOT.parent.parent / 'lsp/dev.py', help='launcher path (default: checkout lsp/dev.py)')
    args = parser.parse_args()
    try:
        samples = []
        if args.tokens:
            import tiktoken
            encoding = tiktoken.get_encoding('o200k_base')
        with subprocess.Popen([args.server, '--workspace', ROOT, 'mcp'], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, encoding='utf-8') as server:
            run(connect(server, samples), args.verify)
        require(server.returncode == 0, f'server exited with status {server.returncode}')
        # Count one compact result per call, not the duplicate MCP envelope or model reasoning.
        print(f'{len(samples)} calls, {sum(t for _, t, _ in samples):.3f}s in tools, '
              f'{sum(len(s.encode()) for _, _, s in samples)} response bytes')
        if args.tokens:
            counts = [len(encoding.encode_ordinary(text)) for _, _, text in samples]
            print(f'{sum(counts)} o200k_base response tokens:', ', '.join(
                f'{sample[0]}={n}' for sample, n in zip(samples, counts)))
    except (OSError, ValueError, KeyError, ImportError) as error:
        sys.exit(f'warehouse: {error}')
