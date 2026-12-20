"""Real upstream only. After setup-proof.sh: python3 tests/verification.py ./dev.py"""

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from agents import Client

SOURCE = '''#[total]
pub fn sum(x: u32, y: u32) -> u32
    requires { x + y < 2 ^ 32 }
    ensures { result ≡ x + y }
{ x + y }

fn main() -> u8
    ensures { result ≡ 7 }
{ sum(3, 4) as u8 }
'''
TACTIC = 'pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n'
# Adapted from Rattle tests/prover/axioms/refusals.sh (Copyright 2026
# Anthropic PBC, Apache-2.0). This is a true lemma, but its proof
# uses classical reasoning not granted by our policy.
CLASSICAL = TACTIC + '''from Prim.Axiom use lem
from Prim.Native.Nat use ◌≤◌
from native.Bridge use le_prop
pub classically : 1 ≤ 9
classically = elim (lem (1 ≤ 9) le_prop) [ yes it ↦ it | no _ ↦ omega ]
'''


def answer(result):
    assert not result['applied'] and not result['allowed_axioms']
    only, = result['alternatives']
    return only


def edit(expression):
    return {'file': 'src/main.rt', 'text': SOURCE.replace('{ x + y }', '{ ' + expression + ' }')}


def run(client, command, root):
    call = client.call
    initial = call('diagnostics')
    snap = initial['snapshot']
    assert initial['total'] == 0
    current = answer(call('verify'))
    assert current['status'] == 'mir_verdict', current
    assert [s['stage'] for s in current['stages']] == ['contracts', 'theorem', 'verdict']
    assert all(s['status'] == 'passed' and s['artifact'] and len(s['sha256']) == 64 and not s['axioms']
               for s in current['stages'])
    assert current['mir_verdicts'] == 1
    assert len(current['inputs_sha256']) == 64 and len(current['environment']) == 64
    assert not any(s['reused'] for s in current['stages'])
    replay = answer(call('verify', snapshot=snap))
    assert replay['status'] == 'mir_verdict' and all(s['reused'] for s in replay['stages']), replay
    assert [s['sha256'] for s in replay['stages']] == [s['sha256'] for s in current['stages']]
    assert replay['inputs_sha256'] == current['inputs_sha256']
    # Neither a trial nor an invalid AnTT script may inherit the prior verdict.
    trial = answer(call('proof', snapshot=snap))
    assert trial['status'] == 'trial_passed' and not trial['mir_verdicts']
    assert not any(s['reused'] for s in trial['stages'])
    invalid_proof = dict(file='proofs/Lib.antt', text='not a proof')
    for _ in range(2):
        failure = answer(call('verify', snapshot=snap, proofs=[invalid_proof]))
        assert failure['status'] == 'not_verified' and not any(s['reused'] for s in failure['stages'])
        assert failure['inputs_sha256'] != current['inputs_sha256']
    assert all(s['reused'] for s in answer(call('verify'))['stages'])
    bad, good = [edit(x) for x in ('x', 'y + x')]
    variants = [{'name': 'first-arg', 'edits': [bad]}, {'name': 'commute', 'edits': [good]}]
    preview = call('preview', snapshot=snap, alternatives=variants)
    for variant, tested in zip(variants, preview['alternatives'], strict=True):
        assert tested['status'] == 'checked' and tested['contracts']['written'] == 'unchanged'
        variant['candidate'] = tested['candidate']
    result = call('verify', snapshot=snap, alternatives=variants)
    rejected, accepted = result['alternatives']
    assert not any(s['reused'] for choice in (rejected, accepted) for s in choice['stages'])
    assert rejected['status'] == 'not_verified' and not rejected['mir_verdicts'], rejected
    fail = rejected['stages'][-1]
    assert fail['stage'] == 'theorem' and fail['status'] == 'rejected' and not fail['artifact'], fail
    goal = next(g for g in fail['goals'] if g['function'] == 'sum' and g['name'] == 'returns')
    assert 'result ≡ x + y' in goal['goal'] and any('requires' in h for h in goal['hypotheses']), goal
    assert any('known.args' in n for n in goal['notes']), goal
    assert accepted['status'] == 'mir_verdict' and accepted['candidate'] == variants[1]['candidate'], accepted
    assert len({v['inputs_sha256'] for v in [current, rejected, accepted]}) == 3
    assert call('diagnostics') == initial
    assert (root / 'src/main.rt').read_text() == SOURCE
    assert (root / 'proofs/Lib.antt').read_text() == TACTIC
    call('proof', edits=[bad], error='requires a snapshot')
    call('verify', snapshot=snap, candidate=variants[1]['candidate'], edits=[bad], error='stale candidate')
    call('verify', snapshot=snap, axioms=['Prim.Axiom.lem'], error='unknown')
    for path in ('specs/Lib.antt', 'lemmas/Lib.antt', 'proofs/Impls.antt', 'proofs/Impls/B.antt',
                 'proofs/../specs/Lib.antt', '/workspace/proofs/Lib.antt', 'proofs/Lib.antt.cache'):
        call('verify', snapshot=snap, proofs=[{'file': path, 'text': TACTIC}], error='')
    renamed = dict(file='src/main.rt', text=SOURCE.replace('x: u32, y: u32', 'y: u32, x: u32'))
    guard = answer(call('verify', snapshot=snap, edits=[renamed]))
    assert guard['status'] == 'protected' and not guard['stages'], guard
    changed = dict(file='src/main.rt', text=SOURCE.replace('result ≡ x + y', 'result ≡ x'))
    protected = answer(call('verify', snapshot=snap, edits=[changed]))
    assert protected['status'] == 'protected' and not protected['stages'], protected
    invalid = answer(call('verify', snapshot=snap, edits=[edit('false')]))
    assert invalid['status'] == 'invalid' and invalid['preview']['diagnostics']['added'], invalid
    assert invalid['diagnostics']['results'][0]['category'] == 'type' and not invalid['stages']
    proof_file = root / 'proofs/Lib.antt'
    disallowed = answer(call('verify', snapshot=snap, proofs=[dict(file='proofs/Lib.antt', text=CLASSICAL)]))
    refusal = disallowed['stages'][-1]
    assert refusal['status'] == 'axioms_refused' and 'Prim.Axiom.lem' in refusal['log'], disallowed
    assert not disallowed['mir_verdicts'] and proof_file.read_text() == TACTIC
    lemmas = root / 'lemmas'
    lemmas.mkdir()
    lemma = lemmas / 'Law.antt'
    lemma.write_text('-- changed lemma\n')
    call('proof', snapshot=snap, error='stale snapshot')
    lemma.unlink()
    missing_main = answer(call('verify', snapshot=snap, edits=[
        dict(file='src/main.rt', text=SOURCE.split('fn main()')[0])]))
    assert missing_main['status'] == 'invalid' and not missing_main['stages'], missing_main
    proof_file.unlink()
    call('verify', snapshot=snap, error='stale snapshot')
    proof = call('proof', target='sum')
    trial = answer(proof)
    assert trial['status'] == 'not_verified' and trial['stages'][-1]['stage'] == 'trial', trial
    assert trial['stages'][-1]['goals'] and 'proof_template' in trial['stages'][-1]['goals'][0]
    assert len(trial['contracts']) == 1 and trial['contracts'][0]['path'] == 'sum_app::sum'
    assert any('ensures' in clause for clause in trial['contracts'][0]['written'])
    def propose(text):
        return answer(call('proof', snapshot=proof['snapshot'], proofs=[dict(file='proofs/Lib.antt', text=text)]))
    fixed = propose(TACTIC)
    assert fixed['status'] == 'trial_passed' and not fixed['mir_verdicts'], fixed
    assert not fixed['stages'][-1]['artifact'] and not proof_file.exists()
    assert fixed['inputs_sha256'] == current['inputs_sha256']
    malformed = propose('not a valid proof !!!')
    assert malformed['status'] == 'not_verified' and malformed['stages'][1]['status'] == 'rejected', malformed
    assert malformed['stages'][-1]['stage'] == 'without_proofs' and malformed['stages'][-1]['goals']
    assert not proof_file.exists() and (root / 'src/main.rt').read_text() == SOURCE
    # A build with extra assumptions cannot silently acquire the default strict policy.
    (root / 'BUILD.bazel').write_text('rattle_binary(name="sum_app", axioms=["Prim.Axiom.lem"])\n')
    call('verify', error='configuration changed')
    unsupported = answer(json.loads(subprocess.check_output([*command, 'verify'], timeout=20)))
    assert unsupported['status'] == 'unsupported' and 'axioms' in unsupported['reason'] and not unsupported['stages']


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='proof λ ') as d:
        root = Path(d)
        (root / 'src').mkdir()
        (root / 'proofs').mkdir()
        (root / 'src/main.rt').write_text(SOURCE)
        (root / 'proofs/Lib.antt').write_text(TACTIC)
        (root / 'BUILD.bazel').write_text('rattle_binary(name="sum_app")\n')
        command = [*sys.argv[1:], '--workspace', d]
        with subprocess.Popen([*command, 'mcp'], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
            try:
                client = Client(process)
                client.begin()
                run(client, command, root)
            finally:
                process.stdin.close()
                process.wait(timeout=5)
            assert process.returncode == 0
        env = dict(os.environ, RATTLE_PROOF_DIR=str(root / 'absent'))
        (root / 'BUILD.bazel').write_text('rattle_binary(name="sum_app")\n')
        unavailable = answer(json.loads(subprocess.check_output([*command, 'verify'], env=env, timeout=10)))
        assert unavailable['status'] == 'unavailable' and not unavailable['stages'], unavailable
