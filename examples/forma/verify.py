# SPDX-License-Identifier: Apache-2.0
"""Prove the exact Android transfer module and reject six contract-preserving edits."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
DRIVER = HERE.parents[1] / 'lsp/dev.py'
MAIN = """mod transfer;
use transfer::{Accounts, transfer};

#[total]
fn main() -> u8
    ensures { result ≡ 21 }
{
    let first = transfer(Accounts { source: 50, target: 1, revision: 0 }, 0, 20);
    transfer(first, 0, 20).target as u8
}
"""


def call(root, operation, **params):
    result = subprocess.check_output([DRIVER, '--workspace', root, operation, '--params', '-'],
                                     text=True, input=json.dumps(params), timeout=120)
    return json.loads(result)


def prove(root):
    (root / 'src').mkdir()
    (root / 'proofs').mkdir()
    (root / 'BUILD.bazel').write_text('rattle_binary(name="forma")\n')
    (root / 'src/main.rt').write_text(MAIN)
    (root / 'proofs/Lib.antt').write_text('pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n')
    module = (HERE / 'transfer.rt').read_bytes()
    (root / 'src/transfer.rt').write_bytes(module)
    source = module.decode()
    variants = []
    for name, old, new in [('lost-credit', 'target: a.target + cents', 'target: a.target'),
                           ('lost-debit', 'source: a.source - cents', 'source: a.source'),
                           ('replay', 'expected != a.revision', 'expected > a.revision'),
                           ('overdraft', 'cents > a.source', 'cents < a.source'),
                           ('overflow', 'cents > 4294967295 - a.target', 'cents > 4294967295'),
                           ('zero', 'cents == 0', 'cents == 1')]:
        if source.count(old) != 1:
            raise ValueError('ambiguous mutation: ' + name)
        variants.append(dict(name=name, edits=[dict(file='src/transfer.rt', text=source.replace(old, new))]))
    clean = call(root, 'diagnostics')
    if clean['total']:
        raise RuntimeError(clean)
    snapshot = clean['snapshot']
    response = call(root, 'verify', snapshot=snapshot)
    good, = response['alternatives']
    if (response['allowed_axioms'] or good['status'] != 'mir_verdict' or good['mir_verdicts'] != 1
            or [s['stage'] for s in good['stages']] != ['contracts', 'theorem', 'verdict']
            or any(s['axioms'] or s['status'] != 'passed' or not s['artifact'] for s in good['stages'])):
        raise RuntimeError(good)
    print('transfer.rt', hashlib.sha256(module).hexdigest(), 'MIR verdict', good['stages'][-1]['sha256'], flush=True)
    for i in range(0, len(variants), 2):
        pair = variants[i:i+2]
        preview = call(root, 'preview', snapshot=snapshot, alternatives=pair)
        for edit, result in zip(pair, preview['alternatives'], strict=True):
            if result['status'] != 'checked' or result['contracts']['written'] != 'unchanged':
                raise RuntimeError(result)
            edit['candidate'] = result['candidate']
        proof = call(root, 'verify', snapshot=snapshot, alternatives=pair)
        for edit, result in zip(pair, proof['alternatives'], strict=True):
            stage = result['stages'][-1]
            if (result['candidate'] != edit['candidate'] or result['status'] != 'not_verified'
                    or result['mir_verdicts'] or stage['stage'] != 'theorem' or stage['status'] != 'rejected'
                    or not any(g['function_location']['file'] == '/workspace/src/transfer.rt' for g in stage['goals'])):
                raise RuntimeError(result)
            print(edit['name'], 'rejected by theorem checker')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='forma-proof-') as path:
        prove(Path(path))
