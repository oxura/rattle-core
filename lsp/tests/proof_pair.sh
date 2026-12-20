#!/usr/bin/env bash
# Standalone, opt-in test after setup.sh. Accepts the same archives as setup-proof.sh.
set -euo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/rattle-proof-pair.XXXXXX")
trap 'rm -rf "$work"' EXIT
env=$work/environment
RATTLE_PROOF_DIR=$env "$repo/setup-proof.sh" "$@"
LOGIC_ARGS=()
while read -r library; do LOGIC_ARGS+=(--logic "$library"); done < "$env/logic/libraries"

run_rattle() {
  bwrap --unshare-all --die-with-parent --new-session --clearenv --dev /dev --proc /proc --tmpfs /tmp \
    --ro-bind "$repo/.toolchain/rattle/bin/rattle" /tools/rattle \
    --ro-bind "$env/checked" /checked --ro-bind "$env/logic" /logic \
    --bind "$1" /work --chdir /work \
    /tools/rattle "${@:2}" --crate-name ProofPair --logic-hashes /logic/hashes \
      --checked-logic /checked "${LOGIC_ARGS[@]}"
}

prepare_case() {
  local dir=$1 body=$2
  mkdir -p "$dir/src" "$dir/proofs"
  cat > "$dir/src/lib.rt" <<EOF
pub fn identity(x: u32) -> u32 ensures { result ≡ x } { $body }
pub fn main() { let _ = identity(1); }
EOF
  cat > "$dir/proofs/Lib.antt" <<'EOF'
from RattleGenerated.Prelude use ThisTarget
from std.Path use refl
mod _ ⦃this_target : ThisTarget⦄ where
  from Rattle.ProofPair.crate.needs use identity-returns-goal
  pub identity-returns {𝓁} : identity-returns-goal {𝓁}
  identity-returns known = refl
EOF
}

positive="$work/positive"
negative="$work/negative"
prepare_case "$positive" x
prepare_case "$negative" 0

printf '%s\n' '== positive: contracts =='
run_rattle "$positive" contracts --output /work/ProofPair.contracts /work/src/lib.rt
printf '%s\n' '== positive: theorem =='
run_rattle "$positive" theorem --contracts /work/ProofPair.contracts \
  --antt Lib.antt=/work/proofs/Lib.antt --output /work/ProofPair.theorem /work/src/lib.rt
printf '%s\n' '== positive: verdict =='
run_rattle "$positive" verdict --output /work/ProofPair.verdict /work/ProofPair.theorem
[[ -s "$positive/ProofPair.theorem" && -s "$positive/ProofPair.verdict" ]] || {
  echo 'error: positive theorem/verdict artifact was not written' >&2
  exit 1
}

printf '%s\n' '== negative: contracts =='
run_rattle "$negative" contracts --output /work/ProofPair.contracts /work/src/lib.rt
printf '%s\n' '== negative: trial goal =='
if run_rattle "$negative" theorem --trial --contracts /work/ProofPair.contracts \
  --output /work/ProofPair.trial /work/src/lib.rt > "$negative/trial.out" 2>&1; then
  echo 'error: negative trial unexpectedly had no open goal' >&2
  exit 1
fi
grep -F 'result = 0' "$negative/trial.out" >/dev/null || {
  cat "$negative/trial.out" >&2
  echo 'error: trial did not report the expected result ≡ x goal' >&2
  exit 1
}
cat "$negative/trial.out"
printf '%s\n' '== negative: same proof must fail =='
if run_rattle "$negative" theorem --contracts /work/ProofPair.contracts \
  --antt Lib.antt=/work/proofs/Lib.antt --output /work/ProofPair.theorem /work/src/lib.rt \
  > "$negative/theorem.out" 2>&1; then
  echo 'error: negative body unexpectedly proved' >&2
  exit 1
else
  status=$?
  cat "$negative/theorem.out"
  [[ "$status" == 1 ]] || { echo "unexpected negative theorem status: $status" >&2; exit "$status"; }
  grep -F 'Path ℕ 0 known.args.x' "$negative/theorem.out" >/dev/null || {
    echo 'error: negative theorem failed for an unexpected reason' >&2
    exit 1
  }
fi
printf '%s\n' 'negative theorem rejected as expected'
