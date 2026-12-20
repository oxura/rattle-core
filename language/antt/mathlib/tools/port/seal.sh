#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# seal.sh TR DUMP BASE DIR [BELOW]: finds the casts that Lean's types and bodies need where definitions are shut, and writes DIR/list, the value for TR_SEAL.
# Each round of 'tr seal' starts from what the round before found. The rounds go on until one changes nothing; for the library, twice (see below).
# With BELOW, the list of a library's casts, only the declarations that the library lacks get casts.
set -euo pipefail
tr=$1; dump=$2; base=$3; dir=$4; below=${5:-}
[ -e .mathlib-antt ] && [[ $dir != /* && $dir != *..* ]] || { echo "seal.sh runs in WORK, and DIR is a folder inside it" >&2; exit 2; }
rm -rf "$dir"; mkdir -p "$dir"; : > "$dir/all.loose"; : > "$dir/0.seal.rows"
TR_WRAPS=1 TR_SEAL=${below:-:} "$tr" seal "$dump" "$dir/wraps.seal" "$base"
first=${below:+$below:}$dir/wraps.seal:$dir/all.loose; list=$first
for k in $(seq 60); do
  # In the library, the types of base/BOXED.txt become records from the fourth round on, where most casts are found.
  if [ -z "$below" ] && [ "$k" -le 3 ]; then export TR_BOXED=; else unset TR_BOXED; fi
  TR_SEAL=$list "$tr" seal "$dump" "$dir/$k.seal" "$base"
  list=$first:$dir/$k.seal; echo "$list" > "$dir/list"
  changed=$(diff "$dir/$k.seal.rows" "$dir/$((k - 1)).seal.rows" | grep -c '^[<>]' || true)
  # From the third round on, a definition outside the libraries is opened if it alone makes a cast needed.
  if [ "$k" -gt 2 ] && ! cmp -s "$dir/$k.seal.loose" "$dir/all.loose"; then cp "$dir/$k.seal.loose" "$dir/all.loose"; changed=$((changed + 1)); fi
  echo "round $k: $changed changes"
  rm -f "$dir/$((k - 1)).seal"
  if [ "$changed" = 0 ] && [ -n "$below" ] && [ "$k" -gt 2 ]; then exit 0; fi
  if [ "$changed" = 0 ] && [ "$k" -gt 4 ]; then
    # The library then gives names to the structures that are cast field by field, and goes on.
    [ -z "${TR_NAMED:-}" ] || exit 0
    export TR_NAMED=1
  fi
done
echo "the casts still changed after 60 rounds" >&2; exit 1
