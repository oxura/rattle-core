#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# tables.sh TOP: rebuilds, in the folder tables, the dumps, the casts and the interface that client and held need.
# over.sh calls it in WORK, with the programs built. tables/env then has the translator's settings for a run over the library.
set -euo pipefail
[ -e .mathlib-antt ] || { echo "over.sh calls this, in WORK" >&2; exit 2; }
top=$1; here=$top/tools/port; tr=target-port/release/tr; dump=lean/dump; t=tables; b=$t/base; lean=$LEAN_SYSROOT/bin/lean
# The names that the library was made from: another version of Mathlib has others.
roots=0aad476f7afdd4c40228f70df024d6aec56537d0b2483629ac6f1c574545a684
failed() { echo "tables.sh: $1 failed; see $PWD/$2" >&2; exit 1; }
# A step is left out if an earlier run made it with the same programs, from the same files and compiled Lean.
key() {
  { cat $tr $dump; find -L "$here" "$@" -type f -not -path '*/src/*.rs' -print0 | sort -z | xargs -0 cat
    tr : '\n' <<< "$LEAN_PATH" | tail -n +2 | while read -r d; do [ ! -d "$d" ] || find -L "$d" -name '*.olean' -printf '%P %s %T@\n' | sort; done
  } | sha256sum
}
compile() { (cd "$(dirname "$1")" && LEAN_PATH=$OLDPWD/$t/lean:$LEAN_PATH "$lean" -o "$OLDPWD/$t/lean/$(basename "$1" .lean).olean" "$(basename "$1")"); }
dumped() { LEAN_PATH=$PWD/$t/lean:$LEAN_PATH $dump "$@"; }

# Mathlib, and the files of Lean's core and Batteries that hold plain mathematics.
library() {
  local from=(Mathlib Init.{Prelude,Core,SimpLemmas,PropLemmas,Classical,ByCases,WF,Ext}
    Init.Data.{Nat,Int,List,Fin,Option,Function,Ord,Order,Prod,Sum,Bool,Subtype,Rat,Zero,NeZero,Cast,ULift,PLift,BEq}
    Batteries.{Logic,Data.List,Data.Nat,Data.Fin,Data.Int,Data.Rat,Classes})
  local but=(Linear Internal Simproc Control ControlImpl Impl ToString Repr Monadic ToArray ToArrayImpl UInt SInt BitVec String Array Vector Package Cooper OfNat)
  dumped /dev/null -i Mathlib -i Batteries $(printf -- '-p %s ' "${from[@]}") $(printf -- '-x %s ' "${but[@]}") -k Mathlib -k Init -k Batteries -t 1 -l $t/roots.txt
  # Nothing uses these, and the recursor of Acc.below has no translation.
  sed -i '/^Acc\.\(below\|brecOn\)/d' $t/roots.txt
  dumped $t/library.dump -i Mathlib -i Batteries -f $t/roots.txt
}
solvers() { local m; for m in $(cat $b/solve/ORDER); do compile $b/solve/$m.lean; done; dumped $t/solvers.dump $(printf -- '-m %s ' $(cat $b/solve/ORDER)); }
defaults() { cp "$here/lean/TrDefaults.lean" $t; compile $t/TrDefaults.lean; dumped $t/defaults.dump -m TrDefaults; }
# A file with all that it uses, and a file alone.
whole() { compile $1; dumped $t/$(basename $1 .lean).dump -a $(basename $1 .lean); }
alone() { compile $1 > $3; dumped $2/$(basename $1 .lean).dump -a $(basename $1 .lean) -o 1; }
# Runs a step beside the others, JOBS at a time.
set -m; trap 'for p in $(jobs -p); do kill -- -$p 2> /dev/null || true; done' EXIT
running=0
await() { wait -n || failed "a dump" $t/dumps.log; running=$((running - 1)); }
start() { [ $running -lt "$TR_THREADS" ] || await; "$@" >> $t/dumps.log 2>&1 & running=$((running + 1)); }

if [ "$(cat $t/dumped 2> /dev/null)" != "$(key)" ]; then
  rm -rf $t; mkdir -p $t/lean; cp -rL "$here/base" $b
  start library; start alone $b/refold/TrAux.lean $t $t/TrAux.log; start defaults; start solvers
  start alone $b/notation/TrNote.lean $b/notation $t/TrNote.log
  start alone $b/inst/TrVia.lean $b/inst $b/inst/TrVia.tsv
  for f in $b/TrOv.lean $b/ov/*.lean; do start whole $f; done
  while [ $running -gt 0 ]; do await; done
  [ "$(sha256sum < $t/roots.txt)" = "$roots  -" ] || { echo "this isn't the Mathlib that the library follows (NOTICE.md has its commit)" >&2; exit 2; }
  key > $t/dumped
fi
by_hand=("$top"/src/{Base,SolverAdapter,Link}{,.antt} "$top/coded/src")
names=("$top"/names/[A-Z]*.tsv "$top"/names/{labels,casts,noinst}.tsv)
[ "$(cat $t/made 2> /dev/null)" != "$(key "${names[@]}" "${by_hand[@]}")" ] || exit 0
rm -f $t/made; cp "$top/names/casts.tsv" "$top/names/noinst.tsv" $t
# The translator reads what the library has by hand, under its own name for the library, and Base in its own spelling.
rm -rf $b/src; mkdir $b/src; cp -rL "${by_hand[@]}" $b/src
# It expects the files of coded/src in Base, so they move there, and Eps and eps go back into Base/Choice.antt.
sed -i 's/\bcoded\./mathlib.Base./g' $b/src/src/*.antt $b/src/src/*/*.antt; sed -i '/^pub from coded\./d' $b/src/Base/Choice.antt
sed '1,/^$/d' $b/src/src/Choice.antt >> $b/src/Base/Choice.antt; mv $b/src/src/{Prop.antt,Sets.antt,Sets} $b/src/Base; rm $b/src/src/{Lib,Choice}.antt; rmdir $b/src/src
python3 "$here/link.py" flat "$top" $b/src
find $b/src -name '*.antt' -exec sed -i 's/\bmathlib\./ml./g' {} +
python3 "$here/link.py" names "$top" > $t/names.tsv
python3 "$here/link.py" has "$top" > $t/has.txt
overrides=$t/TrOv.dump; for f in $(LC_ALL=C ls $b/ov); do overrides+=:$t/${f%.lean}.dump; done
printf '%s\n' TR_OV=$overrides TR_EXT=$t/solvers.dump TR_MADE=$t/defaults.dump TR_REFOLD=$t/TrAux.dump \
  TR_NAMES=$t/names.tsv TR_CASTS=$t/casts.tsv TR_NOINST=$t/noinst.tsv > $t/env
set -a; source $t/env; set +a
bash "$here/seal.sh" $tr $t/library.dump $b $t/seal > $t/seal.log 2>&1 || failed "finding the casts" $t/seal.log
TR_EXACT=1 TR_NOPROOF=1 TR_SEAL=$(cat $t/seal/list) $tr run $t/library.dump $t/out $b > $t/tr.log 2>&1 || failed "the translator" $t/tr.log
mv $t/out/interface.tsv $t/out/repaired.txt $t; rm -rf $t/out
printf '%s\n' TR_LIB=$t/interface.tsv TR_LIB_NAMES=$t/has.txt TR_REPAIR=$t/repaired.txt >> $t/env; key "${names[@]}" "${by_hand[@]}" > $t/made
