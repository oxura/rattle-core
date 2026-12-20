-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import Mathlib
/-! The notation of the readable layer (src/note.rs reads this text and TrNote.dump; tables.sh makes the dump).
note NAME "MAIN FORM FIXITY FLAGS" x y := term     an abbrev MAIN with the explicit arguments x y; where the term stands, MAIN is written.
  FORM: for a proposition, MAIN is its code and FORM its type; else -. FIXITY: l70, r80, n50 or -.
  FLAGS: @MODULE (base has it there: no slot), num=x (only if x is made of numerals), lit=x (only if x is a numeral), also (a further pattern of MAIN),
  head=x,C,D (only if x begins with C or D), late=x (x is implicit, and is written behind the first argument, whose type names it),
  var=x (only if x is a variable), levels (only at the levels of the row), wrap=x,y (a category that is no variable is written ⌜ C ⌝),
  pattern (a constructor: it serves in patterns too), soft (the instance alone decides, the types may be spelled otherwise), cat (only where a category is written), shown (only where the instance has to be written), el (FORM is El of the code), twin=C and alone=C (where C is, or is not, one of antt's own), first (before all other rows), novar=x (x is no variable), never (a lemma under an operator's name; nothing is matched), keep (instances keep the names of their holes).
rule NAME "FLAGS" := lhs ⇒ rhs                     lhs is written as rhs; FLAGS: -, checked (only where the type is known), after (its last argument is in notation), lit=x.
Holes ?x are the variables; what Lean leaves open becomes an implicit or instance binder. The first row that fits is taken. -/
open Lean Elab Command Term Meta
namespace TrMeta
partial def order (ms : Array MVarId) (xs : Array MVarId) : MetaM (Array MVarId) := do
  let deps (m : MVarId) : MetaM (Array MVarId) := do getMVars (← instantiateMVars (← m.getType))
  let mut out : Array MVarId := #[]
  let mut rest := ms.filter (!xs.contains ·)
  let mut ex := xs.toList
  for _ in [0:ms.size + 2] do
    let mut more := true
    while more do
      more := false
      for m in rest do
        if !out.contains m && (← deps m).all out.contains then out := out.push m; more := true
    match ex with
    | x :: r => unless (← deps x).all out.contains do throwError "the type of an argument names a later one"
                out := out.push x; ex := r
    | [] => pure ()
  unless out.size == ms.size do throwError "no order"
  return out
partial def close (es : Array Expr) : MetaM (Array MVarId) := do
  let mut out : Array MVarId := #[]
  let mut todo : List MVarId := []
  for e in es do todo := todo ++ (← getMVars (← instantiateMVars e)).toList
  while !todo.isEmpty do
    let m := todo.head!; todo := todo.tail!
    if out.contains m then continue
    out := out.push m
    todo := todo ++ (← getMVars (← instantiateMVars (← m.getType))).toList
  return out
def finish (n : Name) (xs : Array Name) (ty val : Expr) (thm : Bool) (keep := true) : TermElabM Unit := do
  let ms ← close #[val, ty]
  let ex ← xs.mapM fun x => do
    let some m ← ms.findM? (fun m => return (← m.getDecl).userName == x) | throwError "no hole {x}"
    pure m
  let ms ← order ms ex
  let names := (← get).mvarArgNames
  let mut info : Array (Name × BinderInfo) := #[]
  let mut rigid : Array MVarId := #[]
  for m in ex do
    let t ← instantiateMVars (← m.getType)
    let t ← whnfR t
    if let .const c _ := t.getAppFn then if isStructure (← getEnv) c && !isClass (← getEnv) c || isClass (← getEnv) c then
      for a in t.getAppArgs do if let .mvar x := a then rigid := rigid.push x
  for m in ms do
    let d ← m.getDecl
    let cls := (← isClass? (← instantiateMVars d.type)).isSome
    let mut nm := if d.userName.isAnonymous || d.userName.hasMacroScopes || !d.userName.isAtomic then (names.get? m).getD `x else d.userName
    if nm.hasMacroScopes || nm == `self || nm.isAnonymous then nm := if cls then `inst else nm.eraseMacroScopes
    if !keep && cls && !ex.contains m && !rigid.contains m then nm := `inst
    if nm != `inst then while info.any (·.1 == nm) do nm := nm.appendAfter "'"
    info := info.push (nm, if ex.contains m then .default else if cls && !rigid.contains m then .instImplicit else .implicit)
  let go (e : Expr) (lam : Bool) : MetaM Expr := do
    let mut r ← instantiateMVars e
    let mut i := ms.size
    while i > 0 do
      i := i - 1
      let t ← instantiateMVars (← ms[i]!.getType)
      let b := r.abstract #[.mvar ms[i]!]
      r := if lam then .lam info[i]!.1 t b info[i]!.2 else .forallE info[i]!.1 t b info[i]!.2
    return r
  let ty ← levelMVarToParam (← go ty false)
  let val ← levelMVarToParam (← go val true)
  let ty ← instantiateMVars ty; let val ← instantiateMVars val
  let ls := (collectLevelParams (collectLevelParams {} ty) val).params.toList
  if thm then addDecl (.thmDecl { name := n, levelParams := ls, type := ty, value := val })
  else
    addDecl (.defnDecl { name := n, levelParams := ls, type := ty, value := val, hints := .abbrev, safety := .safe })
    setReducibleAttribute n
  (do modify fun s => { s with syntheticMVars := {}, pendingMVars := [], mvarErrorInfos := {} } : TermElabM Unit)
/-- The application of a bundled map takes the instance that fits the map's type. -/
partial def funLike (e : Expr) : MetaM Unit := do
  for m in ← close #[e] do
    let t ← instantiateMVars (← m.getType)
    unless (t.isAppOf ``DFunLike || t.isAppOf ``EquivLike) && t.getAppArgs[0]!.getAppFn.isConst && (← m.getDecl).userName.isAnonymous do continue
    let cs := (← SynthInstance.getInstances t).map (·.val)
    for c in cs.reverse.filter (!·.isConstOf ``EquivLike.toFunLike) ++ cs.filter (·.isConstOf ``EquivLike.toFunLike) do
      let (xs, _, r) ← forallMetaTelescopeReducing (← inferType c)
      if ← isDefEq r t then m.assign (mkAppN c xs); return ← funLike e
def term (t : Syntax) : TermElabM Expr := do
  let e ← withoutErrToSorry (elabTerm t none)
  synthesizeSyntheticMVars (postpone := .yes)
  funLike e
  return (← instantiateMVars e).headBeta.replace fun x => if x.isAppOfArity ``inferInstance 2 && !x.hasExprMVar then some x.appArg! else none
syntax "note " ident str (ppSpace ident)* " := " term : command
syntax "rule " ident str " := " term " ⇒ " term : command
elab_rules : command
| `(note $n $s:str $xs* := $t) => liftTermElabM do
  let e ← term t
  let ty ← Core.betaReduce (← instantiateMVars (← inferType e))
  let e := if e.isAppOfArity ``id 2 then e.appArg! else e
  finish (`TrNote ++ n.getId) (xs.map (·.getId)) ty e (← isProp ty) (s.getString.contains '@' || s.getString.endsWith "keep")
| `(rule $n $_:str := $a ⇒ $b) => liftTermElabM do
  let a ← term a
  let b ← term b
  unless ← isDefEq (← inferType a) (← inferType b) do throwError "other types"
  synthesizeSyntheticMVars (postpone := .yes)
  discard <| isDefEq a b
  finish (`TrRw ++ n.getId) #[] (← mkEq a b) (← mkEqRefl a) true
end TrMeta
open TrMeta
set_option autoImplicit false
set_option linter.unusedVariables false

/-! Logic -/
note imp "◌→ᵖ◌ - r25 @ml.Base.Logic" p q := ((?p : Prop) → (?q : Prop))
note all "∀ᵖ - - @ml.Base.Logic" p := (fun q : ?α → Prop => ∀ x, q x) ?p
note ex "∃ᵖ - - @ml.Base.Logic" p := @Exists ?α ?p
note ne "◌≢ᵖ◌ ◌≢◌ n50/n4 @ml.Base.Logic/std.Logic" a b := @Ne ?A ?a ?b
note ne' "◌≢ᵖ◌ - n50 @ml.Base.Logic also" a b := ¬ @Eq ?A ?a ?b
note eq "◌≡ᵖ◌ ◌≡◌ n50/n4 @ml.Base.Logic/std.Path" a b := @Eq ?A ?a ?b
note and "◌∧ᵖ◌ - r35 @ml.Base.Logic" p q := And ?p ?q
note or "◌∨ᵖ◌ - r30 @ml.Base.Logic" p q := Or ?p ?q
note iff "◌↔ᵖ◌ - n20 @ml.Base.Logic" p q := Iff ?p ?q
note nmem "◌∉ᵖ◌ ◌∉◌ n50 @ml.Base.Notation" a s := ¬ @Membership.mem ?α ?γ ?i ?s ?a
note not "¬ᵖ◌ - n40 @ml.Base.Logic" p := Not ?p
note tru "⊤ᵖ - - @ml.Base.Logic" := True
note fals "⊥ᵖ - - @ml.Base.Logic" := False
note mem "◌∈ᵖ◌ ◌∈◌ n50 @ml.Base.Notation" a s := @Membership.mem ?α ?γ ?i ?s ?a
note nonempty "Nonemptyᵖ Nonempty - @ml.Base.Logic el" α := Nonempty ?α
note acc "Accᵖ Acc - @ml.Base.Primitives el" r x := @Acc ?α ?r ?x
note heq' "◌≍ᵖ◌ ◌≍◌ n50/n4 el" a b := (fun (α β : Sort _) (a : α) (b : β) => HEq a b) ?α ?β ?a ?b
note cite "ifᶜ◌then◌else◌ - r0" c t e := @ite ?α ?c (Classical.propDecidable ?c) ?t ?e
note cdite "diteᶜ - -" c t e := @dite ?α ?c (Classical.propDecidable ?c) ?t ?e
rule cite "-" := @ite ?α ?c (Classical.dec ?c) ?t ?e ⇒ @TrNote.cite ?α ?c ?t ?e
rule cdite "-" := @dite ?α ?c (Classical.dec ?c) ?t ?e ⇒ @TrNote.cdite ?α ?c ?t ?e
rule citeE "soft" := @ite ?α (@Eq ?β ?a ?b) (Classical.decEq ?β ?a ?b) ?t ?e ⇒ @TrNote.cite ?α (@Eq ?β ?a ?b) ?t ?e
note ite "if◌then◌else◌ - r0" c t e := @ite ?α ?c ?h ?t ?e
note cdeq "classical_eq - -" := (fun (α : Sort _) => @id (DecidableEq α) fun a b => Classical.propDecidable (a = b)) ?α
note cdrel "classical_rel - -" := (fun (α : Sort _) (β : Sort _) (r : α → β → Prop) => @id (DecidableRel r) fun a b => Classical.propDecidable (r a b)) ?α ?β ?r
note cdpred "classical_pred - -" := (fun (α : Sort _) (p : α → Prop) => @id (DecidablePred p) fun a => Classical.propDecidable (p a)) ?α ?p
note cdec "classical - -" := Classical.propDecidable ?p
rule cdec "-" := Classical.dec ?p ⇒ @TrNote.cdec ?p
rule cdeq "-" := Classical.decEq ?α ⇒ @TrNote.cdeq ?α
rule cdpred "-" := Classical.decPred ?p ⇒ @TrNote.cdpred _ ?p
rule cdrel "-" := Classical.decRel ?p ⇒ @TrNote.cdrel _ _ ?p
note exu "∃!ᵖ ∃! -" p := @ExistsUnique ?α ?p
rule id "-" := @id ?α ?a ⇒ ?a
rule inf "-" := @inferInstance ?α ?i ⇒ ?i
rule infas "-" := @_root_.inferInstanceAs ?α ?i ⇒ ?i

/-! Arithmetic -/
note castZ "↑ℤ◌ - r1000" n := @Nat.cast Int instNatCastInt ?n
note cast "ℕ↑ - -" n := @Nat.cast ?R ?i ?n
note num "#◌ - n1000" n := @Nat.cast ?R ?i ?n
note zeroR "𝟘ℝ - -" := @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)
note oneR "𝟙ℝ - -" := @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)
note zeroC "𝟘ℂ - -" := @OfNat.ofNat Complex (nat_lit 0) (@Zero.toOfNat0 Complex Complex.instZero)
note oneC "𝟙ℂ - -" := @OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne)
note zobj "𝟘ᶜ - - wrap=𝒞" 𝒞 := @OfNat.ofNat ?C (nat_lit 0) (@Zero.toOfNat0 ?C (@CategoryTheory.Limits.HasZeroObject.zero' ?C ?𝒞 ?h))
note zero "𝟘 - - @ml.Base.Notation" := @OfNat.ofNat ?α (nat_lit 0) (@Zero.toOfNat0 ?α ?i)
note zero' "𝟘 - - @ml.Base.Notation also" := @Zero.zero ?α ?i
note one "𝟙 - - @ml.Base.Notation" := @OfNat.ofNat ?α (nat_lit 1) (@One.toOfNat1 ?α ?i)
note one' "𝟙 - - @ml.Base.Notation also" := @One.one ?α ?i
rule zeroR "checked" := @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero) ⇒ @TrNote.zero Real Real.instZero
rule oneR "checked" := @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne) ⇒ @TrNote.one Real Real.instOne
rule zeroC "checked" := @OfNat.ofNat Complex (nat_lit 0) (@Zero.toOfNat0 Complex Complex.instZero) ⇒ @TrNote.zero Complex Complex.instZero
rule oneC "checked" := @OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne) ⇒ @TrNote.one Complex Complex.instOne
rule nat "lit=n" := @OfNat.ofNat Nat ?n (instOfNatNat ?n) ⇒ ?n
note numR "ℝ# - -" n := @Nat.cast Real Real.instNatCast ?n
rule numR "-" := @OfNat.ofNat Real ?n (@instOfNatAtLeastTwo Real ?n Real.instNatCast ?h) ⇒ TrNote.numR ?n
rule numR' "checked" := @OfNat.ofNat Real ?n (@instOfNatAtLeastTwo Real ?n Real.instNatCast ?h) ⇒ @TrNote.num Real Real.instNatCast ?n
note numC "ℂ# - -" n := @Nat.cast Complex Complex.instNatCast ?n
rule numC "-" := @OfNat.ofNat Complex ?n (@instOfNatAtLeastTwo Complex ?n Complex.instNatCast ?h) ⇒ TrNote.numC ?n
rule numC' "checked" := @OfNat.ofNat Complex ?n (@instOfNatAtLeastTwo Complex ?n Complex.instNatCast ?h) ⇒ @TrNote.num Complex Complex.instNatCast ?n
note numN "ℝ≥0# - -" n := @Nat.cast NNReal (inferInstance : NatCast NNReal) ?n
rule numN "-" := @OfNat.ofNat NNReal ?n (@instOfNatAtLeastTwo NNReal ?n (inferInstance : NatCast NNReal) ?h) ⇒ TrNote.numN ?n
rule numN' "checked" := @OfNat.ofNat NNReal ?n (@instOfNatAtLeastTwo NNReal ?n (inferInstance : NatCast NNReal) ?h) ⇒ @TrNote.num NNReal (inferInstance : NatCast NNReal) ?n
note numE "ℝ≥0∞# - -" n := @Nat.cast ENNReal (inferInstance : NatCast ENNReal) ?n
rule numE "-" := @OfNat.ofNat ENNReal ?n (@instOfNatAtLeastTwo ENNReal ?n (inferInstance : NatCast ENNReal) ?h) ⇒ TrNote.numE ?n
rule numE' "checked" := @OfNat.ofNat ENNReal ?n (@instOfNatAtLeastTwo ENNReal ?n (inferInstance : NatCast ENNReal) ?h) ⇒ @TrNote.num ENNReal (inferInstance : NatCast ENNReal) ?n
note numT "#⟨◌⟩ - -" R n := @Nat.cast ?R ?i ?n
rule numT "-" := @OfNat.ofNat ?R ?n (@instOfNatAtLeastTwo ?R ?n ?i ?h) ⇒ @TrNote.numT ?R ?i ?n
rule numT' "checked" := @OfNat.ofNat ?R ?n (@instOfNatAtLeastTwo ?R ?n ?i ?h) ⇒ @TrNote.num ?R ?i ?n
rule num "-" := @OfNat.ofNat ?R ?n (@instOfNatAtLeastTwo ?R ?n ?i ?h) ⇒ @TrNote.num ?R ?i ?n
note numZ "ℤ# - -" n := @Nat.cast Int instNatCastInt ?n
rule numZ "-" := @OfNat.ofNat Int ?n (@instOfNat ?n) ⇒ TrNote.numZ ?n
rule numZ' "checked" := @OfNat.ofNat Int ?n (@instOfNat ?n) ⇒ @TrNote.num Int instNatCastInt ?n
note numQ "ℚ# - -" n := @Nat.cast Rat Rat.instNatCast ?n
rule numQ "-" := @OfNat.ofNat Rat ?n (@Rat.instOfNat ?n) ⇒ TrNote.numQ ?n
rule numQ' "checked" := @OfNat.ofNat Rat ?n (@Rat.instOfNat ?n) ⇒ @TrNote.num Rat Rat.instNatCast ?n
note negnum "-#◌ - n1000 lit=n" n := @Neg.neg ?R ?i (@Nat.cast ?R ?j ?n)
rule negnum "after" := @Neg.neg ?R ?i (@TrNote.num ?R ?j ?n) ⇒ @TrNote.negnum ?R ?i ?j ?n
note lit "#' - - @ml.Base.Notation" n := @OfNat.ofNat ?α ?n ?i
note pown "◌^ₙ◌ - r80 @ml.Base.Notation num=n" x n := @HPow.hPow ?α Nat ?α (@instHPow ?α Nat ?i) ?x ?n
note powz "◌^ℤ◌ - r80 num=n" x n := @HPow.hPow ?α Int ?α (@instHPow ?α Int ?i) ?x ?n
note powr "◌^ℝ◌ - r80 num=n" x n := @HPow.hPow ?α Real ?α (@instHPow ?α Real ?i) ?x ?n
note powc "◌^ℂ◌ - r80 num=n" x n := @HPow.hPow ?α Complex ?α (@instHPow ?α Complex ?i) ?x ?n
note pow "◌^◌ - r80 @ml.Base.Notation" x n := @HPow.hPow ?α ?β ?α (@instHPow ?α ?β ?i) ?x ?n
note pow' "◌^◌ - r80 @ml.Base.Notation also" x n := @Pow.pow ?α ?β ?i ?x ?n
note rsmul "◌<•◌ - l73" m r := HSMul.hSMul (self := instHSMul) (MulOpposite.op ?r) ?m
note smulz "◌•ℤ◌ - r73 num=n" n x := @HSMul.hSMul Int ?α ?α (@instHSMul Int ?α ?i) ?n ?x
note smulr "◌•ℝ◌ - r73 num=n" n x := @HSMul.hSMul Real ?α ?α (@instHSMul Real ?α ?i) ?n ?x
note smulc "◌•ℂ◌ - r73 num=n" n x := @HSMul.hSMul Complex ?α ?α (@instHSMul Complex ?α ?i) ?n ?x
note smul "◌•◌ - r73 @ml.Base.Notation" a b := @HSMul.hSMul ?M ?α ?α (@instHSMul ?M ?α ?i) ?a ?b
note smul' "◌•◌ - r73 @ml.Base.Notation also" a b := @SMul.smul ?M ?α ?i ?a ?b
note vadd "◌+ᵥ◌ - r65 @ml.Base.Notation" a b := @HVAdd.hVAdd ?G ?P ?P (@instHVAdd ?G ?P ?i) ?a ?b
note vadd' "◌+ᵥ◌ - r65 @ml.Base.Notation also" a b := @VAdd.vadd ?G ?P ?i ?a ?b
note add "◌+◌ - l65 @ml.Base.Notation" a b := @HAdd.hAdd ?α ?α ?α (@instHAdd ?α ?i) ?a ?b
note add' "◌+◌ - l65 @ml.Base.Notation also" a b := @Add.add ?α ?i ?a ?b
note mul "◌*◌ - l70 @ml.Base.Notation" a b := @HMul.hMul ?α ?α ?α (@instHMul ?α ?i) ?a ?b
note mul' "◌*◌ - l70 @ml.Base.Notation also" a b := @Mul.mul ?α ?i ?a ?b
note sub "◌-◌ - l65 @ml.Base.Notation" a b := @HSub.hSub ?α ?α ?α (@instHSub ?α ?i) ?a ?b
note sub' "◌-◌ - l65 @ml.Base.Notation also" a b := @Sub.sub ?α ?i ?a ?b
note div "◌/◌ - l70 @ml.Base.Notation" a b := @HDiv.hDiv ?α ?α ?α (@instHDiv ?α ?i) ?a ?b
note div' "◌/◌ - l70 @ml.Base.Notation also" a b := @Div.div ?α ?i ?a ?b
note mod "◌%◌ - l70 @ml.Base.Notation" a b := @HMod.hMod ?α ?α ?α (@instHMod ?α ?i) ?a ?b
note mod' "◌%◌ - l70 @ml.Base.Notation also" a b := @Mod.mod ?α ?i ?a ?b
note append "◌++◌ - l65 @ml.Base.Notation" a b := @HAppend.hAppend ?α ?α ?α (@instHAppendOfAppend ?α ?i) ?a ?b
note append' "◌++◌ - l65 @ml.Base.Notation also" a b := @Append.append ?α ?i ?a ?b
note neg "-◌ - n75 @ml.Base.Notation" a := @Neg.neg ?α ?i ?a
note inv "◌⁻¹ - n95 @ml.Base.Notation" a := @Inv.inv ?α ?i ?a
note union "◌∪◌ - l65 @ml.Base.Notation" a b := @Union.union ?α ?i ?a ?b
note inter "◌∩◌ - l70 @ml.Base.Notation" a b := @Inter.inter ?α ?i ?a ?b
note sdiff "◌∖◌ - n70 @ml.Base.Notation" a b := @SDiff.sdiff ?α ?i ?a ?b
note empty "∅ - - @ml.Base.Notation" := @EmptyCollection.emptyCollection ?α ?i
note maxN "max - - @ml.Base.Notation head=α,Nat,Int,Rat,Real,NNReal,Fin,Cardinal,Ordinal" a b := @Max.max ?α ?i ?a ?b
note minN "min - - @ml.Base.Notation head=α,Nat,Int,Rat,Real,NNReal,Fin,Cardinal,Ordinal" a b := @Min.min ?α ?i ?a ?b
rule maxL "-" := @Max.max ?α (@LinearOrder.toMax ?α ?i) ⇒ @TrNote.maxN ?α (@LinearOrder.toMax ?α ?i)
rule minL "-" := @Min.min ?α (@LinearOrder.toMin ?α ?i) ⇒ @TrNote.minN ?α (@LinearOrder.toMin ?α ?i)
note land "◌&&&◌ - l60" a b := @HAnd.hAnd ?α ?α ?α (@instHAndOfAndOp ?α ?i) ?a ?b
note lor "◌|||◌ - l55" a b := @HOr.hOr ?α ?α ?α (@instHOrOfOrOp ?α ?i) ?a ?b
note lxor "◌^^^◌ - l58" a b := @HXor.hXor ?α ?α ?α (@instHXorOfXorOp ?α ?i) ?a ?b
note shl "◌<<<◌ - l75" a b := @HShiftLeft.hShiftLeft ?α ?α ?α (@instHShiftLeftOfShiftLeft ?α ?i) ?a ?b
note shr "◌>>>◌ - l75" a b := @HShiftRight.hShiftRight ?α ?α ?α (@instHShiftRightOfShiftRight ?α ?i) ?a ?b
note nth "◌⟬◌⟭'◌ - l1024 soft" l i h := @GetElem.getElem (List ?α) Nat ?α _ List.instGetElemNatLtLength ?l ?i ?h
note nth? "◌⟬◌⟭? - l1024 soft" l i := @GetElem?.getElem? (List ?α) Nat ?α _ List.instGetElem?NatLtLength ?l ?i
note anth "◌⟬◌⟭ᵃ'◌ - l1024 soft" a i h := @GetElem.getElem (Array ?α) Nat ?α _ Array.instGetElemNatLtSize ?a ?i ?h
note anth? "◌⟬◌⟭ᵃ? - l1024 soft" a i := @GetElem?.getElem? (Array ?α) Nat ?α _ Array.instGetElem?NatLtSize ?a ?i
note beq "◌==◌ - n50" a b := @BEq.beq ?α ?i ?a ?b
note band "◌&&◌ - l35 alone=Bool.and" a b := Bool.and ?a ?b
note band' "◌&&◌ - l35 @std.Bool twin=Bool.and" a b := Bool.and ?a ?b
note bor "◌||◌ - l30 alone=Bool.or" a b := Bool.or ?a ?b
note bor' "◌||◌ - l30 @std.Bool twin=Bool.or" a b := Bool.or ?a ?b
note sup "◌⊔◌ - l68 @ml.Base.Notation" a b := @Max.max ?α ?i ?a ?b
note inf "◌⊓◌ - l69 @ml.Base.Notation" a b := @Min.min ?α ?i ?a ?b
note natCast "nat_cast - - @ml.Base.Notation" a := @NatCast.natCast ?α ?i ?a
note intCast "int_cast - - @ml.Base.Notation" a := @IntCast.intCast ?α ?i ?a
note setLit6 "｛◌，◌，◌，◌，◌，◌｝ˢ - - soft" a b c d e f := @Insert.insert ?α (Set ?α) Set.instInsert ?a (@Insert.insert ?α (Set ?α) Set.instInsert ?b (@Insert.insert ?α (Set ?α) Set.instInsert ?c (@Insert.insert ?α (Set ?α) Set.instInsert ?d (@Insert.insert ?α (Set ?α) Set.instInsert ?e (@Singleton.singleton ?α (Set ?α) Set.instSingletonSet ?f)))))
note setLit5 "｛◌，◌，◌，◌，◌｝ˢ - - soft" a b c d e := @Insert.insert ?α (Set ?α) Set.instInsert ?a (@Insert.insert ?α (Set ?α) Set.instInsert ?b (@Insert.insert ?α (Set ?α) Set.instInsert ?c (@Insert.insert ?α (Set ?α) Set.instInsert ?d (@Singleton.singleton ?α (Set ?α) Set.instSingletonSet ?e))))
note finLit6 "｛◌，◌，◌，◌，◌，◌｝ᶠ - - soft" a b c d e f := @Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?a (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?b (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?c (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?d (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?e (@Singleton.singleton ?α (Finset ?α) Finset.instSingleton ?f)))))
note finLit5 "｛◌，◌，◌，◌，◌｝ᶠ - - soft" a b c d e := @Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?a (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?b (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?c (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?d (@Singleton.singleton ?α (Finset ?α) Finset.instSingleton ?e))))
note setLit4 "｛◌，◌，◌，◌｝ˢ - - soft" a b c d := @Insert.insert ?α (Set ?α) Set.instInsert ?a (@Insert.insert ?α (Set ?α) Set.instInsert ?b (@Insert.insert ?α (Set ?α) Set.instInsert ?c (@Singleton.singleton ?α (Set ?α) Set.instSingletonSet ?d)))
note setLit3 "｛◌，◌，◌｝ˢ - - soft" a b c := @Insert.insert ?α (Set ?α) Set.instInsert ?a (@Insert.insert ?α (Set ?α) Set.instInsert ?b (@Singleton.singleton ?α (Set ?α) Set.instSingletonSet ?c))
note setLit2 "｛◌，◌｝ˢ - - soft" a b := @Insert.insert ?α (Set ?α) Set.instInsert ?a (@Singleton.singleton ?α (Set ?α) Set.instSingletonSet ?b)
note finLit4 "｛◌，◌，◌，◌｝ᶠ - - soft" a b c d := @Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?a (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?b (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?c (@Singleton.singleton ?α (Finset ?α) Finset.instSingleton ?d)))
note finLit3 "｛◌，◌，◌｝ᶠ - - soft" a b c := @Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?a (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?b (@Singleton.singleton ?α (Finset ?α) Finset.instSingleton ?c))
note finLit2 "｛◌，◌｝ᶠ - - soft" a b := @Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?a (@Singleton.singleton ?α (Finset ?α) Finset.instSingleton ?b)
note insert "insert - - @ml.Base.Notation" a s := @Insert.insert ?α ?γ ?i ?a ?s
note singleS "｛◌｝ˢ - - soft" a := @Singleton.singleton ?α (Set ?α) Set.instSingletonSet ?a
note singleF "｛◌｝ᶠ - - soft" a := @Singleton.singleton ?α (Finset ?α) Finset.instSingleton ?a
note single "｛◌｝ - - @ml.Base.Notation" a := @Singleton.singleton ?α ?β ?i ?a

/-! Types, constants and casts -/
note real "ℝ - -" := Real
note complex "ℂ - -" := Complex
note rat "ℚ - -" := Rat
note nnreal "ℝ≥0 - -" := NNReal
note ennreal "ℝ≥0∞ - -" := ENNReal
note enat "ℕ∞ - -" := ENat
note nnrat "ℚ≥0 - -" := NNRat
note pnat "ℕ+ - -" := PNat
note uhp "ℍ - -" := UpperHalfPlane
note pi "π - -" := Real.pi
note infty "∞ - -" := (⊤ : ENNReal)
note top "⊤ - -" := @Top.top ?α ?i
note bot "⊥ₒ - -" := @Bot.bot ?α ?i
note nil "[] - - pattern alone=List" := @List.nil ?α
note nil' "[] - - @std.List pattern twin=List" := @List.nil ?α
note vnil "[]ᵥ - -" := @Matrix.vecEmpty ?α
note castz "ℤ↑ - -" a := @Int.cast ?R ?i ?a
note castq "ℚ↑ - -" a := @Rat.cast ?R ?i ?a
note castnq "ℚ≥0↑ - -" a := @NNRat.cast ?R ?i ?a
note ofReal_p "↑ℂ◌ - r1000" x := Complex.ofReal ?x
note toReal_p "↑ℝ◌ - r1000" x := NNReal.toReal ?x
note ofNNReal_p "↑ℝ≥0∞◌ - r1000" x := ENNReal.ofNNReal ?x
note rclike "ℝ↑ - -" x := @RCLike.ofReal ?K ?i ?x
note units "◌ˣ - l1024" α := @Units ?α ?i
note opp "◌ᵒᵖ - l1024" α := Opposite ?α
note mop "◌ᵐᵒᵖ - l1024" α := MulOpposite ?α
note aop "◌ᵃᵒᵖ - l1024" α := AddOpposite ?α
note dual "◌ᵒᵈ - l1024" α := OrderDual ?α
note poly "◌[X] - l1024" R := @Polynomial ?R ?i
note pser "◌⟦X⟧ - l1024" R := PowerSeries ?R
note ratf "◌⟮X⟯ - l1024" K := @RatFunc ?K ?i
note nzd "◌⁰ - l1024" M := @nonZeroDivisors ?M ?i
note wzm "◌ᵐ⁰ - l1024" α := WithZero (Multiplicative ?α)
note compl "◌ᶜ - l1024" a := @Compl.compl ?α ?i ?a
note transp "◌ᵀ - l1024" M := Matrix.transpose ?M
note conjT "◌ᴴ - l1024" M := Matrix.conjTranspose ?M
note orth "◌ᗮ - l1024" K := Submodule.orthogonal ?K
note fact "◌! - l1024" n := Nat.factorial ?n
note norm "‖◌‖ - -" x := @Norm.norm ?E ?i ?x
note nnnorm "‖◌‖₊ - -" x := @NNNorm.nnnorm ?E ?i ?x
note enorm "‖◌‖ₑ - -" x := @ENorm.enorm ?E ?i ?x
note abs "∣◌∣ - -" a := abs ?a
note floor "⌊◌⌋ - -" a := Int.floor ?a
note ceil "⌈◌⌉ - -" a := Int.ceil ?a
note nfloor "⌊◌⌋₊ - -" a := Nat.floor ?a
note nceil "⌈◌⌉₊ - -" a := Nat.ceil ?a
note padic "ℚ_⟨◌⟩ - -" p := @Padic ?p ?i
note padicInt "ℤ_⟨◌⟩ - -" p := @PadicInt ?p ?i
note padicC "ℂ_⟨◌⟩ - -" p := @PadicComplex ?p ?i
note integers_p "𝓞◌ - r1000" K := @NumberField.RingOfIntegers ?K ?i
note sqrt_p "√◌ - r1000" x := Real.sqrt ?x
note invOf' "⅟◌ - r1000" a := @Invertible.invOf ?α ?i ?j ?a ?k
note conj "conj - -" R := @starRingEnd ?R ?i ?j
note setOf "set_of - -" p := @Set.ofPred ?α ?p
note sUnion_p "⋃₀◌ - r1000" S := Set.sUnion ?S
note sInter_p "⋂₀◌ - r1000" S := Set.sInter ?S
note nhdsNE_p "𝓝≠◌ - r1000" x := nhdsWithin ?x (Compl.compl (Singleton.singleton ?x : Set _))
note nhdsGT_p "𝓝>◌ - r1000" x := nhdsWithin ?x (Set.Ioi ?x)
note nhdsGE_p "𝓝≥◌ - r1000" x := nhdsWithin ?x (Set.Ici ?x)
note nhdsLT_p "𝓝<◌ - r1000" x := nhdsWithin ?x (Set.Iio ?x)
note nhdsLE_p "𝓝≤◌ - r1000" x := nhdsWithin ?x (Set.Iic ?x)
note nhds_p "𝓝◌ - r1000" x := nhds ?x
note nhdsSet_p "𝓝ˢ◌ - r1000" s := nhdsSet ?s
note principal_p "𝓟◌ - r1000" s := Filter.principal ?s
note uniformity_p "𝓤◌ - r1000" α := @uniformity ?α ?i
note nhdsW "𝓝⟨◌⟩ - -" s x := nhdsWithin ?x ?s
note iter "◌^⟨◌⟩ - l1024" f n := Nat.iterate ?f ?n
note gl "GL - -" n R := @Matrix.GeneralLinearGroup ?n ?R ?i ?j ?k
note sl' "SL - -" n R := @Matrix.SpecialLinearGroup ?n ?i ?j ?R ?k

/-! Maps -/
note pair "（◌，◌） - -" a b := @Prod.mk ?α ?β ?a ?b
note smk "⟮◌，◌⟯ - -" a h := @Subtype.mk ?α ?p ?a ?h
note bracket "⁅◌，◌⁆ - -" a b := @Bracket.bracket ?L ?M ?i ?a ?b
note affine "⟦◌⟧ᵃ - -" f := @DFunLike.coe (AffineMap ?k ?P ?Q) _ _ (AffineMap.instFunLike ?k ?P ?Q) ?f
note onb "⟦◌⟧ᵒ - -" b := @DFunLike.coe (OrthonormalBasis ?ι ?𝕜 ?E) _ _ OrthonormalBasis.instFunLike ?b
note aefun "⟦◌⟧ᵐ - -" f := MeasureTheory.AEEqFun.cast ?f
note ophfun "⟦◌⟧ʰ - -" e := OpenPartialHomeomorph.toFun' ?e
note wtop_p "↑⊤◌ - r1000" a := @WithTop.some ?α ?a
note wbot_p "↑⊥◌ - r1000" a := @WithBot.some ?α ?a
note basis "⟦◌⟧ᵇ - -" b := @DFunLike.coe (@Module.Basis ?ι ?R ?M ?i ?j ?k) _ _ Module.Basis.instFunLike ?b
note rep "⟦◌⟧ʳ - - soft" ρ g v := @DFunLike.coe (LinearMap (RingHom.id ?k) ?V ?V) _ _ LinearMap.instFunLike (@DFunLike.coe (MonoidHom ?G (LinearMap (RingHom.id ?k) ?V ?V)) _ _ (@MonoidHom.instFunLike ?G _ ?i ?j) ?ρ ?g) ?v
note bilin "⟦◌⟧₂ - - soft" B x y := @DFunLike.coe (LinearMap ?σ₂ ?N ?P) _ _ LinearMap.instFunLike (@DFunLike.coe (LinearMap ?σ₁ ?M (LinearMap ?σ₂ ?N ?P)) _ _ LinearMap.instFunLike ?B ?x) ?y
note polyC_p "𝐂◌ - r1000" a := @DFunLike.coe (RingHom ?R (Polynomial ?R)) _ _ RingHom.instFunLike (@Polynomial.C ?R ?i) ?a
note polyX "𝐗 - -" := @Polynomial.X ?R ?i
note app "⟦◌⟧⟨◌⟩ - - var=i" f i := @DFunLike.coe ?F ?α ?β ?i ?f
note appE "⟦◌⟧ᵉ⟨◌⟩ - - var=i" f i := (fun (F : Sort _) (α : Sort _) (β : Sort _) (i : EquivLike F α β) (f : F) => @DFunLike.coe F α (fun _ => β) (@EquivLike.toFunLike F α β i) f) ?F ?α ?β ?i ?f
note setc "⟦◌⟧ˢ⟨◌⟩ - - var=i" s i := @SetLike.coe ?A ?B ?i ?s
note comp "◌∘◌ - r90" f g := Function.comp ?f ?g
note sum "◌⊕◌ - r30 alone=Sum" α β := Sum ?α ?β
note sum' "◌⊎◌ - r1 @std.Logic twin=Sum" α β := Sum ?α ?β
note equiv "◌≃◌ - n25 alone=Equiv" α β := Equiv ?α ?β
note equiv' "◌≃◌ - n0 @std.Equiv twin=Equiv" α β := Equiv ?α ?β
note emb "◌↪◌ - n0" α β := Function.Embedding ?α ?β
note ringHom "◌→+*◌ - r0" α β := RingHom ?α ?β
note monoidHom "◌→*◌ - r0" M N := MonoidHom ?M ?N
note addMonoidHom "◌→+◌ - r0" M N := AddMonoidHom ?M ?N
note mwzHom "◌→*₀◌ - r0" α β := MonoidWithZeroHom ?α ?β
note mulHom "◌→ₙ*◌ - r0" M N := MulHom ?M ?N
note addHom "◌→ₙ+◌ - r0" M N := AddHom ?M ?N
note nuRingHom "◌→ₙ+*◌ - r0" α β := NonUnitalRingHom ?α ?β
note finsupp "◌→₀◌ - r0" α β := Finsupp ?α ?β
note mulEquiv "◌≃*◌ - n0" M N := MulEquiv ?M ?N
note addEquiv "◌≃+◌ - n0" M N := AddEquiv ?M ?N
note ringEquiv "◌≃+*◌ - n0" R S := RingEquiv ?R ?S
note orderHom "◌→o◌ - r0" α β := OrderHom ?α ?β
note orderEmb "◌↪o◌ - n0" α β := OrderEmbedding ?α ?β
note orderIso "◌≃o◌ - n0" α β := OrderIso ?α ?β
note relEmb "◌↪r◌ - n25" r s := RelEmbedding ?r ?s
note relHom "◌→r◌ - n25" r s := RelHom ?r ?s
note relIso "◌≃r◌ - n25" r s := RelIso ?r ?s
note homeo "◌≃ₜ◌ - n0" X Y := Homeomorph ?X ?Y
note mequiv "◌≃ᵐ◌ - n0" α β := MeasurableEquiv ?α ?β
note uequiv "◌≃ᵤ◌ - n0" α β := UniformEquiv ?α ?β
note isom "◌≃ᵢ◌ - n0" α β := IsometryEquiv ?α ?β
note cmh "◌→ₜ*◌ - r0" A B := ContinuousMonoidHom ?A ?B
note camh "◌→ₜ+◌ - r0" A B := ContinuousAddMonoidHom ?A ?B
note cme "◌≃ₜ*◌ - n0" M N := ContinuousMulEquiv ?M ?N
note cae "◌≃ₜ+◌ - n0" M N := ContinuousAddEquiv ?M ?N
note bcf "◌→ᵇ◌ - r0" α β := BoundedContinuousFunction ?α ?β
note cmap "◌→ᶜ◌ - r0" X Y := ContinuousMap ?X ?Y
note omh "◌→*o◌ - r0" α β := OrderMonoidHom ?α ?β
note omi "◌≃*o◌ - n0" α β := OrderMonoidIso ?α ?β
note oamh "◌→+o◌ - r0" α β := OrderAddMonoidHom ?α ?β
note oami "◌≃+o◌ - n0" α β := OrderAddMonoidIso ?α ?β
note omwz "◌→*₀o◌ - r0" α β := OrderMonoidWithZeroHom ?α ?β
note orh "◌→+*o◌ - n0" α β := OrderRingHom ?α ?β
note ori "◌≃+*o◌ - n0" α β := OrderRingIso ?α ?β
note quot "◌⧸◌ - n35" A s := @HasQuotient.Quotient ?A ?B ?i ?s
note image "◌''◌ - r80" f s := Set.image ?f ?s
note preimage "◌⁻¹'◌ - r80" f s := Set.preimage ?f ?s
note sprod "◌×ˢ◌ - r82 soft" s t := @SProd.sprod (Set ?α) (Set ?β) _ Set.instSProd ?s ?t
note fsprod "◌×ˢᶠ◌ - r82 soft" s t := @SProd.sprod (Finset ?α) (Finset ?β) _ Finset.instSProd ?s ?t
note fprod "◌×ᶠ◌ - r82 soft" f g := @SProd.sprod (Filter ?α) (Filter ?β) _ Filter.instSProd ?f ?g
note symmDiff "◌∆◌ - l100" a b := symmDiff ?a ?b
note himp "◌⇨◌ - r60" a b := @HImp.himp ?α ?i ?a ?b
note vsubV "◌-ᵥ⟨◌⟩◌ - l65" a G b := @VSub.vsub ?G ?P ?i ?a ?b
note vsub "◌-ᵥ◌ - l65" a b := @VSub.vsub ?G ?P ?i ?a ?b
rule vsub "checked" := @VSub.vsub ?G ?P ?i ?a ?b ⇒ @TrNote.vsub ?G ?P ?i ?a ?b
note cons "◌::◌ - r67 pattern alone=List" a l := List.cons ?a ?l
note cons' "◌∷◌ - r67 @std.List pattern twin=List" a l := List.cons ?a ?l
note mcons "◌::ₘ◌ - r67" a s := Multiset.cons ?a ?s
note vec6 "!⟨◌，◌，◌，◌，◌，◌⟩ - -" a b c d e f := @Matrix.vecCons ?α _ ?a (@Matrix.vecCons ?α _ ?b (@Matrix.vecCons ?α _ ?c (@Matrix.vecCons ?α _ ?d (@Matrix.vecCons ?α _ ?e (@Matrix.vecCons ?α _ ?f (@Matrix.vecEmpty ?α))))))
note vec5 "!⟨◌，◌，◌，◌，◌⟩ - -" a b c d e := @Matrix.vecCons ?α _ ?a (@Matrix.vecCons ?α _ ?b (@Matrix.vecCons ?α _ ?c (@Matrix.vecCons ?α _ ?d (@Matrix.vecCons ?α _ ?e (@Matrix.vecEmpty ?α)))))
note vec4 "!⟨◌，◌，◌，◌⟩ - -" a b c d := @Matrix.vecCons ?α _ ?a (@Matrix.vecCons ?α _ ?b (@Matrix.vecCons ?α _ ?c (@Matrix.vecCons ?α _ ?d (@Matrix.vecEmpty ?α))))
note vec3 "!⟨◌，◌，◌⟩ - -" a b c := @Matrix.vecCons ?α _ ?a (@Matrix.vecCons ?α _ ?b (@Matrix.vecCons ?α _ ?c (@Matrix.vecEmpty ?α)))
note vec2 "!⟨◌，◌⟩ - -" a b := @Matrix.vecCons ?α _ ?a (@Matrix.vecCons ?α _ ?b (@Matrix.vecEmpty ?α))
note vec1 "!⟨◌⟩ - -" a := @Matrix.vecCons ?α _ ?a (@Matrix.vecEmpty ?α)
note vcons "◌::ᵥ◌ - r67" a v := Matrix.vecCons ?a ?v
note mulVec "◌*ᵥ◌ - r73" M v := Matrix.mulVec ?M ?v
note vecMul "◌ᵥ*◌ - l73" v M := Matrix.vecMul ?v ?M
note dot "◌⬝ᵥ◌ - l72" v w := dotProduct ?v ?w
note mmul "◌*ₘ◌ - l70 soft" M N := @HMul.hMul (Matrix ?l ?m ?α) (Matrix ?m ?n ?α) (Matrix ?l ?n ?α) Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ?M ?N
note divM "◌/ₘ◌ - l70" p q := Polynomial.divByMonic ?p ?q
note modM "◌%ₘ◌ - l70" p q := Polynomial.modByMonic ?p ?q
note divp "◌/ₚ◌ - l70" a b := divp ?a ?b
note lcomp "◌∘ₗ◌ - r80" f g := @LinearMap.comp ?R ?R ?R _ _ _ _ _ _ _ _ _ _ _ _ (RingHom.id ?R) (RingHom.id ?R) (RingHom.id ?R) RingHomCompTriple.ids ?f ?g
note slcomp "◌∘ₛₗ◌ - r90" f g := LinearMap.comp ?f ?g
note clcomp "◌∘L◌ - r80" f g := @ContinuousLinearMap.comp ?R ?R ?R _ _ _ (RingHom.id ?R) (RingHom.id ?R) (RingHom.id ?R) _ _ _ _ _ _ _ _ _ _ _ _ RingHomCompTriple.ids ?f ?g
note lin "◌→ₗ⟨◌⟩◌ - r0" M R N := LinearMap (RingHom.id ?R) ?M ?N
note slin "◌→ₛₗ⟨◌⟩◌ - r0" M σ N := LinearMap ?σ ?M ?N
note lequiv "◌≃ₗ⟨◌⟩◌ - n0" M R N := LinearEquiv (RingHom.id ?R) ?M ?N
note clin "◌→L⟨◌⟩◌ - r0" M R N := ContinuousLinearMap (RingHom.id ?R) ?M ?N
note sclin "◌→SL⟨◌⟩◌ - r0" M σ N := ContinuousLinearMap ?σ ?M ?N
note clequiv "◌≃L⟨◌⟩◌ - n0" M R N := ContinuousLinearEquiv (RingHom.id ?R) ?M ?N
note lisom "◌→ₗᵢ⟨◌⟩◌ - r0" E R F := LinearIsometry (RingHom.id ?R) ?E ?F
note lisomE "◌≃ₗᵢ⟨◌⟩◌ - n0" E R F := LinearIsometryEquiv (RingHom.id ?R) ?E ?F
note alg "◌→ₐ⟨◌⟩◌ - r0" A R B := AlgHom ?R ?A ?B
note algE "◌≃ₐ⟨◌⟩◌ - n0" A R B := AlgEquiv ?R ?A ?B
note calg "◌→A⟨◌⟩◌ - r0" A R B := ContinuousAlgHom ?R ?A ?B
note salg "◌→⋆ₐ⟨◌⟩◌ - r0" A R B := StarAlgHom ?R ?A ?B
note salgE "◌≃⋆ₐ⟨◌⟩◌ - n0" A R B := StarAlgEquiv ?R ?A ?B
note nusalg "◌→⋆ₙₐ⟨◌⟩◌ - r0" A R B := NonUnitalStarAlgHom ?R ?A ?B
note nualg "◌→ₙₐ⟨◌⟩◌ - r0" A R B := NonUnitalAlgHom (MonoidHom.id ?R) ?A ?B
note aff' "◌→ᵃ⟨◌，◌，◌⟩◌ - r0" P k V W Q := @AffineMap ?k ?V ?P ?W ?Q _ _ _ _ _ _ _
note affE' "◌≃ᵃ⟨◌，◌，◌⟩◌ - n0" P k V W Q := AffineEquiv ?k ?P ?Q (V₁ := ?V) (V₂ := ?W)
note lie "◌→ₗ⁅⁆⟨◌⟩◌ - r0" L R L' := LieHom ?R ?L ?L'
note tensor "◌⊗⟨◌⟩◌ - l100" M R N := TensorProduct ?R ?M ?N
note tmul "◌⊗ₜ⟨◌⟩◌ - l100" x R y := TensorProduct.tmul ?R ?x ?y
note aeeq "◌→ₘ⟨◌⟩◌ - r0" α μ β := MeasureTheory.AEEqFun ?α ?β ?μ

/-! Relations -/
note subset "◌⊆ᵖ◌ ◌⊆◌ n50 head=α,Set,Finset" s t := @LE.le ?α ?i ?s ?t
note supset "◌⊇ᵖ◌ - n50 head=α,Set,Finset" s t := @GE.ge ?α ?i ?s ?t
note ssupset "◌⊃ᵖ◌ - n50 head=α,Set,Finset" s t := @GT.gt ?α ?i ?s ?t
note aeeqS "◌=ᵐˢᵖ⟨◌⟩◌ ◌=ᵐˢ⟨◌⟩◌ n50" s μ t := Filter.EventuallyEqSet (MeasureTheory.ae ?μ) ?s ?t
note aesub "◌⊆ᵐᵖ⟨◌⟩◌ ◌⊆ᵐ⟨◌⟩◌ n50" s μ t := Filter.EventuallySubset (MeasureTheory.ae ?μ) ?s ?t
note eveqS "◌=ᶠˢᵖ⟨◌⟩◌ ◌=ᶠˢ⟨◌⟩◌ n50" s l t := Filter.EventuallyEqSet ?l ?s ?t
note evsub "◌⊆ᶠᵖ⟨◌⟩◌ ◌⊆ᶠ⟨◌⟩◌ n50" s l t := Filter.EventuallySubset ?l ?s ?t
note ssubset "◌⊂ᵖ◌ ◌⊂◌ n50 head=α,Set,Finset" s t := @LT.lt ?α ?i ?s ?t
note perm "◌~ᵖ◌ ◌~◌ n50" l₁ l₂ := List.Perm ?l₁ ?l₂
note sublist "◌<+ᵖ◌ ◌<+◌ n50" l₁ l₂ := List.Sublist ?l₁ ?l₂
note covby "◌⋖ᵖ◌ ◌⋖◌ n50" a b := CovBy ?a ?b
note wcovby "◌⩿ᵖ◌ ◌⩿◌ n50" a b := WCovBy ?a ?b
note heq "◌≈ᵖ◌ ◌≈◌ n50" a b := (@HasEquiv.Equiv ?α (?i : HasEquiv.{_, 0} ?α) ?a ?b : Prop)
note spec "◌⤳ᵖ◌ ◌⤳◌ n50" x b := Specializes ?x ?b
note ac "◌≪ᵖ◌ ◌≪◌ n50" μ ν := MeasureTheory.Measure.AbsolutelyContinuous ?μ ?ν
note assoc "◌~ᵤᵖ◌ ◌~ᵤ◌ n50" a b := Associated ?a ?b
note aeeq' "◌=ᵐᵖ⟨◌⟩◌ ◌=ᵐ⟨◌⟩◌ n50" f μ g := Filter.EventuallyEq (MeasureTheory.ae ?μ) ?f ?g
note aele "◌≤ᵐᵖ⟨◌⟩◌ ◌≤ᵐ⟨◌⟩◌ n50" f μ g := Filter.EventuallyLE (MeasureTheory.ae ?μ) ?f ?g
note eveq "◌=ᶠᵖ⟨◌⟩◌ ◌=ᶠ⟨◌⟩◌ n50" f l g := Filter.EventuallyEq ?l ?f ?g
note evle "◌≤ᶠᵖ⟨◌⟩◌ ◌≤ᶠ⟨◌⟩◌ n50" f l g := Filter.EventuallyLE ?l ?f ?g
note bigO "◌=Oᵖ⟨◌⟩◌ ◌=O⟨◌⟩◌ n100" f l g := Asymptotics.IsBigO ?l ?f ?g
note littleO "◌=oᵖ⟨◌⟩◌ ◌=o⟨◌⟩◌ n100" f l g := Asymptotics.IsLittleO ?l ?f ?g
note theta "◌=Θᵖ⟨◌⟩◌ ◌=Θ⟨◌⟩◌ n100" f l g := Asymptotics.IsTheta ?l ?f ?g
note asym "◌~ᵖ⟨◌⟩◌ ◌~⟨◌⟩◌ n50" f l g := Asymptotics.IsEquivalent ?l ?f ?g
note modeq "◌≡modᵖ⟨◌⟩◌ ◌≡mod⟨◌⟩◌ n50" a n b := Nat.ModEq ?n ?a ?b
note zmodeq "◌≡zmodᵖ⟨◌⟩◌ ◌≡zmod⟨◌⟩◌ n50" a n b := Int.ModEq ?n ?a ?b
note smodeq "◌≡smodᵖ⟨◌⟩◌ ◌≡smod⟨◌⟩◌ n50" x U y := SModEq ?U ?x ?y

/-! Binders -/
note summable "Summableᵘᵖ Summableᵘ -" f := Summable ?f (SummationFilter.unconditional _)
note hassum "HasSumᵘᵖ HasSumᵘ -" f a := HasSum ?f ?a (SummationFilter.unconditional _)
note multipliable "Multipliableᵘᵖ Multipliableᵘ -" f := Multipliable ?f (SummationFilter.unconditional _)
note hasprod "HasProdᵘᵖ HasProdᵘ -" f a := HasProd ?f ?a (SummationFilter.unconditional _)
note sumU_p "∑◌ - r1000" f := Finset.sum (@Finset.univ ?ι ?i) ?f
note sumS "∑∈ - -" s f := Finset.sum ?s ?f
note prodU_p "∏◌ - r1000" f := Finset.prod (@Finset.univ ?ι ?i) ?f
note prodS "∏∈ - -" s f := Finset.prod ?s ?f
note tsum_p "∑'◌ - r1000" f := tsum ?f (SummationFilter.unconditional _)
note tprod_p "∏'◌ - r1000" f := tprod ?f (SummationFilter.unconditional _)
note finsumM "∑ᶠ∈ - -" s f := (fun (α : Type _) (β : Type _) (γ : Type _) (m : Membership α γ) (i : AddCommMonoid β) (s : γ) (f : α → β) => @finsum β α i fun x => @finsum β (@Membership.mem α γ m s x) i fun _ => f x) ?α ?β ?γ ?m ?i ?s ?f
note finprodM "∏ᶠ∈ - -" s f := (fun (α : Type _) (β : Type _) (γ : Type _) (m : Membership α γ) (i : CommMonoid β) (s : γ) (f : α → β) => @finprod β α i fun x => @finprod β (@Membership.mem α γ m s x) i fun _ => f x) ?α ?β ?γ ?m ?i ?s ?f
note finsum_p "∑ᶠ◌ - r1000" f := finsum ?f
note finprod_p "∏ᶠ◌ - r1000" f := finprod ?f
note biUnion "⋃∈ - -" s f := (fun (α : Type _) (β : Type _) (γ : Type _) (m : Membership α γ) (s : γ) (f : α → Set β) => @Set.iUnion β α fun x => @Set.iUnion β (@Membership.mem α γ m s x) fun _ => f x) ?α ?β ?γ ?m ?s ?f
note biUnion'_p "⋃◌ - r1000" f := Set.iUnion ?f
note biInter "⋂∈ - -" s f := (fun (α : Type _) (β : Type _) (γ : Type _) (m : Membership α γ) (s : γ) (f : α → Set β) => @Set.iInter β α fun x => @Set.iInter β (@Membership.mem α γ m s x) fun _ => f x) ?α ?β ?γ ?m ?s ?f
note biInter'_p "⋂◌ - r1000" f := Set.iInter ?f
note biSup "⨆∈ - -" s f := (fun (α : Type _) (β : Type _) (γ : Type _) (m : Membership α γ) (i : SupSet β) (s : γ) (f : α → β) => @iSup β α i fun x => @iSup β (@Membership.mem α γ m s x) i fun _ => f x) ?α ?β ?γ ?m ?i ?s ?f
note biSup'_p "⨆◌ - r1000" f := iSup ?f
note biInf "⨅∈ - -" s f := (fun (α : Type _) (β : Type _) (γ : Type _) (m : Membership α γ) (i : InfSet β) (s : γ) (f : α → β) => @iInf β α i fun x => @iInf β (@Membership.mem α γ m s x) i fun _ => f x) ?α ?β ?γ ?m ?i ?s ?f
note biInf'_p "⨅◌ - r1000" f := iInf ?f
note ae "∀ᵐᵖ ∀ᵐ -" μ p := Filter.Eventually ?p (MeasureTheory.ae ?μ)
note ev "∀ᶠᵖ ∀ᶠ -" l p := Filter.Eventually ?p ?l
note fr "∃ᶠᵖ ∃ᶠ -" l p := Filter.Frequently ?p ?l
note intSV "∫∈ - -" s f := MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume ?s) ?f
note intS "∫∈∂ - -" s μ f := MeasureTheory.integral (MeasureTheory.Measure.restrict ?μ ?s) ?f
note intV_p "∫◌ - r1000" f := MeasureTheory.integral MeasureTheory.MeasureSpace.volume ?f
note int "∫∂ - -" μ f := MeasureTheory.integral ?μ ?f
note lintSV "∫⁻∈ - -" s f := MeasureTheory.lintegral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume ?s) ?f
note lintS "∫⁻∈∂ - -" s μ f := MeasureTheory.lintegral (MeasureTheory.Measure.restrict ?μ ?s) ?f
note lintV_p "∫⁻◌ - r1000" f := MeasureTheory.lintegral MeasureTheory.MeasureSpace.volume ?f
note lint "∫⁻∂ - -" μ f := MeasureTheory.lintegral ?μ ?f
note ival "∫⟨◌⋯◌⟩ - -" a b f := intervalIntegral ?f ?a ?b MeasureTheory.MeasureSpace.volume
note ival' "∫⟨◌⋯◌⟩∂ - -" a b μ f := intervalIntegral ?f ?a ?b ?μ
note dfinsupp_p "Π₀◌ - r1000" β := @DFinsupp ?ι ?β ?i
note dsum_p "⨁◌ - r1000" β := @DirectSum ?ι ?β ?i

/-! Further notation of Mathlib -/
note pprod "◌×'◌ - r35 alone=PProd" α β := PProd ?α ?β
note lexp "◌×ₗ◌ - r2" α β := Lex (?α × ?β)
note lexs "◌⊕ₗ◌ - r1" α β := Lex (?α ⊕ ?β)
note onf "◌on◌ - l2" f g := Function.onFun ?f ?g
note ltrans' "◌≪≫ₗ◌ - l80" e₁ e₂ := @LinearEquiv.trans ?R ?R ?R _ _ _ _ _ _ _ _ _ _ _ _ (RingHom.id ?R) (RingHom.id ?R) (RingHom.id ?R) (RingHom.id ?R) (RingHom.id ?R) (RingHom.id ?R) RingHomCompTriple.ids RingHomCompTriple.ids RingHomInvPair.ids RingHomInvPair.ids RingHomInvPair.ids RingHomInvPair.ids RingHomInvPair.ids RingHomInvPair.ids ?e₁ ?e₂
note pfun "◌→∙◌ - r0" α β := PFun ?α ?β
note ccs "◌→C_c◌ - r0" α β := CompactlySupportedContinuousMap ?α ?β
note zai "◌→C₀◌ - r0" α β := ZeroAtInftyContinuousMap ?α ?β
note cmz "◌→ᶜ₀◌ - r0" X R := ContinuousMapZero ?X ?R
note ufun "◌→ᵤ◌ - r0" α β := UniformFun ?α ?β
note ghom "◌→g◌ - l50" G G' := SimpleGraph.Hom ?G ?G'
note giso "◌≃g◌ - l50" G G' := SimpleGraph.Iso ?G ?G'
note gemb "◌↪g◌ - l50" G G' := SimpleGraph.Embedding ?G ?G'
note iseg "◌≼i◌ - n25" r s := InitialSeg ?r ?s
note pseg "◌≺i◌ - n25" r s := PrincipalSeg ?r ?s
note sdivV "◌/ₛ⟨◌⟩◌ - l65" a G b := @SDiv.sdiv ?G ?P ?i ?a ?b
note sdiv "◌/ₛ◌ - l65" a b := @SDiv.sdiv ?G ?P ?i ?a ?b
rule sdiv "checked" := @SDiv.sdiv ?G ?P ?i ?a ?b ⇒ @TrNote.sdiv ?G ?P ?i ?a ?b
note bindI "◌>>=⟨◌⟩◌ - l55" x i f := @Bind.bind ?m ?i ?α ?β ?x ?f
note fmapI "◌<$>⟨◌⟩◌ - r100 late=i keep" f x := @Functor.map ?m ?i ?α ?β ?f ?x
note pureI "pure⟨◌⟩ - -" i a := @Pure.pure ?m ?i ?α ?a
note bind "◌>>=◌ - l55" x f := @Bind.bind ?m ?i ?α ?β ?x ?f
note fmapL "◌<$>◌ - r100" f x := @Functor.map ?m ?i ?α ?β ?f ?x
note kcomp "◌∘ₖ◌ - l100" η κ := ProbabilityTheory.Kernel.comp ?η ?κ
note kcprod "◌⊗ₖ◌ - l100" κ η := ProbabilityTheory.Kernel.compProd ?κ ?η
note kprod "◌×ₖ◌ - l100" κ η := ProbabilityTheory.Kernel.prod ?κ ?η
note mbind "◌∘ₘ◌ - r100" κ μ := MeasureTheory.Measure.bind ?μ ?κ
note mcprod "◌⊗ᵐ◌ - l100" μ κ := MeasureTheory.Measure.compProd ?μ ?κ
note bihimp "◌⇔◌ - l100" a b := bihimp ?a ?b
note hada "◌⊙◌ - l100" A B := Matrix.hadamard ?A ?B
note sups "◌⊻◌ - l74" s t := @HasSups.sups ?α ?i ?s ?t
note infs "◌⊼◌ - l75" s t := @HasInfs.infs ?α ?i ?s ?t
note mrestr "◌↾ₘ◌ - l65" M R := Matroid.restrict ?M ?R
note mcontr "◌／◌ - l75" M C := Matroid.contract ?M ?C
note mdel "◌＼◌ - l75" M D := Matroid.delete ?M ?D
note oreDiv "◌/ₒ◌ - l70" r s := OreLocalization.oreDiv ?r ?s
note nurh "◌→⋆ₙ+*◌ - r0" A B := NonUnitalStarRingHom ?A ?B
note sreq "◌≃⋆+*◌ - n0" A B := StarRingEquiv ?A ?B
note dil "◌→ᵈ◌ - n0" α β := Dilation ?α ?β
note pequiv "◌≃∙◌ - n0" α β := PEquiv ?α ?β
note spanS "◌∙ₛ◌ - n70" R x := Submodule.span ?R (Singleton.singleton ?x : Set _)
note simage "◌''ᵁ◌ - r90" f U := (AlgebraicGeometry.Scheme.Hom.opensFunctor ?f).obj ?U
note mrest "◌∣_◌ - l85" f U := AlgebraicGeometry.morphismRestrict ?f ?U
note caff' "◌→ᴬ⟨◌，◌，◌⟩◌ - r0" P k V W Q := ContinuousAffineMap ?k ?P ?Q (V := ?V) (W := ?W)
note bialg "◌→ₐc⟨◌⟩◌ - r0" A R B := BialgHom ?R ?A ?B
note bialgE "◌≃ₐc⟨◌⟩◌ - n0" A R B := BialgEquiv ?R ?A ?B
note coalg "◌→ₗc⟨◌⟩◌ - r0" A R B := CoalgHom ?R ?A ?B
note coalgE "◌≃ₗc⟨◌⟩◌ - n0" A R B := CoalgEquiv ?R ?A ?B
note pmap "◌→ₗ∙⟨◌⟩◌ - r0" E R F := LinearPMap (RingHom.id ?R) ?E ?F
note mact "◌→⟨◌⟩◌ - r0" X M Y := MulActionHom (@id ?M) ?X ?Y
note macte "◌→ₑ⟨◌⟩◌ - r0" X φ Y := MulActionHom ?φ ?X ?Y
note dact "◌→+⟨◌⟩◌ - r0" A M B := DistribMulActionHom (MonoidHom.id ?M) ?A ?B
note uofun "◌→ᵤ⟨◌⟩◌ - r0" α 𝔖 β := UniformOnFun ?α ?β ?𝔖
note plin "◌→ₚ⟨◌⟩◌ - r0" E R F := PositiveLinearMap ?R ?E ?F
note aisoE' "◌≃ᵃⁱ⟨◌，◌，◌⟩◌ - n0" P k V W Q := AffineIsometryEquiv ?k ?P ?Q (V := ?V) (V₂ := ?W)
note aiso' "◌→ᵃⁱ⟨◌，◌，◌⟩◌ - r0" P k V W Q := AffineIsometry ?k ?P ?Q (V := ?V) (V₂ := ?W)
note lieE "◌≃ₗ⁅⁆⟨◌⟩◌ - n0" L R L' := LieEquiv ?R ?L ?L'
note calgE "◌≃A⟨◌⟩◌ - n0" A R B := ContinuousAlgEquiv ?R ?A ?B
note caffE' "◌≃ᴬ⟨◌，◌，◌⟩◌ - n0" P k V W Q := ContinuousAffineEquiv ?k ?P ?Q (V₁ := ?V) (V₂ := ?W)
note slinE' "◌≃ₛₗ⟨◌，◌⟩◌ - n0" M σ τ N := LinearEquiv ?σ (σ' := ?τ) ?M ?N
note sclinE' "◌≃SL⟨◌，◌⟩◌ - n0" M σ τ N := ContinuousLinearEquiv ?σ (σ' := ?τ) ?M ?N
note slisom "◌→ₛₗᵢ⟨◌⟩◌ - r0" E σ F := LinearIsometry ?σ ?E ?F
note slisomE' "◌≃ₛₗᵢ⟨◌，◌⟩◌ - n0" E σ τ F := LinearIsometryEquiv ?σ (σ₂₁ := ?τ) ?E ?F
note foemb "◌↪ᴸ⟨◌⟩◌ - n0" A L B := FirstOrder.Language.Embedding ?L ?A ?B
note fohom "◌→ᴸ⟨◌⟩◌ - r0" A L B := FirstOrder.Language.Hom ?L ?A ?B
note foeq "◌≃ᴸ⟨◌⟩◌ - n0" A L B := FirstOrder.Language.Equiv ?L ?A ?B
note slash "◌∣ₛ⟨◌⟩◌ - l100" f k a := SlashAction.map ?k ?a ?f
note mwcs "𝓘 - -" 𝕜 E := modelWithCornersSelf ?𝕜 ?E
note innr "⟪◌，◌⟫_⟨◌⟩ - -" x y 𝕜 := @Inner.inner ?𝕜 ?E ?i ?x ?y
note fcard_p "♯◌ - r1000" s := Finset.card ?s
note cmk_p "♯ᶜ◌ - r1000" α := Cardinal.mk ?α
note aleph0 "ℵ₀ - -" := Cardinal.aleph0
note cont "𝔠 - -" := Cardinal.continuum
note omega0 "ω₀ - -" := Ordinal.omega0
note schw "𝓢 - -" E F := SchwartzMap ?E ?F
note kaeh "Ω⟨◌⁄◌⟩ - -" S R := KaehlerDifferential ?R ?S
note sym2 "s⟨◌，◌⟩ - -" x y := Sym2.mk ?x ?y
note uicc "⟦⟦◌，◌⟧⟧ - -" a b := Set.uIcc ?a ?b
note uioc "Ι - -" a b := Set.uIoc ?a ?b
note zsq_p "ℤ√◌ - r1000" d := Zsqrtd ?d
note quat "ℍ⟨◌⟩ - -" R := Quaternion ?R
note dma "◌ᵈᵐᵃ - l1024" M := DomMulAct ?M
note daa "◌ᵈᵃᵃ - l1024" M := DomAddAct ?M
note proj "ℙ - -" K V := Projectivization ?K ?V
note hyp "ℝ* - -" := Hyperreal
note ang' "∠⟨◌⟩ - -" V p₁ p₂ p₃ := EuclideanGeometry.angle (V := ?V) ?p₁ ?p₂ ?p₃
note oang' "∡⟨◌⟩ - -" V p₁ p₂ p₃ := @EuclideanGeometry.oangle ?V ?P ?a ?b ?c ?d ?h ?o ?p₁ ?p₂ ?p₃
note hnot "￢◌ - r72" a := @HNot.hnot ?α ?i ?a
note dfact "◌‼ - l1024" n := Nat.doubleFactorial ?n
note lser "◌⸨X⸩ - l1024" R := LaurentSeries ?R
note lpoly "◌[T⁻¹] - l1024" R := LaurentPolynomial ?R
note pospart "◌⁺ - l1024" a := @PosPart.posPart ?α ?i ?a
note negpart "◌⁻ - l1024" a := @NegPart.negPart ?α ?i ?a
note jac "J⟨◌∣◌⟩ - -" a b := jacobiSym ?a ?b
note circ "∮ - -" c R f := circleIntegral ?f ?c ?R
note avg "⨍∂ - -" μ f := MeasureTheory.average ?μ ?f
note ptens "⨂ - -" R s := PiTensorProduct ?R ?s
note extp "⋀ - -" R n M := ExteriorAlgebra.exteriorPower ?R ?n ?M
note negS "-⟨◌+1⟩ - -" n := Int.negSucc ?n
note isOrtho "◌⟂ᵖ◌ ◌⟂◌ n50" U V := Submodule.IsOrtho ?U ?V
note msing "◌⟂ₘᵖ◌ ◌⟂ₘ◌ n50" μ ν := MeasureTheory.Measure.MutuallySingular ?μ ?ν
note par "◌∥ₐᵖ◌ ◌∥ₐ◌ n50" s₁ s₂ := AffineSubspace.Parallel ?s₁ ?s₂
note rot "◌~rᵖ◌ ◌~r◌ n50" l l' := List.IsRotated ?l ?l'
note pre "◌<+:ᵖ◌ ◌<+:◌ n50" l₁ l₂ := List.IsPrefix ?l₁ ?l₂
note suf "◌<:+ᵖ◌ ◌<:+◌ n50" l₁ l₂ := List.IsSuffix ?l₁ ?l₂
note inf' "◌<:+:ᵖ◌ ◌<:+:◌ n50" l₁ l₂ := List.IsInfix ?l₁ ?l₂
note subp "◌<+~ᵖ◌ ◌<+~◌ n50" l₁ l₂ := List.Subperm ?l₁ ?l₂
note insep "◌~ᵢᵖ◌ ◌~ᵢ◌ n50" x y := Inseparable ?x ?y
note vle "◌≤ᵥᵖ◌ ◌≤ᵥ◌ n50" x y := ValuativeRel.vle ?x ?y
note minor "◌≤mᵖ◌ ◌≤m◌ n50" N M := Matroid.IsMinor ?N ?M
note ophT "◌≫ₕ◌ - r100" e e' := OpenPartialHomeomorph.trans ?e ?e'
note peT "◌≫ₚ◌ - r100" e e' := PartialEquiv.trans ?e ?e'
note omc "◌→𝒄◌ - r0" α β := OmegaCompletePartialOrder.ContinuousHom ?α ?β
note gsum "◌⊕g◌ - l60" G H := SimpleGraph.sum ?G ?H
note dilE "◌≃ᵈ◌ - n0" α β := DilationEquiv ?α ?β
note shelf "◌◃◌ - r65" x y := @Shelf.act ?α ?i ?x ?y
note tiso "◌⊗ᵢ◌ - r70" f g := CategoryTheory.MonoidalCategory.tensorIso ?f ?g
note smh "◌→⋆*◌ - r0" A B := StarMonoidHom ?A ?B
note psum "◌⊕'◌ - r30 alone=PSum" α β := PSum ?α ?β
note psum' "◌⊎◌ - r1 @std.Logic twin=PSum" α β := PSum ?α ?β
note divInt "◌/∙◌ - l70" a b := Rat.divInt ?a ?b
note ratmap "◌⤏◌ - n10" X Y := AlgebraicGeometry.Scheme.RationalMap ?X ?Y
note sme "◌≃⋆*◌ - n0" A B := StarMulEquiv ?A ?B
note box "◌□◌ - l70" G H := SimpleGraph.boxProd ?G ?H
note bne "◌!=◌ - n50" a b := @bne ?α ?i ?a ?b
note coh "◌→Co◌ - r0" α β := ContinuousOrderHom ?α ?β
note hte "◌≃ₕ◌ - n0" X Y := ContinuousMap.HomotopyEquiv ?X ?Y
note kpar "◌∥ₖ◌ - l100" κ η := ProbabilityTheory.Kernel.parallelComp ?κ ?η
note pfc "◌⋙q◌ - l60" F G := Prefunctor.comp ?F ?G
note reim "◌×ℂ◌ - l72" s t := Complex.reProdIm ?s ?t
note mconv "◌∗◌ - r80" μ ν := MeasureTheory.Measure.conv ?μ ?ν
note mmconv "◌∗ₘ◌ - r80" μ ν := MeasureTheory.Measure.mconv ?μ ?ν
note hcomp "◌◫◌ - l80" α β := CategoryTheory.NatTrans.hcomp ?α ?β
note fdiv "◌⌊/⌋◌ - l70" b a := @FloorDiv.floorDiv ?α ?β _ _ _ _ _ ?i ?b ?a
note cdiv "◌⌈/⌉◌ - l70" b a := @CeilDiv.ceilDiv ?α ?β _ _ _ _ _ ?i ?b ?a
note xor "◌^^◌ - l33" a b := Bool.xor ?a ?b
note com "◌→CO◌ - r0" α β := ContinuousOpenMap ?α ?β
note shh "◌→◃◌ - r0" S₁ S₂ := ShelfHom ?S₁ ?S₂
note kron "◌⊗ᴷ◌ - l100" A B := Matrix.kroneckerMap (fun a b => HMul.hMul (self := instHMul) a b) ?A ?B
note wli "◌◁ᵢ◌ - r81" X f := CategoryTheory.MonoidalCategory.whiskerLeftIso ?X ?f
note wri "◌▷ᵢ◌ - l81" f Y := CategoryTheory.MonoidalCategory.whiskerRightIso ?f ?Y
note seg "◌─⟨◌⟩◌ - n64" x 𝕜 y := segment ?𝕜 ?x ?y
note plaw "◌→ₚₗ⟨◌⟩◌ - r0" M R N := PolynomialLaw ?R ?M ?N
note pclm "◌→P⟨◌⟩◌ - r0" E R F := PositiveContinuousLinearMap ?R ?E ?F
note msra "◌→+*⟨◌⟩◌ - r0" R M S := MulSemiringActionHom (MonoidHom.id ?M) ?R ?S
note msrae "◌→ₑ+*⟨◌⟩◌ - r0" R φ S := MulSemiringActionHom ?φ ?R ?S
note mdma "◌→*⟨◌⟩◌ - r0" A M B := MulDistribMulActionHom (MonoidHom.id ?M) ?A ?B
note mdmae "◌→ₑ*⟨◌⟩◌ - r0" A φ B := MulDistribMulActionHom ?φ ?A ?B
note dacte "◌→ₑ+⟨◌⟩◌ - r0" A φ B := DistribMulActionHom ?φ ?A ?B
note foel "◌↪ₑ⟨◌⟩◌ - n0" A L B := FirstOrder.Language.ElementaryEmbedding ?L ?A ?B
note fope "◌≃ₚ⟨◌⟩◌ - n0" M L N := FirstOrder.Language.PartialEquiv ?L ?M ?N
note udisc "𝔻 - -" := Complex.UnitDisc
note cdisc "𝕔𝔻 - -" := Complex.UnitClosedDisc
note symalg "◌ˢʸᵐ - l1024" α := SymAlg ?α
note fadele "𝔸ᶠ⟨◌，◌⟩ - -" R K := IsDedekindDomain.FiniteAdeleRing ?R ?K
note adele "𝔸⟨◌，◌⟩ - -" R K := NumberField.AdeleRing ?R ?K
note powP_p "𝒫◌ - r1000" s := Set.powerset ?s
note kstar "◌⋆ - l1024" a := @KStar.kstar ?α ?i ?a
note mdual "◌✶ - l1024" M := Matroid.dual ?M
note dnum "◌[ε] - l1024" R := DualNumber ?R
note haus "μH - -" d := MeasureTheory.Measure.hausdorffMeasure ?d
note plog "log⁺ - -" x := Real.posLog ?x
note uncur_p "↿◌ - r1000" f := @Function.HasUncurry.uncurry ?α ?β ?γ ?i ?f
note fchar "𝐞 - -" := Real.fourierChar
note lop "◌⁻ᵐ - l1024" a := @LeOnePart.leOnePart ?α ?i ?a
note olp "◌⁺ᵐ - l1024" a := @OneLePart.oneLePart ?α ?i ?a
note beth_p "ℶ◌ - r1000" o := Cardinal.beth ?o
note aleph "ℵ - -" := Cardinal.aleph
note eceil "⌈◌⌉ₑ - -" r := ENat.ceil ?r
note efloor "⌊◌⌋ₑ - -" r := ENat.floor ?r
note compls "◌ᶜˢ - l1024" s := Finset.compls ?s
note dprime "◌′ - l1024" a := @Differential.deriv ?R ?i ?j ?a
note fuicc "⟦⟦◌，◌⟧⟧ᶠ - -" a b := Finset.uIcc ?a ?b
note lavg "⨍⁻∂ - -" μ f := MeasureTheory.laverage ?μ ?f
note wp "℘ - -" L := PeriodPair.weierstrassP ?L
note wp' "℘' - -" L := PeriodPair.derivWeierstrassP ?L
note gcont "◌⊑ᵖ◌ ◌⊑◌ n50" G H := SimpleGraph.IsContained ?G ?H
note vlt "◌<ᵥᵖ◌ ◌<ᵥ◌ n50" x y := ValuativeRel.vlt ?x ?y
note veq "◌=ᵥᵖ◌ ◌=ᵥ◌ n50" x y := ValuativeRel.veq ?x ?y
note mres "◌≤rᵖ◌ ◌≤r◌ n50" N M := Matroid.IsRestriction ?N ?M
note rdvd "◌∣ᵣᵖ◌ ◌∣ᵣ◌ n50" a b := RightDvd ?a ?b

/-! Chains of ≤ and < -/
note le_le "◌≤⟨◌⟩◌ - r2 never" a p q := @le_trans ?α ?i ?a ?b ?c ?p ?q
note lt_le "◌<⟨◌⟩◌ - r2 never" a p q := @lt_of_lt_of_le ?α ?i ?a ?b ?c ?p ?q
note le_lt "◌≤<⟨◌⟩◌ - r2 never" a p q := @lt_of_le_of_lt ?α ?i ?a ?b ?c ?p ?q
note lt_lt "◌<<⟨◌⟩◌ - r2 never" a p q := @lt_trans ?α ?i ?a ?b ?c ?p ?q

/-! Bundled maps at an argument that tells their type -/
note imap "Ideal-map· - - soft" f I := @Ideal.map ?R ?S (RingHom ?R ?S) ?i ?j RingHom.instFunLike ?f ?I
note icomap "Ideal-comap· - - soft" f I := @Ideal.comap ?R ?S (RingHom ?R ?S) ?i ?j RingHom.instFunLike ?f RingHom.instRingHomClass ?I
note rker "RingHom-ker· - - soft" f := @RingHom.ker ?R ?S (RingHom ?R ?S) ?i ?j RingHom.instFunLike RingHom.instRingHomClass ?f
note indep "◌⟂ᵢᵖ⟨◌⟩◌ ◌⟂ᵢ⟨◌⟩◌ n50" f μ g := ProbabilityTheory.IndepFun ?f ?g ?μ
note kapp "⟦◌⟧ᵏ - - soft first" κ a s := DFunLike.coe (DFunLike.coe (F := @ProbabilityTheory.Kernel ?α ?β ?i ?j) ?κ ?a) ?s
note ap1 "Polynomial-aeval· - -" x p := DFunLike.coe (@Polynomial.aeval ?R ?A _ _ _ ?x) ?p
note ap2 "Additive-of_mul· - -" a := DFunLike.coe (@Additive.ofMul ?α) ?a
note ap3 "Additive-to_mul· - -" a := DFunLike.coe (@Additive.toMul ?α) ?a
note ap4 "Multiplicative-of_add· - -" a := DFunLike.coe (@Multiplicative.ofAdd ?α) ?a
note ap5 "Multiplicative-to_add· - -" a := DFunLike.coe (@Multiplicative.toAdd ?α) ?a
note ap6 "to_lex· - -" a := DFunLike.coe (@toLex ?α) ?a
note ap7 "of_lex· - -" a := DFunLike.coe (@ofLex ?α) ?a
note ap8 "OrderDual-to_dual· - -" a := DFunLike.coe (@OrderDual.toDual ?α) ?a
note ap9 "OrderDual-of_dual· - -" a := DFunLike.coe (@OrderDual.ofDual ?α) ?a
note ap10 "RcLike-re· - -" z := DFunLike.coe (@RCLike.re ?K _) ?z
note ap11 "RcLike-im· - -" z := DFunLike.coe (@RCLike.im ?K _) ?z
note ap12 "MvPowerSeries-coeff· - -" n φ := DFunLike.coe (MvPowerSeries.coeff (R := ?R) ?n) ?φ
note ap13 "PowerSeries-coeff· - -" n φ := DFunLike.coe (PowerSeries.coeff (R := ?R) ?n) ?φ
note ap14 "MvPolynomial-aeval· - -" f p := DFunLike.coe (MvPolynomial.aeval (R := ?R) ?f) ?p
note ap15 "Matrix-of· - -" f := DFunLike.coe (@Matrix.of ?m ?n ?α) ?f
note ap16 "MvPolynomial-C· - -" a := DFunLike.coe (MvPolynomial.C (R := ?R) (σ := ?σ)) ?a
note ap17 "Polynomial-derivative· - -" p := DFunLike.coe (@Polynomial.derivative ?R _) ?p
note ap18 "MvPolynomial-monomial· - -" s a := DFunLike.coe (MvPolynomial.monomial (R := ?R) ?s) ?a
note ap19 "Polynomial-monomial· - -" n a := DFunLike.coe (Polynomial.monomial (R := ?R) ?n) ?a
note ap20 "Finsupp-degree· - -" d := DFunLike.coe (Finsupp.degree (σ := ?σ) (R := ?R)) ?d
note ap21 "Equiv-Perm-sign· - -" f := DFunLike.coe (@Equiv.Perm.sign ?α _ _) ?f
note ap22 "MvPolynomial-rename· - -" f p := DFunLike.coe (MvPolynomial.rename (R := ?R) ?f) ?p
note ap23 "MvPolynomial-map· - -" f p := DFunLike.coe (MvPolynomial.map (σ := ?σ) ?f) ?p
note ap24 "Ideal-abs_norm· - -" I := DFunLike.coe (Ideal.absNorm (S := ?S)) ?I
note ap25 "Matrix-to_lin'· - -" M := DFunLike.coe (Matrix.toLin' (R := ?R) (m := ?m) (n := ?n)) ?M
note ap26 "MvPowerSeries-constant_coeff· - -" φ := DFunLike.coe (MvPowerSeries.constantCoeff (σ := ?σ) (R := ?R)) ?φ
note ap27 "PowerSeries-constant_coeff· - -" φ := DFunLike.coe (PowerSeries.constantCoeff (R := ?R)) ?φ
note ap28 "MvPowerSeries-monomial· - -" n a := DFunLike.coe (MvPowerSeries.monomial (R := ?R) ?n) ?a
note ap29 "MvPolynomial-pderiv· - -" i p := DFunLike.coe (MvPolynomial.pderiv (R := ?R) ?i) ?p
note ap30 "LinearMap-det· - -" f := DFunLike.coe (LinearMap.det (M := ?M) (A := ?A)) ?f
note ap31 "PowerSeries-C· - -" a := DFunLike.coe (PowerSeries.C (R := ?R)) ?a
note ap32 "MvPowerSeries-C· - -" a := DFunLike.coe (MvPowerSeries.C (σ := ?σ) (R := ?R)) ?a
note ap33 "SignType-sign· - -" a := DFunLike.coe (@SignType.sign ?α _ _ _) ?a
note ap34 "Box-Icc· - -" I := DFunLike.coe (@BoxIntegral.Box.Icc ?ι) ?I
note ap35 "GL-det· - -" g := DFunLike.coe (Matrix.GeneralLinearGroup.det (n := ?n) (R := ?R)) ?g
note ap36 "FreeMonoid-to_list· - -" a := DFunLike.coe (@FreeMonoid.toList ?α) ?a
note ap37 "FreeAddMonoid-to_list· - -" a := DFunLike.coe (@FreeAddMonoid.toList ?α) ?a
note ap38 "Finsupp-to_multiset· - -" f := DFunLike.coe (@Finsupp.toMultiset ?α) ?f
note ap39 "ContinuousLinearMap-adjoint· - -" A := DFunLike.coe (ContinuousLinearMap.adjoint (𝕜 := ?𝕜) (E := ?E) (F := ?F)) ?A
note ap40 "of_deg_lex· - -" a := DFunLike.coe (@ofDegLex ?α) ?a
note ap41 "to_deg_lex· - -" a := DFunLike.coe (@toDegLex ?α) ?a
note ap42 "Finsupp-weight· - -" w d := DFunLike.coe (Finsupp.weight (R := ?R) ?w) ?d
note single₁ "Pi-single₁ - -" i x := (fun (ι : Type _) (α : Type _) (z : Zero α) (d : DecidableEq ι) (i : ι) (x : α) => @Pi.single ι (fun _ => α) (fun _ => z) d i x) ?ι ?α ?z ?d ?i ?x
note opObj "◌ᵒᵖ₀ - l1024" X := Opposite.op ?X
note valued "v⟨◌⟩ - -" Γ x := DFunLike.coe (@Valued.v ?R ?i ?Γ ?j ?k) ?x

/-! Categories -/
open CategoryTheory
note catL "⌜◌⌝ - - keep" C := (fun (C : Type (_ + 1)) (i : LargeCategory C) => i) ?C ?i
note catS "⌜◌⌝ₛ - - keep" C := (fun (C : Type _) (i : SmallCategory C) => i) ?C ?i
note cOp "◌ᵒᵖᶜ - l1024 cat wrap=𝒞" 𝒞 := @Category.opposite ?C ?𝒞
note cFun "◌⥤ᶜ◌ - r26 cat wrap=𝒞,𝒟" 𝒞 𝒟 := @Functor.category ?C ?𝒞 ?D ?𝒟
note cProd "◌×ᶜ◌ - r35 cat wrap=𝒞,𝒟" 𝒞 𝒟 := @CategoryTheory.prod' ?C ?𝒞 ?D ?𝒟
note cOver "Overᶜ - - cat wrap=𝒯" 𝒯 X := @instCategoryOver ?T ?𝒯 ?X
note cUnder "Underᶜ - - cat wrap=𝒯" 𝒯 X := @instCategoryUnder ?T ?𝒯 ?X
note cArrow "Arrowᶜ - - cat wrap=𝒯" 𝒯 := @instCategoryArrow ?T ?𝒯
note cShort "ShortComplexᶜ - - cat wrap=𝒞" 𝒞 := @ShortComplex.instCategory ?C ?𝒞 ?i
note cHomol "HomologicalComplexᶜ - - cat wrap=𝒱" 𝒱 c := @HomologicalComplex.instCategory ?ι ?V ?𝒱 ?i ?c
note cComma "Commaᶜ - - cat" L R := commaCategory (L := ?L) (R := ?R)
note cStr "StructuredArrowᶜ - - cat" S T := instCategoryStructuredArrow (S := ?S) (T := ?T)
note cCostr "CostructuredArrowᶜ - - cat" S T := instCategoryCostructuredArrow (S := ?S) (T := ?T)
note cCone "Coneᶜ - - cat" F := Limits.Cone.category (F := ?F)
note cCocone "Coconeᶜ - - cat" F := Limits.Cocone.category (F := ?F)
note cFull' "FullSubcategoryᶜ - - cat wrap=𝒞" 𝒞 P := @ObjectProperty.FullSubcategory.category ?C ?𝒞 ?P
note cQuiv "◌ᵠ - l1024 cat wrap=𝒞" 𝒞 := @CategoryStruct.toQuiver ?C (@Category.toCategoryStruct ?C ?𝒞)
note cStruct "◌ˢᵗ - l1024 cat wrap=𝒞" 𝒞 := @Category.toCategoryStruct ?C ?𝒞
note cHom "Homᶜ - - cat" 𝔅 a b := @Bicategory.homCategory ?B ?𝔅 ?a ?b
note hom₂ "◌⟹ᵇ⟨◌⟩◌ - r10 late=𝔅 keep" f g := @Quiver.Hom _ (@CategoryStruct.toQuiver _ (@Category.toCategoryStruct _ (@Bicategory.homCategory ?B ?𝔅 ?a ?b))) ?f ?g
note hom₁ "◌⟶ᵇ⟨◌⟩◌ - r10" a 𝔅 b := @Quiver.Hom ?B (@CategoryStruct.toQuiver ?B (@Bicategory.toCategoryStruct ?B ?𝔅)) ?a ?b
note iso₂ "◌≅ᵇ⟨◌⟩◌ - r10 late=𝔅 keep" f g := @Iso _ (@Bicategory.homCategory ?B ?𝔅 ?a ?b) ?f ?g
note comp₁ "◌≫ᵇ⟨◌⟩◌ - r80 late=𝔅 keep" f g := @CategoryStruct.comp ?B (@Bicategory.toCategoryStruct ?B ?𝔅) ?a ?b ?c ?f ?g
note id₂ "𝟙₂⟨◌⟩ - -" 𝔅 f := @CategoryStruct.id _ (@Category.toCategoryStruct _ (@Bicategory.homCategory ?B ?𝔅 ?a ?b)) ?f
note id₁ "𝟙ᵇ⟨◌⟩ - -" 𝔅 a := @CategoryStruct.id ?B (@Bicategory.toCategoryStruct ?B ?𝔅) ?a
note homV "◌⟶⟨◌⟩◌ - r10 also var=𝒞" X 𝒞 Y := @Quiver.Hom ?C (@CategoryStruct.toQuiver ?C (@Category.toCategoryStruct ?C ?𝒞)) ?X ?Y
note homF "◌⟹◌ - r10" F G := @Quiver.Hom (@CategoryTheory.Functor ?C ?𝒞 ?D ?𝒟) (@CategoryStruct.toQuiver _ (@Category.toCategoryStruct _ (@Functor.category ?C ?𝒞 ?D ?𝒟))) ?F ?G
note homL "◌⟶◌ - r10 levels" X Y := (fun (C : Type (_ + 1)) (i : LargeCategory C) (X Y : C) => @Quiver.Hom C (@CategoryStruct.toQuiver C (@Category.toCategoryStruct C i)) X Y) ?C ?i ?X ?Y
note homS "◌⟶ₛ◌ - r10 levels" X Y := (fun (C : Type _) (i : SmallCategory C) (X Y : C) => @Quiver.Hom C (@CategoryStruct.toQuiver C (@Category.toCategoryStruct C i)) X Y) ?C ?i ?X ?Y
note hom "◌⟶⟨◌⟩◌ - r10 wrap=𝒞" X 𝒞 Y := @Quiver.Hom ?C (@CategoryStruct.toQuiver ?C (@Category.toCategoryStruct ?C ?𝒞)) ?X ?Y
note homV' "◌⟶⟨◌⟩◌ - r10 also var=𝒞" X 𝒞 Y := @Quiver.Hom ?C (@ReflQuiver.toQuiver ?C (@catToReflQuiver ?C ?𝒞)) ?X ?Y
note homF' "◌⟹◌ - r10 also" F G := @Quiver.Hom (@CategoryTheory.Functor ?C ?𝒞 ?D ?𝒟) (@ReflQuiver.toQuiver _ (@catToReflQuiver _ (@Functor.category ?C ?𝒞 ?D ?𝒟))) ?F ?G
note homL' "◌⟶◌ - r10 also levels" X Y := (fun (C : Type (_ + 1)) (i : LargeCategory C) (X Y : C) => @Quiver.Hom C (@ReflQuiver.toQuiver C (@catToReflQuiver C i)) X Y) ?C ?i ?X ?Y
note homS' "◌⟶ₛ◌ - r10 also levels" X Y := (fun (C : Type _) (i : SmallCategory C) (X Y : C) => @Quiver.Hom C (@ReflQuiver.toQuiver C (@catToReflQuiver C i)) X Y) ?C ?i ?X ?Y
note hom' "◌⟶⟨◌⟩◌ - r10 also wrap=𝒞" X 𝒞 Y := @Quiver.Hom ?C (@ReflQuiver.toQuiver ?C (@catToReflQuiver ?C ?𝒞)) ?X ?Y
rule homOp "wrap=𝒞" := @Quiver.Hom (Opposite ?C) (@Quiver.opposite ?C (@CategoryStruct.toQuiver ?C (@Category.toCategoryStruct ?C ?𝒞))) ?X ?Y ⇒ @TrNote.hom (Opposite ?C) ?X (@TrNote.cOp ?C ?𝒞) ?Y
rule homLrs "-" := @Quiver.Hom AlgebraicGeometry.LocallyRingedSpace AlgebraicGeometry.LocallyRingedSpace.instQuiver ?X ?Y ⇒ @TrNote.homL _ AlgebraicGeometry.LocallyRingedSpace.instCategory ?X ?Y
rule homArr "wrap=𝒯" := @Quiver.Hom (@CategoryTheory.Arrow ?T ?𝒯) (@instQuiverArrow ?T ?𝒯) ?X ?Y ⇒ @TrNote.hom _ ?X (@TrNote.cArrow ?T ?𝒯) ?Y
rule homProd "wrap=𝒞,𝒟" := @Quiver.Hom _ (@CategoryStruct.toQuiver _ (@CategoryTheory.prod ?C (@Category.toCategoryStruct ?C ?𝒞) ?D (@Category.toCategoryStruct ?D ?𝒟))) ?X ?Y ⇒ @TrNote.hom _ ?X (@TrNote.cProd ?C ?D ?𝒞 ?𝒟) ?Y
note homSt "◌⟶ˢ⟨◌⟩◌ - r10" X 𝒞 Y := @Quiver.Hom ?C (@CategoryStruct.toQuiver ?C ?𝒞) ?X ?Y
note homQ "◌⟶q⟨◌⟩◌ - r10" X q Y := @Quiver.Hom ?V ?q ?X ?Y
rule uprod "cat wrap=𝒞,𝒟" := @uniformProd ?C ?𝒞 ?D ?𝒟 ⇒ @TrNote.cProd ?C ?D ?𝒞 ?𝒟
rule sprod "cat wrap=𝒞,𝒟" := @CategoryTheory.prod ?C (@Category.toCategoryStruct ?C ?𝒞) ?D (@Category.toCategoryStruct ?D ?𝒟) ⇒ @TrNote.cStruct _ (@TrNote.cProd ?C ?D ?𝒞 ?𝒟)
rule homX "shown" := @Quiver.Hom ?C (@CategoryStruct.toQuiver ?C (@Category.toCategoryStruct ?C ?𝒞)) ?X ?Y ⇒ @TrNote.hom ?C ?X ?𝒞 ?Y
rule homX' "shown" := @Quiver.Hom ?C (@ReflQuiver.toQuiver ?C (@catToReflQuiver ?C ?𝒞)) ?X ?Y ⇒ @TrNote.hom ?C ?X ?𝒞 ?Y
note compX "◌≫⟨◌⟩◌ - r80 shown late=𝒞 wrap=𝒞 keep" f g := @CategoryStruct.comp ?C (@Category.toCategoryStruct ?C ?𝒞) ?X ?Y ?Z ?f ?g
note forget "forget⟨◌⟩ - -" i := @forget ?C ?𝒞 ?FC ?CC ?f ?i
note forget₂ "forget₂⟨◌⟩ - -" i := @forget₂ ?C ?𝒞 ?FC ?CC ?f ?c ?D ?𝒟 ?FD ?CD ?g ?d ?i
note chom "hom⟨◌⟩ - -" i f := @ConcreteCategory.hom ?C ?𝒞 ?FC ?CC ?fl ?i ?X ?Y ?f
note ccomp "◌≫◌ - r80" f g := @CategoryStruct.comp ?C ?i ?X ?Y ?Z ?f ?g
note cidV "𝟙⟨◌⟩ - - var=𝒞" 𝒞 X := @CategoryStruct.id ?C (@Category.toCategoryStruct ?C ?𝒞) ?X
note cidL "𝟙ˡ - - levels" X := (fun (C : Type (_ + 1)) (i : LargeCategory C) (X : C) => @CategoryStruct.id C (@Category.toCategoryStruct C i) X) ?C ?i ?X
note cidS "𝟙ₛ - - levels" X := (fun (C : Type _) (i : SmallCategory C) (X : C) => @CategoryStruct.id C (@Category.toCategoryStruct C i) X) ?C ?i ?X
note cidF "𝟙ᶠ - -" F := @CategoryStruct.id _ (@Category.toCategoryStruct _ (@Functor.category ?C ?𝒞 ?D ?𝒟)) ?F
note cidW "𝟙⟨◌⟩ - - also wrap=𝒞" 𝒞 X := @CategoryStruct.id ?C (@Category.toCategoryStruct ?C ?𝒞) ?X
note cid "𝟙ᶜ - -" X := @CategoryStruct.id ?C ?i ?X
note functor "◌⥤◌ - r26 wrap=𝒞,𝒟" 𝒞 𝒟 := @CategoryTheory.Functor ?C ?𝒞 ?D ?𝒟
note hop "◌ᵒᵖ₁ - l1024" f := Quiver.Hom.op ?f
note hunop "◌ᵘⁿᵒᵖ₁ - l1024" f := Quiver.Hom.unop ?f
note pmap' "◌$q◌ - r100" F f := @Prefunctor.map ?V ?i ?W ?j ?F ?X ?Y ?f
note pmap₂ "◌$₂◌ - r100" F η := @PrelaxFunctorStruct.map₂ ?B ?q ?h ?C ?q' ?h' ?F ?a ?b ?f ?g ?η
note fcomp "◌⋙◌ - r80" F G := CategoryTheory.Functor.comp ?F ?G
note fmap "◌$₁◌ - r100" F f := @CategoryTheory.Functor.map ?C ?𝒞 ?D ?𝒟 ?F ?X ?Y ?f
note fid "𝟭 - - wrap=𝒞" 𝒞 := @CategoryTheory.Functor.id ?C ?𝒞
note shift "◌⇧⟨◌⟩◌ - l90" X s n := (@shiftFunctor ?C ?A ?𝒞 ?i ?s ?n).obj ?X
note shift₁ "◌⇧₁⟨◌⟩◌ - l90" f s n := (@shiftFunctor ?C ?A ?𝒞 ?i ?s ?n).map (X := ?X) (Y := ?Y) ?f
note biprod "◌⊞⟨◌⟩◌ - r20 wrap=𝒞" X 𝒞 Y := @Limits.biprod ?C ?𝒞 ?i ?X ?Y ?j
note cprod "◌⨯⟨◌⟩◌ - r20 wrap=𝒞" X 𝒞 Y := @Limits.prod ?C ?𝒞 ?X ?Y ?j
note ccoprod "◌⨿⟨◌⟩◌ - r20 wrap=𝒞" X 𝒞 Y := @Limits.coprod ?C ?𝒞 ?X ?Y ?j
note isoV "◌≅⟨◌⟩◌ - r10 also var=𝒞" X 𝒞 Y := @Iso ?C ?𝒞 ?X ?Y
note isoF "◌≅ᶠ◌ - r10" F G := @Iso (@CategoryTheory.Functor ?C ?𝒞 ?D ?𝒟) (@Functor.category ?C ?𝒞 ?D ?𝒟) ?F ?G
note isoL "◌≅◌ - r10 levels" X Y := (fun (C : Type (_ + 1)) (i : LargeCategory C) (X Y : C) => @Iso C i X Y) ?C ?i ?X ?Y
note isoS "◌≅ₛ◌ - r10 levels" X Y := (fun (C : Type _) (i : SmallCategory C) (X Y : C) => @Iso C i X Y) ?C ?i ?X ?Y
note iso "◌≅⟨◌⟩◌ - r10 wrap=𝒞" X 𝒞 Y := @Iso ?C ?𝒞 ?X ?Y
note isoTrans "◌≪≫◌ - r80" a b := Iso.trans ?a ?b
note cequiv "◌≌◌ - r10 wrap=𝒞,𝒟" 𝒞 𝒟 := @CategoryTheory.Equivalence ?C ?D ?𝒞 ?𝒟
note adj "◌⊣◌ - l15" F G := Adjunction ?F ?G
note catM "⌜◌⌝ᵐ - -" 𝒞 := (fun (C : Type _) (𝒞 : Category C) (i : MonoidalCategory C) => i) ?C ?𝒞 ?i
note tobj "◌⊗ᶜ⟨◌⟩◌ - r70" X 𝒱 Y := @MonoidalCategoryStruct.tensorObj ?C ?𝒞 (@MonoidalCategory.toMonoidalCategoryStruct ?C ?𝒞 ?𝒱) ?X ?Y
note thom "◌⊗ₘ◌ - r70" f g := @MonoidalCategoryStruct.tensorHom ?C ?𝒞 ?i ?X₁ ?Y₁ ?X₂ ?Y₂ ?f ?g
note wl "◌◁◌ - r81" X f := @MonoidalCategoryStruct.whiskerLeft ?C ?𝒞 ?i ?X ?Y₁ ?Y₂ ?f
note wr "◌▷◌ - l81" f Y := @MonoidalCategoryStruct.whiskerRight ?C ?𝒞 ?i ?X₁ ?X₂ ?f ?Y
note assocM "α_ - -" 𝒱 X Y Z := @MonoidalCategoryStruct.associator ?C ?𝒞 (@MonoidalCategory.toMonoidalCategoryStruct ?C ?𝒞 ?𝒱) ?X ?Y ?Z
note lunit "λ_ - -" 𝒱 X := @MonoidalCategoryStruct.leftUnitor ?C ?𝒞 (@MonoidalCategory.toMonoidalCategoryStruct ?C ?𝒞 ?𝒱) ?X
note runit "ρ_ - -" 𝒱 X := @MonoidalCategoryStruct.rightUnitor ?C ?𝒞 (@MonoidalCategory.toMonoidalCategoryStruct ?C ?𝒞 ?𝒱) ?X
note braid "β_ - -" 𝔅 X Y := @BraidedCategory.braiding ?C ?𝒞 ?𝒱 ?𝔅 ?X ?Y
note bwl "◌◁ᵇ◌ - r81" f η := @Bicategory.whiskerLeft ?B ?i ?a ?b ?c ?f ?g ?h ?η
note bwr "◌▷ᵇ◌ - l81" η h := @Bicategory.whiskerRight ?B ?i ?a ?b ?c ?f ?g ?η ?h
note bassoc' "αᵇ⟨◌⟩ - -" 𝔅 f g h := @Bicategory.associator ?B ?𝔅 ?a ?b ?c ?d ?f ?g ?h
note blunit' "λᵇ⟨◌⟩ - -" 𝔅 f := @Bicategory.leftUnitor ?B ?𝔅 ?a ?b ?f
note brunit' "ρᵇ⟨◌⟩ - -" 𝔅 f := @Bicategory.rightUnitor ?B ?𝔅 ?a ?b ?f
note stdS "Δ⟨◌⟩ - -" n := SSet.stdSimplex.obj (SimplexCategory.mk ?n)
note simplex "⦋◌⦌ - -" n := SimplexCategory.mk ?n
note sigmaO_p "∐⟨◌⟩ - - wrap=𝒞" 𝒞 f := @Limits.sigmaObj ?β ?C ?𝒞 ?f ?h
note piO_p "∏ᶜ⟨◌⟩ - - wrap=𝒞" 𝒞 f := @Limits.piObj ?β ?C ?𝒞 ?f ?h
note biprodO_p "⨁ᶜ⟨◌⟩ - - wrap=𝒞" 𝒞 f := @Limits.biproduct ?J ?C ?𝒞 ?z ?f ?h
note term "⊤_ - - wrap=𝒞" 𝒞 := @Limits.terminal ?C ?𝒞 ?h
note init "⊥_ - - wrap=𝒞" 𝒞 := @Limits.initial ?C ?𝒞 ?h
note mopM "◌ᴹᵒᵖ - l1024" C := MonoidalOpposite ?C
note ofHomT_p "↾◌ - r1000" f := TypeCat.ofHom ?f
note ofHomM_p "↟◌ - r1000" f := ModuleCat.ofHom ?f
note prefun' "◌⥤q◌ - l50" q r := @Prefunctor ?V ?q ?W ?r
note hprod "◌×ₘ◌ - r70" f g := CategoryTheory.Prod.mkHom ?f ?g
note tunit "𝟙ᵗ - -" 𝒱 := @MonoidalCategoryStruct.tensorUnit ?C ?𝒞 (@MonoidalCategory.toMonoidalCategoryStruct ?C ?𝒞 ?𝒱)
open AlgebraicGeometry
note sections "Γˢ - -" X U := (?X : Scheme).presheaf.obj (Opposite.op ?U)
note spre "◌⁻¹ᵁ◌ - r90" f U := (TopologicalSpace.Opens.map (Scheme.Hom.toLRSHom' ?f).toHom.base).obj ?U
note spt_p "↥ˢ◌ - r1000" X := ((?X : Scheme).toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace.carrier.carrier)
note stop "Scheme-top - -" X := (?X : Scheme).toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace.carrier
note spsh "Scheme-presheaf - -" X := (?X : Scheme).toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace.presheaf
note sprs "Scheme-presheafed - -" X := (?X : Scheme).toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace
note sshs "Scheme-sheafed - -" X := (?X : Scheme).toLocallyRingedSpace.toSheafedSpace
note sbase "Scheme-base - -" f := (Scheme.Hom.toLRSHom' ?f).toHom.base
note ptMod_p "↥ᴹ◌ - r1000" X := ModuleCat.carrier ?X
note ptSMod_p "↥ˢᴹ◌ - r1000" X := SemimoduleCat.carrier ?X
note ptAlg_p "↥ᴬ◌ - r1000" X := AlgCat.carrier ?X
note ptCAlg_p "↥ᶜᴬ◌ - r1000" X := CommAlgCat.carrier ?X
note ptBialg_p "↥ᴮᴬ◌ - r1000" X := BialgCat.carrier ?X
note ptCBialg_p "↥ᶜᴮᴬ◌ - r1000" X := CommBialgCat.carrier ?X
note ptBund_p "↥ᴮ◌ - r1000" X := CategoryTheory.Bundled.α ?X
note ptRep_p "↥ᴿ◌ - r1000" X := Rep.V ?X
note ptTRep_p "↥ᵀᴿ◌ - r1000" X := TopRep.V ?X
note ptHopf "↥ᴴ◌ - r1000" X := HopfAlgCat.carrier ?X
note ptCHopf "↥ᶜᴴ◌ - r1000" X := CommHopfAlgCat.X ?X
rule tobjM "first novar=𝒱 wrap=𝒞" := @MonoidalCategoryStruct.tensorObj ?C ?𝒞 (@MonoidalCategory.toMonoidalCategoryStruct ?C ?𝒞 ?𝒱) ?X ?Y ⇒ @TrNote.tobj ?C ?𝒞 ?X (@TrNote.catM ?C ?𝒞 ?𝒱) ?Y
rule tunitM "first novar=𝒱 wrap=𝒞" := @MonoidalCategoryStruct.tensorUnit ?C ?𝒞 (@MonoidalCategory.toMonoidalCategoryStruct ?C ?𝒞 ?𝒱) ⇒ @TrNote.tunit ?C ?𝒞 (@TrNote.catM ?C ?𝒞 ?𝒱)
rule assocMM "first novar=𝒱 wrap=𝒞" := @MonoidalCategoryStruct.associator ?C ?𝒞 (@MonoidalCategory.toMonoidalCategoryStruct ?C ?𝒞 ?𝒱) ?X ?Y ?Z ⇒ @TrNote.assocM ?C ?𝒞 (@TrNote.catM ?C ?𝒞 ?𝒱) ?X ?Y ?Z
rule lunitM "first novar=𝒱 wrap=𝒞" := @MonoidalCategoryStruct.leftUnitor ?C ?𝒞 (@MonoidalCategory.toMonoidalCategoryStruct ?C ?𝒞 ?𝒱) ?X ⇒ @TrNote.lunit ?C ?𝒞 (@TrNote.catM ?C ?𝒞 ?𝒱) ?X
rule runitM "first novar=𝒱 wrap=𝒞" := @MonoidalCategoryStruct.rightUnitor ?C ?𝒞 (@MonoidalCategory.toMonoidalCategoryStruct ?C ?𝒞 ?𝒱) ?X ⇒ @TrNote.runit ?C ?𝒞 (@TrNote.catM ?C ?𝒞 ?𝒱) ?X
note obj_mu "μ⟨◌，◌⟩ - - wrap=𝒞" 𝒞 X := @MonObj.mul ?C ?𝒞 ?𝒱 ?X ?i
note obj_eta "η⟨◌，◌⟩ - - wrap=𝒞" 𝒞 X := @MonObj.one ?C ?𝒞 ?𝒱 ?X ?i
note obj_iota "ι⟨◌，◌⟩ - - wrap=𝒞" 𝒞 X := @GrpObj.inv ?C ?𝒞 ?𝒱 ?X ?i
note obj_comul "Δᶜ⟨◌，◌⟩ - - wrap=𝒞" 𝒞 X := @ComonObj.comul ?C ?𝒞 ?𝒱 ?X ?i
note obj_counit "ε⟨◌，◌⟩ - - wrap=𝒞" 𝒞 X := @ComonObj.counit ?C ?𝒞 ?𝒱 ?X ?i
note obj_sigma "σ⟨◌，◌⟩ - - wrap=𝒞" 𝒞 X := @AddMonObj.add ?C ?𝒞 ?𝒱 ?X ?i
note obj_zeta "ζ⟨◌，◌⟩ - - wrap=𝒞" 𝒞 X := @AddMonObj.zero ?C ?𝒞 ?𝒱 ?X ?i
rule isoX "shown" := @Iso ?C ?𝒞 ?X ?Y ⇒ @TrNote.iso ?C ?X ?𝒞 ?Y
rule cidX "shown" := @CategoryStruct.id ?C (@Category.toCategoryStruct ?C ?𝒞) ?X ⇒ @TrNote.cidV ?C ?𝒞 ?X
rule appX "shown" := @DFunLike.coe ?F ?α ?β ?i ?f ⇒ @TrNote.app ?F ?α ?β ?f ?i
rule setX "shown" := @SetLike.coe ?A ?B ?i ?s ⇒ @TrNote.setc ?A ?B ?s ?i
note smulX "◌•⟨◌⟩◌ - r73 shown" a i b := @HSMul.hSMul ?M ?α ?α (@instHSMul ?M ?α ?i) ?a ?b
note mulX "◌*⟨◌⟩◌ - l70 shown" a i b := @HMul.hMul ?α ?α ?α (@instHMul ?α ?i) ?a ?b
note addX "◌+⟨◌⟩◌ - l65 shown" a i b := @HAdd.hAdd ?α ?α ?α (@instHAdd ?α ?i) ?a ?b

/-! Categories of structures, and notions at a given structure -/
note k1 "LocallyDiscreteᵇ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.locallyDiscreteBicategory ?C ?𝒞
note k2 "Repᶜ - - cat" k G := @_root_.Rep.instCategory ?k ?G ?i1 ?i2
note k3 "Triangleᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.Pretriangulated.triangleCategory ?C ?𝒞 ?i1
note k4 "Actionᶜ - - cat wrap=𝒱" 𝒱 G := @_root_.Action.instCategory ?V ?𝒱 ?G ?i1
note k5 "PresheafOfModulesᶜ - - cat" R := @_root_.PresheafOfModules.instCategory ?C ?𝒞 ?R
note k6 "SheafOfModulesᶜ - - cat" R := @_root_.SheafOfModules.instCategory ?C ?𝒞 ?J ?R
note k7 "Karoubiᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.Idempotents.Karoubi.instCategory ?C ?𝒞
note k8 "Monᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.Mon.instCategory ?C ?𝒞 ?i1
note k9 "HomotopyCategoryᶜ - - cat wrap=𝒱" 𝒱 c := @_root_.instCategoryHomotopyCategory ?ι ?V ?𝒱 ?i1 ?c
note k10 "DerivedCategoryᶜ - - cat wrap=𝒞" 𝒞 := @_root_.instCategoryDerivedCategory ?C ?𝒞 ?i1 ?i2
note k11 "Pseudofunctorˢ - - cat" 𝔅 ℭ := @CategoryTheory.Pseudofunctor.StrongTrans.categoryStruct ?B ?𝔅 ?C ?ℭ
note k12 "Elementsᶜ - - cat" F := @CategoryTheory.Functor.Elements.instCategory ?C ?𝒞 ?F
note k13 "TopCat-Presheafᶜ - - cat wrap=𝒞" 𝒞 X := @_root_.TopCat.instCategoryPresheaf ?C ?𝒞 ?X
note k14 "◌ᴹᵒᵖᶜ - l1024 cat wrap=𝒞" 𝒞 := @CategoryTheory.MonoidalOpposite.monoidalOppositeCategory ?C ?𝒞
note k15 "Grothendieckᶜ - - cat" F := @CategoryTheory.Grothendieck.instCategory ?C ?𝒞 ?F
note k16 "Comonᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.Comon.instCategory ?C ?𝒞 ?i1
note k17 "SpanBicatˢ - - cat" Wₗ Wᵣ := @CategoryTheory.Span.SpanBicat.instCategoryStruct ?C ?𝒞 ?Wₗ ?Wᵣ ?i1 ?i2 ?i3 ?i4 ?i5 ?i6 ?i7
note k18 "Adjˢ - - cat" 𝔅 := @CategoryTheory.Bicategory.Adj.instCategoryStruct ?B ?𝔅
note k19 "SheafedSpaceᶜ - - cat wrap=𝒞" 𝒞 := @_root_.AlgebraicGeometry.SheafedSpace.instCategory ?C ?𝒞
note k20 "WithTerminalᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.WithTerminal.instCategory ?C ?𝒞
note k21 "CatCospanTransformᶜ - - cat" F G F' G' := @CategoryTheory.Limits.CatCospanTransform.category ?A ?B ?C ?A' ?B' ?C' ?𝒜 ?ℬ ?𝒞 ?F ?G ?𝒜' ?ℬ' ?𝒞' ?F' ?G'
note k22 "Grpᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.Grp.instCategory ?C ?𝒞 ?i1
note k23 "WithInitialᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.WithInitial.instCategory ?C ?𝒞
note k24 "AddMonᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.AddMon.instCategory ?C ?𝒞 ?i1
note k25 "Squareᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.Square.category ?C ?𝒞
note k26 "TopRepᶜ - - cat" k G := @_root_.TopRep.instCategory ?k ?G ?i1 ?i2 ?i3
note k27 "◌ᵒᵖˢ - l1024 cat" 𝒞 := @CategoryTheory.CategoryStruct.opposite ?C ?𝒞
note k28 "Joinᶜ - - cat wrap=𝒞,𝒟" 𝒞 𝒟 := @CategoryTheory.Join.instCategory ?C ?𝒞 ?D ?𝒟
note k29 "EilenbergMooreᶜ - - cat" T := @CategoryTheory.Monad.Algebra.eilenbergMoore ?C ?𝒞 ?T
note k30 "AddGrpᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.AddGrp.instCategory ?C ?𝒞 ?i1
note k31 "CategoricalPullbackᶜ - - cat" F G := @CategoryTheory.Limits.CategoricalPullback.instCategory ?A ?B ?C ?𝒜 ?ℬ ?𝒞 ?F ?G
note k32 "CoEilenbergMooreᶜ - - cat" G := @CategoryTheory.Comonad.Coalgebra.eilenbergMoore ?C ?𝒞 ?G
note k33 "Adjᵇ - - cat" 𝔅 := @CategoryTheory.Bicategory.Adj.inst ?B ?𝔅
note k34 "SnakeInputᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.ShortComplex.SnakeInput.instCategory ?C ?𝒞 ?i1
note k35 "PreZeroHypercoverᶜ - - cat wrap=𝒞" 𝒞 S := @CategoryTheory.PreZeroHypercover.instCategory ?C ?𝒞 ?S
note k36 "CommMonᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.CommMon.instCategory ?C ?𝒞 ?i1 ?i2
note k37 "Mat_ᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.Mat_.instCategory ?C ?𝒞 ?i1
note k38 "Dialᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.Dial.instCategory ?C ?𝒞 ?i1 ?i2
note k39 "Coreᵍ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.coreCategory ?C ?𝒞
note k40 "PreOneHypercoverᶜ - - cat wrap=𝒞" 𝒞 S := @CategoryTheory.PreOneHypercover.instCategory ?C ?𝒞 ?S
note k41 "SimplicialObject-Augmentedᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.SimplicialObject.instCategoryAugmented ?C ?𝒞
note k42 "◌ᵒᵖᵇ - l1024 cat" 𝔅 := @_root_.Bicategory.Opposite.bicategory ?B ?𝔅
note k43 "Oplax-StrongTransˢ - - cat" 𝔅 ℭ := @CategoryTheory.Oplax.StrongTrans.categoryStruct ?B ?𝔅 ?C ?ℭ
note k44 "GrothendieckTopology-Pointᶜ - - cat" J := @CategoryTheory.GrothendieckTopology.Point.instCategory ?C ?𝒞 ?J
note k45 "◌ᵒᵖᵠ - l1024 cat" q := @_root_.Quiver.opposite ?V ?q
note k46 "CosimplicialObject-Augmentedᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.CosimplicialObject.instCategoryAugmented ?C ?𝒞
note k47 "CommGrpᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.CommGrp.instCategory ?C ?𝒞 ?i1 ?i2
note k48 "TopCat-Sheafᶜ - - cat wrap=𝒞" 𝒞 X := @_root_.TopCat.instCategorySheaf ?C ?𝒞 ?X
note k49 "LaxMonoidalFunctorᶜ - - cat wrap=𝒞,𝒟" 𝒞 𝒟 := @CategoryTheory.LaxMonoidalFunctor.instCategory ?C ?𝒞 ?i1 ?D ?𝒟 ?i2
note k50 "DescentDataᶜ - - cat" F f := @CategoryTheory.Pseudofunctor.DescentData.instCategory ?C ?𝒞 ?F ?ι ?S ?X ?f
note k51 "FreeGroupoidᵍ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.instGroupoidFreeGroupoid ?C ?𝒞
note k52 "CatCommSqOverᶜ - - cat wrap=𝒳" F G 𝒳 := @CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.instCategory ?A ?B ?C ?𝒜 ?ℬ ?𝒞 ?F ?G ?X ?𝒳
note k53 "DifferentialObjectᶜ - - cat wrap=𝒞" S 𝒞 := @CategoryTheory.DifferentialObject.categoryOfDifferentialObjects ?S ?i1 ?C ?𝒞 ?i2 ?i3
note k54 "Oplax-LaxTransˢ - - cat" 𝔅 ℭ := @CategoryTheory.Oplax.LaxTrans.instCategoryStructOplaxFunctor ?B ?𝔅 ?C ?ℭ
note k55 "Oplax-OplaxTransˢ - - cat" 𝔅 ℭ := @CategoryTheory.Oplax.OplaxTrans.categoryStruct ?B ?𝔅 ?C ?ℭ
note k56 "Centerᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.Center.instCategory ?C ?𝒞 ?i1
note k57 "SingleFunctorsᶜ - - cat wrap=𝒞,𝒟" 𝒞 𝒟 A := @CategoryTheory.SingleFunctors.instCategory ?C ?D ?𝒞 ?𝒟 ?A ?i1 ?i2
note k58 "HomologyPretheoryᶜ - - cat wrap=𝒞" 𝒞 c := @_root_.TopPair.HomologyPretheory.instCategory ?C ?𝒞 ?i1 ?ι ?c
note k59 "Indᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.instCategoryInd ?C ?𝒞
note k60 "◌≌ᶜ◌ - r10 cat wrap=𝒞,𝒟" 𝒞 𝒟 := @CategoryTheory.Equivalence.instCategory ?C ?𝒞 ?D ?𝒟
note k61 "Bimodᶜ - - cat" A B := @_root_.Bimod.instCategory ?C ?𝒞 ?i1 ?A ?B
note k62 "FreeReflᶜ - - cat" q := @CategoryTheory.Cat.FreeRefl.instCategory ?V ?q
note k63 "Lax-LaxTransˢ - - cat" 𝔅 ℭ := @CategoryTheory.Lax.LaxTrans.instCategoryStructLaxFunctor ?B ?𝔅 ?C ?ℭ
note k64 "Lax-OplaxTransˢ - - cat" 𝔅 ℭ := @CategoryTheory.Lax.OplaxTrans.instCategoryStructLaxFunctor ?B ?𝔅 ?C ?ℭ
note k65 "SpanBicatᵇ - - cat" Wₗ Wᵣ := @CategoryTheory.Span.SpanBicat.instBicategory ?C ?𝒞 ?Wₗ ?Wᵣ ?i1 ?i2 ?i3 ?i4 ?i5 ?i6 ?i7
note k66 "Centerᵠ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.Center.instQuiver ?C ?𝒞 ?i1
note k67 "MfldCatᶜ - - cat" I n := @_root_.ModelWithCorners.MfldCat.instCategory ?𝕜 ?i1 ?E ?i2 ?i3 ?H ?i4 ?I ?n
note k68 "Localization'ᶜ - - cat" W := @CategoryTheory.MorphismProperty.instCategoryLocalization' ?C ?𝒞 ?W ?i1
note k69 "SimplicialObject-Splitᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.SimplicialObject.instCategorySplit ?C ?𝒞
note k70 "Opposite-Homᶜ - - cat" 𝔅 a b := @_root_.Bicategory.Opposite.homCategory ?B ?𝔅 ?a ?b
note k71 "Adj-Homˢ - - cat" a b := @CategoryTheory.Bicategory.Adj.instCategoryStructHom ?B ?𝔅 ?a ?b
note k72 "OppositeShiftᶜ - - cat wrap=𝒞" 𝒞 A := @CategoryTheory.instCategoryOppositeShift ?C ?𝒞 ?A ?i1 ?i2
note k73 "Bimonᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.Bimon.instCategory ?C ?𝒞 ?i1 ?i2
note k74 "LaxBraidedFunctorᶜ - - cat wrap=𝒞,𝒟" 𝒞 𝒟 := @CategoryTheory.LaxBraidedFunctor.instCategory ?C ?𝒞 ?i1 ?i2 ?D ?𝒟 ?i3 ?i4
note k75 "ZeroHypercoverᶜ - - cat" J S := @CategoryTheory.Precoverage.ZeroHypercover.instCategory ?C ?𝒞 ?J ?S
note k76 "Pithᵇ - - cat" 𝔅 := @CategoryTheory.Bicategory.Pith.inst ?B ?𝔅
note k77 "EnrichedFunctorᶜ - - cat wrap=𝒱" 𝒱 C D := @CategoryTheory.EnrichedFunctor.category ?V ?𝒱 ?i1 ?C ?i2 ?D ?i3
note k78 "FilteredObjectᶜ - - cat wrap=𝒞,ℐ" 𝒞 ℐ := @CategoryTheory.FilteredObject.instCategory ?C ?𝒞 ?I ?ℐ
note k79 "Skeletonᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.instCategorySkeleton ?C ?𝒞
note k80 "FunctorsInvertingᶜ - - cat wrap=𝒟" W 𝒟 := @CategoryTheory.MorphismProperty.instCategoryFunctorsInverting ?C ?𝒞 ?W ?D ?𝒟
note k81 "Monadᵠ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.instQuiverMonad ?C ?𝒞
note k82 "PullbackShiftᶜ - - cat wrap=𝒞" 𝒞 x := @CategoryTheory.instCategoryPullbackShift ?C ?𝒞 ?A ?B ?i1 ?i2 ?i3 ?x
note k83 "Triangulated-SpectralObjectᶜ - - cat wrap=𝒞,ℐ" 𝒞 ℐ := @CategoryTheory.Triangulated.SpectralObject.instCategory ?C ?ι ?𝒞 ?ℐ ?i1 ?i2 ?i3 ?i4 ?i5
note k84 "EndMonoidalᶜ - - cat" ℭ X := @CategoryTheory.instCategoryEndMonoidal ?C ?ℭ ?X
note k85 "Lax-LaxTransᶜ - - cat" F G := @CategoryTheory.Lax.LaxTrans.homCategory ?B ?𝔅 ?C ?ℭ ?F ?G
note k86 "Lax-OplaxTransᶜ - - cat" F G := @CategoryTheory.Lax.OplaxTrans.homCategory ?B ?𝔅 ?C ?ℭ ?F ?G
note k87 "Oplax-LaxTransᶜ - - cat" F G := @CategoryTheory.Oplax.LaxTrans.homCategory ?B ?𝔅 ?C ?ℭ ?F ?G
note k88 "Oplax-OplaxTransᶜ - - cat" F G := @CategoryTheory.Oplax.OplaxTrans.homCategory ?B ?𝔅 ?C ?ℭ ?F ?G
note k89 "EilenbergMooreˢ - - cat" T := @CategoryTheory.Monad.Algebra.instCategoryStruct ?C ?𝒞 ?T
note k90 "RightResolutionᶜ - - cat" Φ X₂ := @CategoryTheory.LocalizerMorphism.RightResolution.instCategory ?C₁ ?C₂ ?𝒞₁ ?𝒞₂ ?W₁ ?W₂ ?Φ ?X₂
note k91 "CoEilenbergMooreˢ - - cat" G := @CategoryTheory.Comonad.Coalgebra.instCategoryStruct ?C ?𝒞 ?G
note k92 "RingObjCatᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.RingObjCat.instCategory ?C ?𝒞 ?i1 ?i2
note k93 "DayFunctorᶜ - - cat wrap=𝒞,𝒱" 𝒞 𝒱 := @CategoryTheory.MonoidalCategory.DayFunctor.instCategory ?C ?𝒞 ?V ?𝒱 ?i1 ?i2
note k94 "OneHypercoverᶜ - - cat" J S := @CategoryTheory.GrothendieckTopology.OneHypercover.instCategory ?C ?𝒞 ?J ?S
note k95 "StrongTransᶜ - - cat" F G := @CategoryTheory.Pseudofunctor.StrongTrans.homCategory ?B ?𝔅 ?C ?ℭ ?F ?G
note k96 "Adj-Homᶜ - - cat" a b := @CategoryTheory.Bicategory.Adj.instCategoryHom ?B ?𝔅 ?a ?b
note k97 "BinaryBiconeᶜ - - cat wrap=𝒞" 𝒞 P Q := @CategoryTheory.Limits.BinaryBicone.category ?C ?𝒞 ?i1 ?P ?Q
note k98 "LeftResolutionᶜ - - cat" Φ X₂ := @CategoryTheory.LocalizerMorphism.LeftResolution.instCategory ?C₁ ?C₂ ?𝒞₁ ?𝒞₂ ?W₁ ?W₂ ?Φ ?X₂
note k99 "CommRingObjCatᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.CommRingObjCat.instCategory ?C ?𝒞 ?i1 ?i2
note k100 "Pseudofunctor-CoGrothendieckˢ - - cat" F := @CategoryTheory.Pseudofunctor.CoGrothendieck.categoryStruct ?𝒮 ?𝒮' ?F
note k101 "Pith-Homᵍ - - cat" 𝔅 a b := @CategoryTheory.Bicategory.Pith.homGroupoid ?B ?𝔅 ?a ?b
note k102 "Quiver-FreeGroupoidᶜ - - cat" q := @_root_.Quiver.FreeGroupoid.instCategory ?V ?q
note k103 "DescentDataAsCoalgebraᶜ - - cat" F f := @CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra.instCategory ?C ?𝒞 ?F ?ι ?S ?X ?f
note k104 "CosimplicialObject-Truncatedᶜ - - cat wrap=𝒞" 𝒞 n := @CategoryTheory.CosimplicialObject.instCategoryTruncated ?C ?𝒞 ?n
note k105 "Lax-OplaxTransᵇ - - cat" 𝔅 ℭ := @CategoryTheory.Lax.OplaxTrans.LaxFunctor.bicategory ?B ?𝔅 ?C ?ℭ
note k106 "Oplax-OplaxTransᵇ - - cat" 𝔅 ℭ := @CategoryTheory.Oplax.OplaxTrans.OplaxFunctor.bicategory ?B ?𝔅 ?C ?ℭ
note k107 "Pseudofunctor-CoGrothendieckᶜ - - cat" F := @CategoryTheory.Pseudofunctor.CoGrothendieck.category ?𝒮 ?𝒮' ?F
note k108 "LeftFraction-Localizationᶜ - - cat" W := @CategoryTheory.MorphismProperty.LeftFraction.Localization.instCategory ?C ?𝒞 ?W ?i1
note k109 "Modᶜ - - cat wrap=𝒞,𝒟" 𝒞 𝒟 A := @CategoryTheory.Mod.instCategory ?C ?𝒞 ?i1 ?D ?𝒟 ?i2 ?A ?i3
note k110 "AddModᶜ - - cat wrap=𝒞,𝒟" 𝒞 𝒟 A := @CategoryTheory.AddMod.instCategory ?C ?𝒞 ?i1 ?D ?𝒟 ?i2 ?A ?i3
note k111 "SpectralSequenceᶜ - - cat wrap=𝒞" 𝒞 c r₀ := @CategoryTheory.SpectralSequence.instCategory ?C ?𝒞 ?i1 ?κ ?c ?r₀
note k112 "Pseudofunctorᵇ - - cat" 𝔅 ℭ := @CategoryTheory.Pseudofunctor.StrongTrans.instBicategory ?B ?𝔅 ?C ?ℭ
note k113 "Pseudofunctor-Grothendieckᶜ - - cat" F := @CategoryTheory.Pseudofunctor.Grothendieck.category ?𝒮 ?𝒮' ?F
note k114 "Lax-LaxTransᵇ - - cat" 𝔅 ℭ := @CategoryTheory.Lax.LaxTrans.LaxFunctor.bicategory ?B ?𝔅 ?C ?ℭ
note k115 "Oplax-LaxTransᵇ - - cat" 𝔅 ℭ := @CategoryTheory.Oplax.LaxTrans.OplaxFunctor.bicategory ?B ?𝔅 ?C ?ℭ
note k116 "Pseudofunctor-Grothendieckˢ - - cat" F := @CategoryTheory.Pseudofunctor.Grothendieck.categoryStruct ?𝒮 ?𝒮' ?F
note k117 "LocallyDiscreteˢ - - cat" 𝒞 := @CategoryTheory.LocallyDiscrete.categoryStruct ?C ?𝒞
note k118 "Oplax-StrongTransᶜ - - cat" F G := @CategoryTheory.Oplax.StrongTrans.homCategory ?B ?𝔅 ?C ?ℭ ?F ?G
note k119 "Spanᶜ - - cat" Wₗ Wᵣ c c' := @CategoryTheory.Span.instCategory ?C ?𝒞 ?Wₗ ?Wᵣ ?c ?c'
note k120 "CommComonᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.CommComon.instCategory ?C ?𝒞 ?i1 ?i2
note k121 "Subterminalsᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.instCategorySubterminals ?C ?𝒞
note k122 "PresheafedSpaceᶜ - - cat wrap=𝒞" 𝒞 := @_root_.AlgebraicGeometry.PresheafedSpace.categoryOfPresheafedSpaces ?C ?𝒞
note k123 "GradedObjectᶜ - - cat wrap=𝒞" 𝒞 β := @CategoryTheory.GradedObject.categoryOfGradedObjects ?C ?𝒞 ?β
note k124 "Πᶜ - - cat" 𝒞 := @CategoryTheory.pi ?I ?C ?𝒞
note k125 "◌⊕ᶜ◌ - r30 cat wrap=𝒞,𝒟" 𝒞 𝒟 := @CategoryTheory.sum ?C ?𝒞 ?D ?𝒟
note k126 "CochainComplex-shift - - cat wrap=𝒞" 𝒞 := @_root_.CochainComplex.instHasShiftInt ?C ?𝒞 ?i1
note k127 "Opposite-shift - - cat wrap=𝒞" 𝒞 := @CategoryTheory.Pretriangulated.Opposite.instHasShiftOppositeInt ?C ?𝒞 ?i1
note k128 "ForgetEnrichmentᶜ - - cat wrap=𝒲" C 𝒲 := @CategoryTheory.categoryForgetEnrichment ?C ?W ?𝒲 ?i1 ?i2
note k129 "Pathsᶜ - - cat" q := @CategoryTheory.Paths.categoryPaths ?V ?q
note k130 "FormalCoproductᶜ - - cat wrap=𝒞" 𝒞 := @CategoryTheory.Limits.FormalCoproduct.category ?C ?𝒞
note msetX "MeasurableSetᵖ⟬◌⟭ MeasurableSet⟬◌⟭ - shown" m s := @MeasurableSet ?α ?m ?s
note measX "Measure⟬◌⟭ - - shown" m := @MeasureTheory.Measure ?α ?m
note smeasX "StronglyMeasurableᵖ⟬◌⟭ StronglyMeasurable⟬◌⟭ - shown" m f := @MeasureTheory.StronglyMeasurable ?α ?β ?i ?m ?f
note aesmeasX "AeStronglyMeasurableᵖ⟬◌⟭ AeStronglyMeasurable⟬◌⟭ - shown" m f μ := @MeasureTheory.AEStronglyMeasurable ?α ?β ?i ?m ?m₀ ?f ?μ
note isOpenX "IsOpenᵖ⟬◌⟭ IsOpen⟬◌⟭ - shown" t s := @IsOpen ?X ?t ?s
note isClosedX "IsClosedᵖ⟬◌⟭ IsClosed⟬◌⟭ - shown" t s := @IsClosed ?X ?t ?s
note nhdsX "𝓝⟬◌⟭ - - shown" t x := @nhds ?X ?t ?x
note unifX "𝓤⟬◌⟭ - - shown" u := @uniformity ?α ?u
note normX "‖◌‖⟬◌⟭ - - shown" x i := @Norm.norm ?E ?i ?x
note nnnormX "‖◌‖₊⟬◌⟭ - - shown" x i := @NNNorm.nnnorm ?E ?i ?x
note muX "μ⟬◌⟭ - - shown" i := @MonObj.mul ?C ?𝒞 ?𝒱 ?X ?i
note etaX "η⟬◌⟭ - - shown" i := @MonObj.one ?C ?𝒞 ?𝒱 ?X ?i
note sigmaX "σ⟬◌⟭ - - shown" i := @AddMonObj.add ?C ?𝒞 ?𝒱 ?X ?i
note zetaX "ζ⟬◌⟭ - - shown" i := @AddMonObj.zero ?C ?𝒞 ?𝒱 ?X ?i
note affC "⟦◌⟧ᴬ - -" f := @DFunLike.coe _ _ _ (ContinuousAffineMap.instFunLike (R := ?R) (V := ?V) (W := ?W) (P := ?P) (Q := ?Q)) ?f
note affE "⟦◌⟧ᵃᵉ - -" e := @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _ (AffineEquiv.equivLike (k := ?k) (P₁ := ?P₁) (P₂ := ?P₂))) ?e
note affIE "⟦◌⟧ᵃⁱᵉ - -" e := @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _ (AffineIsometryEquiv.instEquivLike (𝕜 := ?𝕜) (P := ?P) (P₂ := ?P₂))) ?e
note affCE "⟦◌⟧ᴬᵉ - -" e := @DFunLike.coe _ _ _ (ContinuousAffineEquiv.instFunLike (k := ?k) (P₁ := ?P₁) (P₂ := ?P₂)) ?e
note affI "⟦◌⟧ᵃⁱ - -" f := @DFunLike.coe _ _ _ (AffineIsometry.instFunLike (𝕜 := ?𝕜) (P := ?P) (P₂ := ?P₂)) ?f
note hilb "⟦◌⟧ʰᵇ - -" b := @DFunLike.coe (HilbertBasis ?ι ?𝕜 ?E) _ _ HilbertBasis.instFunLike ?b
note simpl "⟦◌⟧ᐞ - -" x := @DFunLike.coe _ _ _ (SSet.stdSimplex.instFunLikeObjOppositeSimplexCategoryMkOpFinHAddNatOfNat ?n ?i) ?x
note smkX "⟮◌∶◌，◌⟯ - - shown" a p h := @Subtype.mk ?α ?p ?a ?h
note slcompX "◌∘ₛₗ⟨◌⟩◌ - r90 shown" f σ g := LinearMap.comp (σ₁₃ := ?σ) ?f ?g
note singleX "｛◌｝⟨◌⟩ - - shown" a β := @Singleton.singleton ?α ?β ?i ?a
