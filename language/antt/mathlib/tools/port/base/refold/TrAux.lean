-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import Mathlib
/-! `inferInstanceAs` unfolds each operation of the instance that it copies into `c._aux_n`. Here that operation, and each law, is a projection of the instance again. -/
open Lean Meta Elab Command
namespace TrMeta
def isAux (c : Name) : Name → Bool | .str p s => p == c && (s.startsWith "_aux_" || s.startsWith "_proof_") | _ => false
/-- The instance of the same class at what the types unfold to. -/
partial def source (ty : Expr) (fuel : Nat) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let info ← getFunInfo ty.getAppFn
  let mut moved := false
  let mut args : Array (Option Expr) := #[]
  for a in ty.getAppArgs, p in info.paramInfo do
    if p.isInstImplicit then args := args.push none
    else if let some b ← (if !moved && (← isType a) then withTransparency .all (unfoldDefinition? a) else pure none) then
      moved := true; args := args.push (some b.headBeta)
    else args := args.push (some a)
  unless moved do return none
  let ty' ← try mkAppOptM ty.getAppFn.constName! args catch _ => return none
  if let some i ← synthInstance? ty' then return some i
  source ty' (fuel - 1)
partial def walk (c : Name) (e i : Expr) : MetaM (Array Declaration) := do
  let e := (← if ← isProof e then pure e else whnfI e).eta
  let .const k ls := e.getAppFn | return #[]
  if isAux c k then
    let ys := e.getAppArgs
    unless ys.all (·.isFVar) && ls.all (·.isParam) do return #[]
    let d ← getConstInfo k
    let v ← instantiateMVars (← mkLambdaFVars ys i)
    if v.hasFVar || v.hasMVar then return #[]
    let us := ls.map fun | .param u => u | _ => .anonymous
    let type := d.type.instantiateLevelParams d.levelParams ls
    if d.isTheorem then return #[.thmDecl { name := `TrOv ++ k, levelParams := us, type, value := v }]
    unless ← withTransparency .all (isDefEq v (d.value!.instantiateLevelParams d.levelParams ls)) do throwError "another instance"
    return #[.defnDecl { name := `TrOv ++ k, levelParams := us, type, value := v, hints := .abbrev, safety := .safe }]
  let some (.ctorInfo ci) := (← getEnv).find? k | return #[]
  let some s := getStructureInfo? (← getEnv) ci.induct | return #[]
  let mut out := #[]
  for f in s.fieldNames, a in e.getAppArgs[ci.numParams:] do
    if a.getUsedConstants.any (isAux c) then out := out ++ (← walk c a (← withTransparency .all (mkProjection i f)))
  return out
/-- The same, as the proofs of the copy name it. -/
def named (c : Name) (ty v : Expr) : MetaM (Option Expr) := do
  let found ← IO.mkRef none
  let calls ← IO.mkRef #[]
  v.forEach fun e => do
    if let .const (.str p s) _ := e.getAppFn then if p == c && s.startsWith "_proof_" && !e.hasLooseBVars then calls.modify (·.push e)
  for e in (← calls.get)[:6] do
    let d ← getConstInfo e.getAppFn.constName!
    let some w := d.value? (allowOpaque := true) | continue
    ((w.instantiateLevelParams d.levelParams e.getAppFn.constLevels!).beta e.getAppArgs).forEach fun t => do
      if (← found.get).isNone && !t.hasLooseBVars && t.getAppFn.isConst && (← getConstInfo t.getAppFn.constName!).type.getForallBody.isAppOf ty.getAppFn.constName! then
        let u ← inferType t
        if u.isAppOf ty.getAppFn.constName! && !t.getUsedConstants.any (c.isPrefixOf ·) && !(← isProjectionFn t.getAppFn.constName!) then
          if ← withTransparency .all (isDefEq u ty) then found.set (some t)
  found.get
def line (k : Name) : MetaM Nat := return ((← findDeclarationRanges? k).map (·.range.pos.line)).getD 0
def one (c : Name) (d : DefinitionVal) : MetaM (Array Declaration) :=
  withTheReader Core.Context ({ · with maxHeartbeats := 20000 * 1000 }) <| withCurrHeartbeats <| lambdaTelescope d.value fun xs v => do
    let env ← getEnv
    let ty ← instantiateForall d.type xs
    let some i ← (do if let some i ← source ty 4 then pure (some i) else named c ty v) | return #[]
    let m := (env.getModuleIdxFor? c).get!.toNat
    for k in i.getUsedConstants do
      let mk := ((env.getModuleIdxFor? k).map (·.toNat)).getD (m + 1)
      if mk > m || (mk == m && (← line k) ≥ (← line c)) then return #[]
    walk c v i
def all : MetaM Unit := do
  let env ← getEnv
  let mut parents : NameSet := {}
  for (n, _) in env.constants.map₁ do
    if let .str p s := n then
      if s.startsWith "_aux_" && !isPrivateName n && env.contains p then parents := parents.insert p
  let r : DeclarationRange := ⟨⟨1, 0⟩, 0, ⟨1, 0⟩, 0⟩
  for c in parents do
    if let some (.defnInfo d) := env.find? c then
      for x in ← tryCatchRuntimeEx (one c d) (fun _ => pure #[]) do
        tryCatchRuntimeEx (do withCurrHeartbeats (addDecl x); addDeclarationRanges x.getTopLevelNames.head! ⟨r, r⟩) fun _ => pure ()
end TrMeta
set_option Elab.async false in
set_option maxHeartbeats 0 in
run_cmd liftTermElabM TrMeta.all
