-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Mathlib
import Batteries
open Lean Meta Elab Term Command
/-! For each structure with default values: S.ofDefaults, which fills them and runs the fields' tactics. What a tactic does not prove stays an argument. -/

/-- What Mathlib's instances write where Lean has no default, with the law that says so. -/
def usual : List (Name × Name) := [(`nsmul, `nsmul_succ), (`zsmul, `zsmul_succ'), (`nnqsmul, `nnqsmul_def), (`qsmul, `qsmul_def), (`nnqsmul_def, `nnqsmul_def), (`qsmul_def, `qsmul_def)]
def isUsual (env : Environment) (s f : Name) : Bool := usual.any fun (g, law) => f == g && (findField? env s law).isSome
def usualTerm (f : Name) : TermElabM Term := match f with
  | `nsmul => `(nsmulRec)
  | `zsmul => `(zsmulRec nsmulRec)
  | `nnqsmul | `qsmul => `(_)
  | _ => `(fun _ _ => rfl)
def hasDefault (env : Environment) (s f : Name) : Bool := (getEffectiveDefaultFnForField? env s f).isSome || isUsual env s f
def tacticOf (env : Environment) (top s f : Name) : Option Name :=
  [top, s, (findField? env top f).getD s].findSome? fun p => let k := p ++ f ++ `_autoParam; if env.contains k then some k else none
/-- A datum that a tactic supplies. -/
def supplied (env : Environment) (top s f : Name) : Bool :=
  (tacticOf env top s f).isSome && ((getProjFnForField? env s f).bind env.find?).any (!·.isTheorem)
partial def soft (env : Environment) (top s : Name) : Bool :=
  (getStructureFields env s).any fun f => match isSubobjectField? env s f with
    | some p => soft env top p
    | none => hasDefault env top f || supplied env top s f
/-- The fields that are given: a parent with no default goes in whole. -/
partial def given (env : Environment) (top s : Name) : Array (Name × Name) :=
  (getStructureFields env s).flatMap fun f => match isSubobjectField? env s f with
    | some p => if soft env top p then given env top p else #[(s, f)]
    | none => if hasDefault env top f then #[] else #[(s, f)]

partial def defaulted (env : Environment) (top s : Name) : Array Name :=
  (getStructureFields env s).flatMap fun f => match isSubobjectField? env s f with
    | some p => if soft env top p then defaulted env top p else #[]
    | none => if hasDefault env top f then #[f] else #[]

def instanceOf (ty : Expr) (known : Array (Name × Expr)) (holes : Array Name) (more : Array Name := #[]) : TermElabM Expr := do
  let c ← more.mapM fun f => do `(Parser.Term.structInstField| $(mkIdent f):ident := $(← usualTerm f))
  let a ← known.mapM fun (f, x) => do `(Parser.Term.structInstField| $(mkIdent f):ident := $(← exprToSyntax x))
  let b ← holes.mapM fun f => `(Parser.Term.structInstField| $(mkIdent f):ident := ?$(mkIdent f))
  let items := a ++ b ++ c
  let e ← withoutErrToSorry <| elabTermEnsuringType (← `({ $items:structInstField,* })) ty
  synthesizeSyntheticMVarsNoPostponing
  return e

/-- The first of the holes whose type names no hole. -/
def ready (fs : Array (Name × Name)) (ok : Name × Name → Bool) : TermElabM (Option ((Name × Name) × MVarId × Expr)) :=
  fs.findSomeM? fun x => do
    let some m := (← getMCtx).findUserName? x.2 | return none
    let t := (← instantiateMVars (← m.getType)).cleanupAnnotations.headBeta
    return if ok x && !t.hasExprMVar then some (x, m, t) else none

partial def make (s : Name) : TermElabM Unit := do
  let env ← getEnv
  let c ← getConstInfo s
  let ctor := getStructureCtor env s
  let tactic (x : Name × Name) := tacticOf env s x.1 x.2
  let kind (x : Name × Name) (t : Expr) : MetaM BinderInfo := return if (isSubobjectField? env x.1 x.2).isSome && (← isClass? t).isSome then .instImplicit else .default
  forallBoundedTelescope ctor.type ctor.numParams fun ps _ => do
    let ty := mkAppN (mkConst s (c.levelParams.map mkLevelParam)) ps
    let rec last (e : Expr) (fs : Array (Name × Name)) (xs : Array Expr) : TermElabM Unit := do
      if fs.isEmpty then
        let v ← instantiateMVars (← mkLambdaFVars (ps ++ xs) (← instantiateMVars e))
        let t ← instantiateMVars (← mkForallFVars (ps ++ xs) ty)
        if v.hasMVar || v.hasSorry then throwError "open"
        let n := s ++ `ofDefaults
        if ← isProp ty then
          addDecl <| .thmDecl { name := n, levelParams := c.levelParams, type := t, value := v }
        else
          let v ← withDeclNameForAuxNaming n <| abstractNestedProofs (cache := false) v
          addDecl <| .defnDecl { name := n, levelParams := c.levelParams, type := t, value := v, hints := .abbrev, safety := .safe }
          setReducibleAttribute n
      else
        let some (x, m, t) ← ready fs (fun _ => true) | throwError "no field is ready"
        let own := ((tactic x).bind fun k => (evalSyntaxConstant env {} k).toOption).toList
        let byRfl ← `(tactic| (intros; rfl))
        let law ← isProp t
        for tac in own ++ (if law then [byRfl.raw] else []) do
          if ← m.isAssigned then break
          let saved ← saveState
          tryCatchRuntimeEx (do
            let g ← mkFreshExprSyntheticOpaqueMVar t
            let left ← withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000000 }) <| withCurrHeartbeats <| withoutErrToSorry <| Tactic.run g.mvarId! (Tactic.withoutRecover (Tactic.evalTactic tac))
            let p ← instantiateMVars g
            if !left.isEmpty || p.hasSorry || p.hasExprMVar then throwError "left"
            m.assign p) fun _ => saved.restore
        let rest := fs.filter (· != x)
        if ← m.isAssigned then last e rest xs else
        withLocalDecl x.2 (← kind x t) t fun y => do m.assign y; last e rest (xs.push y)
    -- first the fields whose types need no default
    let rec first (fs : Array (Name × Name)) (known : Array (Name × Expr)) : TermElabM Unit := do
      let saved ← saveState
      discard <| instanceOf ty known (fs.map (·.2) ++ defaulted env s s)
      let next ← ready fs fun x => (tactic x).isNone
      saved.restore
      match next with
      | some (x, _, t) => withLocalDecl x.2 (← kind x t) t fun y => first (fs.filter (· != x)) (known.push (x.2, y))
      | none => last (← instanceOf ty known (fs.map (·.2)) ((defaulted env s s).filter (isUsual env s))) fs (known.map (·.2))
    first (given env s s) #[]

run_cmd do
  let env ← getEnv
  let mut ok : Nat := 0
  let mut bad : Array (Name × String) := #[]
  for (s, c) in env.constants.map₁.toList do
    let .inductInfo _ := c | continue
    unless isStructure env s && !s.isInternal && soft env s s do continue
    let some m := env.getModuleIdxFor? s | continue
    let m := env.header.moduleNames[m.toNat]!
    unless (m.getRoot == `Mathlib && !(`Mathlib.Tactic).isPrefixOf m && !(`Mathlib.Util).isPrefixOf m && !(`Mathlib.Lean).isPrefixOf m && !(`Mathlib.Testing).isPrefixOf m && !([`Mathlib, `Lean, `Tactic].contains s.getRoot)) || [`Monad, `Applicative, `Functor].contains s do continue
    try liftTermElabM (make s); ok := ok + 1 catch ex => bad := bad.push (s, ← ex.toMessageData.toString)
  logInfo m!"made {ok}, not {bad.size}: {bad.map fun (s, w) => s!"{s}: {w.take 90}"}"

/-! For each class S that Function.Injective.s pulls back: S.along, which carries S β to α along w : β → α and u : α → β. -/

/-- e : t with β for α, as a term of t. -/
partial def carry (α β w u : Expr) (t e : Expr) (up : Bool) : MetaM Expr := do
  if t == α then return mkApp (if up then w else u) e
  if !t.containsFVar α.fvarId! then return e
  let .forallE n d b bi := t | throwError "no arrow"
  if b.hasLooseBVars then throwError "dependent"
  withLocalDecl n bi (if up then d else d.replaceFVar α β) fun x => do
    mkLambdaFVars #[x] (← carry α β w u b (mkApp e (← carry α β w u d x (!up))).headBeta up)

def along (g : Name) : TermElabM Unit := do
  let c ← getConstInfo g
  forallTelescope c.type fun xs r => do
    let some s := r.getAppFn.constName? | throwError "no class"
    let some f ← xs.findM? (fun x => return (← x.fvarId!.getUserName) == `f) | throwError "no f"
    let .forallE _ α β _ ← inferType f | throwError "no map"
    unless α.isFVar && β.isFVar do throwError "no types"
    withLocalDeclD `wrap (← mkArrow β α) fun w => do withLocalDeclD `unwrap (← mkArrow α β) fun u => do
    let wu ← withLocalDeclD `a α fun a => do mkForallFVars #[a] (← mkEq (mkApp w (mkApp u a)) a)
    let uw ← withLocalDeclD `b β fun b => do mkForallFVars #[b] (← mkEq (mkApp u (mkApp w b)) b)
    withLocalDeclD `wrap_unwrap wu fun p => withLocalDeclD `unwrap_wrap uw fun q => do
    let mut keep := #[]
    let mut ys := #[]
    for x in xs do
      let t := (← instantiateMVars (← inferType x)).replaceFVars (xs.extract 0 ys.size) ys
      if x == f then ys := ys.push u
      else if t.isAppOf ``Function.Injective then ys := ys.push (← mkAppM ``Function.LeftInverse.injective #[← mkExpectedTypeHint p (← mkAppM ``Function.LeftInverse #[w, u])])
      else if ← isProp t then
        ys := ys.push (← forallTelescope t fun zs e => do
          let l := e
          let h ← if let some (a, _) := e.iff? then mkAppM ``Iff.refl #[a] else pure (mkApp q (← mkFreshExprMVar β))
          unless ← withTransparency .all (isDefEq (← inferType h) e) do throwError "no law {l}"
          mkLambdaFVars zs (← instantiateMVars h))
      else if (← x.fvarId!.getBinderInfo).isInstImplicit && t.containsFVar α.fvarId! then
        unless isStructure (← getEnv) t.getAppFn.constName! do throwError "no structure"
        let k := getStructureCtor (← getEnv) t.getAppFn.constName!
        let i ← synthInstance (← mkAppOptM t.getAppFn.constName! (t.getAppArgs.map fun a => if a.isFVar || !a.containsFVar α.fvarId! then some (a.replaceFVar α β) else none))
        let mut v := mkAppN (mkConst k.name t.getAppFn.constLevels!) t.getAppArgs
        for j in [0:k.numFields] do
          let .forallE _ d _ _ ← whnfD (← inferType v) | throwError "no field"
          v := mkApp v (← carry α β w u d (.proj k.induct j i) true)
        ys := ys.push v
      else keep := keep.push x; ys := ys.push x
    let types ← keep.filterM fun x => return !(← x.fvarId!.getBinderInfo).isInstImplicit
    let all := types ++ #[w, u, p, q] ++ keep.filter (!types.contains ·)
    let n := s ++ `along
    let v ← withDeclNameForAuxNaming n <| abstractNestedProofs (cache := false) (← instantiateMVars (← mkLambdaFVars all (mkAppN (mkConst g (c.levelParams.map mkLevelParam)) ys)))
    addDecl <| .defnDecl { name := n, levelParams := c.levelParams, type := ← mkForallFVars all (r.replaceFVars xs ys), value := v, hints := .abbrev, safety := .safe }
    setReducibleAttribute n

run_cmd do
  let env ← getEnv
  let mut ok : Nat := 0
  let mut bad : Array (Name × String) := #[]
  for (g, c) in env.constants.map₁.toList do
    let .defnInfo _ := c | continue
    unless g.getPrefix == `Function.Injective && (c.type.getForallBody.getAppFn.constName?.any (isClass env)) do continue
    try liftTermElabM (along g); ok := ok + 1 catch ex => bad := bad.push (g, ← ex.toMessageData.toString)
  logInfo m!"along: made {ok}, not {bad.size}: {bad.map fun (s, w) => s!"{s.getString!}: {(w.replace "\n" " ").take 60}"}"

/-! For each fact of gcongr that is stated as Monotone f or its kin, or as an iff: X.gcongr, from a ≤ b to f a ≤ f b. -/
run_cmd liftTermElabM do
  let mut seen : NameSet := {}
  for (_, ls) in (Mathlib.Tactic.GCongr.gcongrExt.getState (← getEnv)).toList do
    for l in ls do
      let d := l.declName
      if seen.contains d then continue
      seen := seen.insert d
      let c ← getConstInfo d
      let add (n : Name) (type value : Expr) := addDecl <| .thmDecl { name := n, levelParams := c.levelParams, type, value }
      let .str p s := d | continue
      if s.startsWith "_gcongr_" then add (p ++ if s == "_gcongr_1" then `gcongr else `gcongr') c.type (c.value! (allowOpaque := true)) else
      forallTelescope c.type fun xs r => do
        unless [``Monotone, ``StrictMono, ``Antitone, ``StrictAnti].any r.isAppOf do return
        forallBoundedTelescope (← unfoldDefinition r) (some 3) fun ys q => do
          let v := mkAppN (mkConst d (c.levelParams.map mkLevelParam)) (xs ++ ys)
          withNewBinderInfos ((ys.extract 0 2).map (·.fvarId!, .implicit)) do
            add (d ++ `gcongr) (← mkForallFVars (xs ++ ys) (← Core.betaReduce q)) (← mkLambdaFVars (xs ++ ys) v)
