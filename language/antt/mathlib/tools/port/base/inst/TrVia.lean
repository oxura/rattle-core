-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import Mathlib
/-! Shortcuts: an instance whose result does not tell all its arguments (an out-parameter), taken at each named type of maps; and instances at closed types.
src/inst.rs reads TrVia.dump (tables.sh) and TrVia.tsv, the names that this file prints. -/
open Lean Meta Elab Command

def roads : List Name := [``AlgEquivClass.toRingEquivClass, ``AlgHomClass.toRingHomClass, ``ContinuousSemilinearEquivClass.continuousSemilinearMapClass,
  ``ContinuousSemilinearMapClass.toContinuousMapClass, ``DistribMulActionSemiHomClass.toAddMonoidHomClass, ``MulSemiringActionSemiHomClass.toRingHomClass,
  ``MulSemiringActionSemiHomClass.toMonoidHomClass, ``NonUnitalAlgEquivClass.toRingEquivClass, ``NonUnitalAlgHomClass.toNonUnitalRingHomClass, ``NonUnitalAlgSemiHomClass.toMulHomClass,
  ``SemilinearEquivClass.instSemilinearMapClass, ``SemilinearEquivClass.toAddEquivClass,
  ``SemilinearIsometryClass.toIsometryClass, ``SemilinearIsometryEquivClass.toSemilinearIsometryClass, ``SemilinearMapClass.instAddMonoidHomClass,
  ``SemilinearMapClass.toAddHomClass, ``SeminormClass.toAddGroupSeminormClass, ``AlgebraNormClass.toRingNormClass, ``MulAlgebraNormClass.toMulRingNormClass,
  ``ContinuousAlgEquivClass.toHomeomorphClass]

/-- The types of maps at which a road was found. -/
def heads : List Name := [``WeakDual, ``AbstractMeasure, ``AlgEquiv, ``AlgHom, ``AlgebraNorm, ``BialgEquiv, ``BialgHom, ``CharacterModule, ``CoalgEquiv, ``CoalgHom, ``CompletelyPositiveMap,
  ``ContIntertwiningMap, ``ContinuousAlgEquiv, ``ContinuousAlgHom, ``ContinuousLinearEquiv, ``ContinuousLinearMap, ``ContinuousLinearMapWOT, ``LinearEquiv,
  ``DistribMulActionHom, ``GradedAlgHom, ``LeftInvariantDerivation, ``LieDerivation, ``LieEquiv, ``LieHom, ``LieModuleEquiv, ``LieModuleHom, ``LinearIsometry,
  ``LinearIsometryEquiv, ``LinearMap, ``MulAlgebraNorm, ``MulSemiringActionHom, ``NonUnitalAlgHom, ``NonUnitalStarAlgHom, ``Polynomial.Gal, ``PositiveContinuousLinearMap,
  ``PositiveLinearMap, ``Seminorm, ``StarAlgEquiv, ``StarAlgHom, ``UniformConvergenceCLM, ``ContRepresentation.Equiv, ``QuadraticMap.Isometry, ``QuadraticMap.IsometryEquiv,
  ``Representation.Equiv, ``Representation.IntertwiningMap, ``LinearMap.BilinForm.Isometry, ``LinearMap.BilinForm.IsometryEquiv]

set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 4000 in
run_meta do
  let env ← getEnv
  let mut maps : Array Name := #[]
  for (c, _) in (instanceExtension.getState env).instanceNames.toList do
    let t := (← getConstInfo c).type.getForallBody
    if (t.isAppOf ``FunLike || t.isAppOf ``EquivLike) && heads.contains (t.getAppArgs[0]!.getAppFn.constName?.getD .anonymous) then maps := maps.push c
  let best ← IO.mkRef ({} : NameMap (Nat × TheoremVal))
  for j in maps.qsort Name.lt do
    let cj ← getConstInfo j
    for i in roads do
      tryCatchRuntimeEx (handler := fun _ => pure ()) <| withCurrHeartbeats <| withOptions (·.set `maxHeartbeats (40000 : Nat)) <| withTheReader Core.Context ({ · with maxHeartbeats := 40000000 }) <|
        forallTelescope cj.type fun ys r => do
          let f := r.getAppArgs[0]!
          let ci ← mkConstWithFreshMVarLevels i
          let (xs, bs, res) ← forallMetaTelescope (← inferType ci)
          unless ← isDefEq res.getAppArgs[0]! f do return
          for _ in [0:3] do
            for (x, b) in xs.zip bs do
              if (← x.mvarId!.isAssigned) then continue
              let t ← instantiateMVars (← inferType x)
              if b.isInstImplicit || (← isClass? t).isSome then
                if let .some v ← (try trySynthInstance t catch _ => pure .none) then discard <| isDefEq x v
          let (v, t) := (← instantiateMVars (mkAppN ci xs), ← instantiateMVars res)
          if v.hasMVar || t.hasMVar then return
          let cls := t.getAppFn.constName!
          let some w ← synthInstance? t | return
          unless roads.contains w.getAppFn.constName! do return
          let n := f.getAppFn.constName! ++ Name.mkSimple ("inst" ++ cls.getString!)
          if (← getEnv).contains n then return
          let (t, v) := (← mkForallFVars ys t, ← mkLambdaFVars ys v)
          let last := (t.getUsedConstants ++ v.getUsedConstants).foldl (fun m c => max m (((env.getModuleIdxFor? c).map (·.toNat)).getD 0)) 0
          best.modify fun b => if (b.find? n).all (last < ·.1) then b.insert n (last, { name := n, levelParams := cj.levelParams, type := t, value := v }) else b
  for (n, _, d) in (← best.get).toList do
    addDecl (.thmDecl d)
    IO.println s!"{n}"

@[reducible] noncomputable def Complex.instNormedSpaceReal : NormedSpace ℝ ℂ := NormedSpace.complexToReal
@[reducible] noncomputable def Complex.instMeasureSpace : MeasureTheory.MeasureSpace ℂ := measureSpaceOfInnerProductSpace
@[reducible] noncomputable def EuclideanSpace.instMeasureSpace {ι : Type*} [Fintype ι] : MeasureTheory.MeasureSpace (EuclideanSpace ℝ ι) := measureSpaceOfInnerProductSpace
#eval IO.println "Complex.instNormedSpaceReal\nComplex.instMeasureSpace\nEuclideanSpace.instMeasureSpace"

-- The uniformity of a valued ring at each named type.
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  for (j, _) in (instanceExtension.getState env).instanceNames.toList do
    let cj ← getConstInfo j
    unless cj.type.getForallBody.isAppOf ``Valued do continue
    forallTelescope cj.type fun ys r => do
      let some f := r.getAppArgs[0]!.getAppFn.constName? | return
      let n := f ++ `instUniformSpaceOfValued
      if (← getEnv).contains n || f == ``Subtype then return
      let v ← mkAppOptM ``Valued.toUniformSpace (r.getAppArgs.map some ++ #[some (mkAppN (mkConst j (cj.levelParams.map .param)) ys)])
      let (t, v) := (← mkForallFVars ys (← inferType v), ← mkLambdaFVars ys v)
      addDecl (.defnDecl { name := n, levelParams := cj.levelParams, type := t, value := v, hints := .abbrev, safety := .safe })
      setReducibilityStatus n .reducible
      IO.println s!"+{n}"

-- The roads between the monotonicity classes, at the classes' own names.
theorem AddLeftMono.toAddLeftReflectLT {α : Type*} [Add α] [LinearOrder α] [AddLeftMono α] : AddLeftReflectLT α := inferInstance
theorem AddGroup.toAddLeftReflectLE {α : Type*} [AddGroup α] [LE α] [AddLeftMono α] : AddLeftReflectLE α := inferInstance
theorem AddGroup.toAddLeftReflectLT {α : Type*} [AddGroup α] [LT α] [AddLeftStrictMono α] : AddLeftReflectLT α := inferInstance
theorem AddRightMono.toAddRightReflectLT {α : Type*} [Add α] [LinearOrder α] [AddRightMono α] : AddRightReflectLT α := inferInstance
theorem AddGroup.toAddRightReflectLE {α : Type*} [AddGroup α] [LE α] [AddRightMono α] : AddRightReflectLE α := inferInstance
theorem AddGroup.toAddRightReflectLT {α : Type*} [AddGroup α] [LT α] [AddRightStrictMono α] : AddRightReflectLT α := inferInstance
theorem AddLeftMono.toAddRightMono {α : Type*} [AddCommSemigroup α] [LE α] [AddLeftMono α] : AddRightMono α := inferInstance
theorem AddLeftStrictMono.toAddRightStrictMono {α : Type*} [AddCommSemigroup α] [LT α] [AddLeftStrictMono α] : AddRightStrictMono α := inferInstance
theorem AddLeftReflectLE.toAddRightReflectLE {α : Type*} [AddCommSemigroup α] [LE α] [AddLeftReflectLE α] : AddRightReflectLE α := inferInstance
theorem AddLeftReflectLT.toAddRightReflectLT {α : Type*} [AddCommSemigroup α] [LT α] [AddLeftReflectLT α] : AddRightReflectLT α := inferInstance
theorem AddRightMono.toAddRightStrictMono {α : Type*} [Add α] [IsRightCancelAdd α] [PartialOrder α] [AddRightMono α] : AddRightStrictMono α := inferInstance
theorem MulLeftMono.toMulLeftReflectLT {α : Type*} [Mul α] [LinearOrder α] [MulLeftMono α] : MulLeftReflectLT α := inferInstance
theorem Group.toMulLeftReflectLE {α : Type*} [Group α] [LE α] [MulLeftMono α] : MulLeftReflectLE α := inferInstance
theorem Group.toMulLeftReflectLT {α : Type*} [Group α] [LT α] [MulLeftStrictMono α] : MulLeftReflectLT α := inferInstance
theorem MulRightMono.toMulRightReflectLT {α : Type*} [Mul α] [LinearOrder α] [MulRightMono α] : MulRightReflectLT α := inferInstance
theorem Group.toMulRightReflectLE {α : Type*} [Group α] [LE α] [MulRightMono α] : MulRightReflectLE α := inferInstance
theorem Group.toMulRightReflectLT {α : Type*} [Group α] [LT α] [MulRightStrictMono α] : MulRightReflectLT α := inferInstance
theorem MulLeftMono.toMulRightMono {α : Type*} [CommSemigroup α] [LE α] [MulLeftMono α] : MulRightMono α := inferInstance
theorem MulLeftStrictMono.toMulRightStrictMono {α : Type*} [CommSemigroup α] [LT α] [MulLeftStrictMono α] : MulRightStrictMono α := inferInstance
theorem MulLeftReflectLE.toMulRightReflectLE {α : Type*} [CommSemigroup α] [LE α] [MulLeftReflectLE α] : MulRightReflectLE α := inferInstance
theorem MulLeftReflectLT.toMulRightReflectLT {α : Type*} [CommSemigroup α] [LT α] [MulLeftReflectLT α] : MulRightReflectLT α := inferInstance
theorem MulRightMono.toMulRightStrictMono {α : Type*} [Mul α] [IsRightCancelMul α] [PartialOrder α] [MulRightMono α] : MulRightStrictMono α := inferInstance
#eval IO.println "+AddLeftMono.toAddLeftReflectLT\n+AddGroup.toAddLeftReflectLE\n+AddGroup.toAddLeftReflectLT\n+AddRightMono.toAddRightReflectLT\n+AddGroup.toAddRightReflectLE\n+AddGroup.toAddRightReflectLT\n+AddLeftMono.toAddRightMono\n+AddLeftStrictMono.toAddRightStrictMono\n+AddLeftReflectLE.toAddRightReflectLE\n+AddLeftReflectLT.toAddRightReflectLT\n+AddRightMono.toAddRightStrictMono\n+MulLeftMono.toMulLeftReflectLT\n+Group.toMulLeftReflectLE\n+Group.toMulLeftReflectLT\n+MulRightMono.toMulRightReflectLT\n+Group.toMulRightReflectLE\n+Group.toMulRightReflectLT\n+MulLeftMono.toMulRightMono\n+MulLeftStrictMono.toMulRightStrictMono\n+MulLeftReflectLE.toMulRightReflectLE\n+MulLeftReflectLT.toMulRightReflectLT\n+MulRightMono.toMulRightStrictMono"

-- 0 and 1 of the numbers, where no algebra is at hand yet.
@[reducible] def Nat.instZeroOfOfNat : Zero ℕ := Zero.ofOfNat0
@[reducible] def Nat.instOneOfOfNat : One ℕ := One.ofOfNat1
@[reducible] def Int.instZeroOfOfNat : Zero ℤ := Zero.ofOfNat0
@[reducible] def Int.instOneOfOfNat : One ℤ := One.ofOfNat1
@[reducible] def Rat.instZeroOfOfNat : Zero ℚ := Zero.ofOfNat0
@[reducible] def Rat.instOneOfOfNat : One ℚ := One.ofOfNat1
@[reducible] def Fin.instZeroOfOfNat {n : ℕ} [NeZero n] : Zero (Fin n) := Zero.ofOfNat0
@[reducible] def Fin.instOneOfOfNat {n : ℕ} [NeZero n] : One (Fin n) := One.ofOfNat1
#eval IO.println "+Nat.instZeroOfOfNat\n+Nat.instOneOfOfNat\n+Int.instZeroOfOfNat\n+Int.instOneOfOfNat\n+Rat.instZeroOfOfNat\n+Rat.instOneOfOfNat\n+Fin.instZeroOfOfNat\n+Fin.instOneOfOfNat"

-- Behind a ~, no slot: an instance at a synonym that stays open is the instance at what it stands for.
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  for (j, _) in (instanceExtension.getState env).instanceNames.toList do
    let cj ← getConstInfo j
    unless cj.type.getForallBody.getAppArgs.any (·.isAppOf ``TangentSpace) do continue
    forallTelescope cj.type fun ys r => do
      let r' ← Meta.transform r (pre := fun e => do
        if e.isAppOfArity ``TangentSpace 12 then return .done e.getAppArgs[2]!
        if e.isApp && e.getAppFn.isConst && !e.hasLooseBVars && (← isClass? (← inferType e)).isSome && (← inferType e).getAppArgs.any (·.isAppOf ``TangentSpace) then
          let t ← Meta.transform (← inferType e) (pre := fun e => return if e.isAppOfArity ``TangentSpace 12 then .done e.getAppArgs[2]! else .continue)
          if let some v ← (try synthInstance? t catch _ => pure none) then return .done v
        return .continue)
      let some v ← (try synthInstance? r' catch _ => pure none) | return
      unless ← isDefEq v (mkAppN (mkConst j (cj.levelParams.map .param)) ys) do return
      let n := j ++ `plain
      let (t, v) := (← mkForallFVars ys r, ← mkLambdaFVars ys v)
      addDecl (if ← isProp t then .thmDecl { name := n, levelParams := cj.levelParams, type := t, value := v } else .defnDecl { name := n, levelParams := cj.levelParams, type := t, value := v, hints := .abbrev, safety := .safe })
      IO.println s!"~{n}"

-- The inner product by which Lean's statements make ℝ a normed space over itself.
@[reducible] noncomputable def Real.instInnerProductSpaceReal : InnerProductSpace ℝ ℝ := RCLike.toInnerProductSpaceReal
#eval IO.println "+Real.instInnerProductSpaceReal"

-- The laws of a valued ring at each named type.
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  for (j, _) in (instanceExtension.getState env).instanceNames.toList do
    let cj ← getConstInfo j
    unless cj.type.getForallBody.isAppOf ``Valued do continue
    for i in [``Valued.toIsUniformAddGroup, ``Valued.instIsTopologicalRing, ``Valued.isTopologicalDivisionRing, ``Valued.completable] do
      forallTelescope cj.type fun ys r => do
        let some f := r.getAppArgs[0]!.getAppFn.constName? | return
        if f == ``Subtype || f == ``UniformSpace.Completion || f == ``AbstractCompletion.space then return
        let (xs, bs, res) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels i))
        unless ← isDefEq res.getAppArgs[0]! r.getAppArgs[0]! do return
        for _ in [0:2] do
          for (x, b) in xs.zip bs do
            if (← x.mvarId!.isAssigned) then continue
            let t ← instantiateMVars (← inferType x)
            if b.isInstImplicit || (← isClass? t).isSome then
              if let .some v ← (try trySynthInstance t catch _ => pure .none) then discard <| isDefEq x v
        let t ← instantiateMVars res
        if t.hasMVar then return
        let some v ← synthInstance? t | return
        let n := f ++ Name.mkSimple ("inst" ++ t.getAppFn.constName!.getString! ++ "OfValued")
        if (← getEnv).contains n then return
        addDecl (.thmDecl { name := n, levelParams := cj.levelParams, type := ← mkForallFVars ys t, value := ← mkLambdaFVars ys v })
        IO.println s!"+{n}"
