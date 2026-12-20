-- Copyright (c) 2017 Kenny Lau. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kenny Lau, Mario Carneiro, Johannes Hölzl, Chris Hughes, Jens Wagemaker, Jon Eugster
-- Copyright (c) 2017 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro
-- Copyright (c) 2020 Yury Kudryashov. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Yury Kudryashov
-- Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Sébastien Gouëzel
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Yury Kudryashov
-- Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Sébastien Gouëzel
-- Modified by Anthropic, 2026-12-13
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.NumberTheory.Zsqrtd.Basic
/-! Instances whose data get names of their own, which stay shut. Lean checks that nothing else changes. -/
open MeasureTheory
open scoped ENNReal

noncomputable def Real.lebesgue : Measure ℝ := @volume ℝ measureSpaceOfInnerProductSpace

@[reducible] noncomputable def TrOv.Real.measureSpace : MeasureSpace ℝ := @MeasureSpace.mk ℝ Real.measurableSpace Real.lebesgue

example : TrOv.Real.measureSpace = Real.measureSpace := rfl

noncomputable def ENNReal.inv (a : ℝ≥0∞) : ℝ≥0∞ := sInf { b | 1 ≤ a * b }

@[reducible] noncomputable def TrOv.ENNReal.instInv : Inv ℝ≥0∞ := ⟨ENNReal.inv⟩

example : TrOv.ENNReal.instInv = ENNReal.instInv := rfl

open Lean Elab Meta in
/-- The structure `e` with the value of each field `field`, also in its parents, replaced by `f` of it. -/
partial def TrShut.replace (field : Name) (f : Expr → TermElabM Expr) (e : Expr) : TermElabM Expr := do
  let some (c, args) ← constructorApp? e | return e
  let fields := getStructureFields (← getEnv) c.induct
  mkAppN e.getAppFn <$> args.mapIdxM fun k a =>
    if k < c.numParams then pure a else if fields[k - c.numParams]! == field then f a else TrShut.replace field f a

open Lean Elab Command Meta in
/-- `shut I f N`: `N` is the value of the field `f` in the instance `I`, and `TrOv.I` is `I` with `N` in that place. -/
elab tk:"shut " inst:ident field:ident name:ident : command => liftTermElabM do
  let i ← getConstInfoDefn inst.getId
  let us := i.levelParams.map mkLevelParam
  let define (name : Name) (type value : Expr) (hints : ReducibilityHints) : TermElabM Unit := do
    addDecl <| .defnDecl { i with name, type, value, hints, all := [name] }
    addDeclarationRangesFromSyntax name tk
  let value ← forallTelescope i.type fun xs _ => do
    let e ← zetaReduce (← instantiateLambda i.value xs)
    mkLambdaFVars xs <| ← TrShut.replace field.getId (e := e) fun a => do
      define name.getId (← mkForallFVars xs (← inferType a)) (← mkLambdaFVars xs a) (.regular (getMaxHeight (← getEnv) a + 1))
      return mkAppN (.const name.getId us) xs
  define (`TrOv ++ i.name) i.type value i.hints
  setReducibleAttribute (`TrOv ++ i.name)
  unless (← getEnv).contains name.getId && (← ofExceptKernelException <| Kernel.isDefEq (← getEnv) {} value i.value) do
    throwError "{i.name} doesn't have the field {field.getId}, or its copy doesn't convert with it"

shut Units.instMul mul Units.mul
shut Units.instMonoid npow Units.npow
shut Units.instDiv div Units.div
shut AddUnits.instAdd add AddUnits.add
shut AddUnits.instAddMonoid nsmul AddUnits.nsmul
shut AddUnits.instSub sub AddUnits.sub
shut Zsqrtd.instAdd add Zsqrtd.add
shut Zsqrtd.instNeg neg Zsqrtd.neg
shut Zsqrtd.instMul mul Zsqrtd.mul
shut QuaternionAlgebra.instAdd add QuaternionAlgebra.add
shut QuaternionAlgebra.instNeg neg QuaternionAlgebra.neg
shut QuaternionAlgebra.instSub sub QuaternionAlgebra.sub
shut QuaternionAlgebra.instMul mul QuaternionAlgebra.mul

/-! As an `RCLike` field, ℂ has the action of ℝ that any complex space has. Lean checks that nothing else changes. -/
open Complex

@[reducible] noncomputable def Complex.realNormedAlgebra : NormedAlgebra ℝ ℂ where
  toSMul := (Module.complexToReal ℂ).toSMul
  algebraMap := @algebraMap ℝ ℂ _ _ Complex.instAlgebraOfReal
  commutes' := (Complex.instAlgebraOfReal (R := ℝ)).commutes'
  smul_def' _ _ := rfl
  norm_smul_le := (@NormedSpace.complexToReal ℂ _ NormedField.toNormedSpace).norm_smul_le

@[reducible] noncomputable def TrOv.Complex.instRCLike : RCLike ℂ where
  toNormedAlgebra := Complex.realNormedAlgebra
  re := ⟨⟨Complex.re, Complex.zero_re⟩, Complex.add_re⟩
  im := ⟨⟨Complex.im, Complex.zero_im⟩, Complex.add_im⟩
  I := Complex.I
  I_re_ax := I_re
  I_mul_I_ax := .inr Complex.I_mul_I
  re_add_im_ax := re_add_im
  ofReal_re_ax := ofReal_re
  ofReal_im_ax := ofReal_im
  mul_re_ax := mul_re
  mul_im_ax := mul_im
  conj_re_ax _ := rfl
  conj_im_ax _ := rfl
  conj_I_ax := conj_I
  norm_sq_eq_def_ax z := (normSq_eq_norm_sq z).symm
  mul_im_I_ax _ := mul_one _
  toPartialOrder := Complex.partialOrder
  le_iff_re_im := Iff.rfl

example : TrOv.Complex.instRCLike = Complex.instRCLike := rfl
