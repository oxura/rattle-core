-- Copyright (c) 2015 Microsoft Corporation. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Leonardo de Moura, Mario Carneiro
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro, Kevin Buzzard, Yury Kudryashov, Frédéric Dupuis,
--   Heather Macbeth
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro, Kyle Miller
-- Copyright (c) 2017 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro
-- Copyright (c) 2017 Kim Morrison. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Tim Baumann, Stephen Morgan, Kim Morrison, Floris van Doorn
-- Copyright (c) 2021 Kim Morrison. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johan Commelin, Kim Morrison
-- Copyright (c) 2018 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro, Robert Y. Lewis
-- Copyright (c) 2018 Chris Hughes. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne, Benjamin Davidson
-- Copyright (c) 2018 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro, Kevin Kappelmann
-- Copyright (c) 2022 Joseph Myers. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Joseph Myers
-- Copyright (c) 2018 Kenny Lau. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kenny Lau, Joey van Langen, Casper Putz
-- Copyright (c) 2024 Yury Kudryashov. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Yury Kudryashov
-- Copyright (c) 2018 Sébastien Gouëzel. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Sébastien Gouëzel
-- Copyright (c) 2018 Chris Hughes. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Chris Hughes, Johannes Hölzl, Kim Morrison, Jens Wagemaker, Johan Commelin
-- Copyright (c) 2020 Johan Commelin. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johan Commelin
-- Copyright (c) 2015 Microsoft Corporation. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Leonardo de Moura, Jeremy Avigad, Minchao Wu, Mario Carneiro
-- Copyright (c) 2019 Reid Barton. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Patrick Massot, Sébastien Gouëzel, Zhouhang Zhou, Reid Barton
-- Copyright (c) 2025 Joël Riou. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Joël Riou
-- Copyright (c) 2018 Chris Hughes. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Chris Hughes, Joey van Langen, Casper Putz
-- Copyright (c) 2020 Chris Hughes. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Chris Hughes
-- Copyright (c) 2023 María Inés de Frutos-Fernández. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: María Inés de Frutos-Fernández
-- Copyright (c) 2025 Thomas Browning. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Thomas Browning
-- Copyright (c) 2018 Kenny Lau. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kenny Lau, Chris Hughes, Anne Baanen
-- Copyright (c) 2023 Sébastien Gouëzel. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Sébastien Gouëzel
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro, Floris van Doorn
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro, Floris van Doorn
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro, Floris van Doorn, Violeta Hernández Palacios
-- Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Violeta Hernández Palacios
-- Modified by Anthropic, 2026-12-13
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.RingTheory.IsGaloisGroup.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.SetTheory.Cardinal.ENat
/-! Definitions that choose what is unique, changed from Mathlib's to do so with no choice. The axioms aren't assumed: NAMES.tsv maps each to what the library's Base defines or proves. -/
set_option autoImplicit false
set_option warn.classDefReducibility false
set_option linter.overlappingInstances false
universe u

axiom TrBase.sole {α : Sort u} (h : Nonempty α) (one : ∀ a b : α, a = b) : α
axiom TrBase.the {α : Sort u} (p : α → Prop) (h : ∃ x, p x) (one : ∀ a b, p a → p b → a = b) : α
axiom TrBase.the_spec {α : Sort u} (p : α → Prop) (h : ∃ x, p x) (one : ∀ a b, p a → p b → a = b) : p (TrBase.the p h one)

open Lean Elab Term in
/-- The type of a constant, over the overrides that stand so far. -/
elab "anew% " x:ident : term => do
  let env ← getEnv
  let t := (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo x)).type
  return t.replace fun | .const n ls => if env.contains (`TrOv ++ n) && !n.isInternalDetail then some (.const (`TrOv ++ n) ls) else none | _ => none

open Lean Elab Command in
/-- `again X := v` declares `TrOv.X`, with the levels and the type of `X`. -/
elab "again " x:ident " := " v:term : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverload x
  let i ← getConstInfo c
  -- the name of an equation is reserved
  let n := match c with | .str (.str p a) b => if b == "eq_1" || b == "eq_def" then .str p s!"{a}.{b}" else c | _ => c
  let (n, us) := (mkIdent (`TrOv ++ n), (i.levelParams.map mkIdent).toArray)
  let d ← if us.isEmpty then `(Parser.Command.declId| $n:ident) else `(Parser.Command.declId| $n:ident.{$us,*})
  withScope (fun s => { s with levelNames := [] }) do
    if i matches .thmInfo _ then elabCommand (← `(theorem $d : anew% $(mkCIdent c) := $v))
    else elabCommand (← `(noncomputable def $d : anew% $(mkCIdent c) := $v))

open Lean Meta Elab Term in
/-- A proof that the inverse of `Equiv.ofBijective` is `surjInv`, where `@[simps]` had unfolded it. -/
elab "inverse% " x:ident : term => do
  forallTelescope (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo x)).type fun xs t => do
    let r := t.appArg!
    let some s := r.find? (·.isAppOfArity ``Function.Bijective.surjective 4) | throwError "no bijection"
    let (f, hf, b) := (s.appFn!.appArg!, s.appArg!, r.appArg!)
    let e ← mkAppM ``Equiv.apply_symm_apply #[← mkAppM ``Equiv.ofBijective #[f, hf], b]
    let k ← mkEqSymm (← mkAppM ``Function.surjInv_eq #[s, b])
    mkLambdaFVars xs (← mkAppOptM' (← mkAppM ``Function.Bijective.injective #[hf]) #[t.appFn!.appArg!, r, ← mkEqTrans e k])

open Lean Meta Elab Term in
/-- Lean's proof, with `Equiv.ofBijective` folded again. -/
elab "folded% " x:ident : term => do
  let v := (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo x)).value! (allowOpaque := true)
  let part (field : Name) (s : Expr) := mkApp3 (.const field s.getAppFn.constLevels!) (s.getArg! 0) (s.getArg! 1)
    (mkAppN (.const ``Equiv.ofBijective s.getAppFn.constLevels!) s.getAppArgs)
  return v.replace fun e =>
    if e.isAppOfArity ``Function.surjInv 4 && e.appArg!.isAppOfArity ``Function.Bijective.surjective 4 then
      some (part ``Equiv.invFun e.appArg!)
    else if e.isAppOfArity ``Function.leftInverse_surjInv 4 then some (part ``Equiv.left_inv e)
    else if e.isAppOfArity `Equiv.ofBijective._proof_1 4 then some (part ``Equiv.right_inv e)
    else none

open TrBase Function

again Equiv.ofBijective := fun f hf =>
  { toFun := f
    invFun := fun b => the (fun a => f a = b) (hf.2 b) fun _ _ h k => hf.1 (h.trans k.symm)
    left_inv := fun a => hf.1 (the_spec (fun x => f x = f a) _ _)
    right_inv := fun b => the_spec (fun a => f a = b) _ _ }

again Equiv.ofInjective := fun f hf =>
  { toFun := fun a => ⟨f a, a, rfl⟩
    invFun := fun b => the (fun a => f a = b.1) b.2 fun _ _ h k => hf (h.trans k.symm)
    left_inv := fun a => hf (the_spec (fun x => f x = f a) _ _)
    right_inv := fun b => Subtype.ext (the_spec (fun a => f a = b.1) _ _) }

again LinearEquiv.ofInjective := fun f _ _ h =>
  { LinearMap.rangeRestrict f with
    toFun := LinearMap.rangeRestrict f
    invFun := fun y => the (fun x => f x = y.1) y.2 fun _ _ e k => h (e.trans k.symm)
    left_inv := fun x => h (the_spec (fun z => f z = f x) _ _)
    right_inv := fun y => Subtype.ext (the_spec (fun x => f x = y.1) _ _) }

again Set.Finite.fintype := fun h => sole h.nonempty_fintype fun a b => Subsingleton.elim a b
again Fintype.ofFinite := fun α _ => sole (nonempty_fintype α) fun a b => Subsingleton.elim a b

section
open CategoryTheory
again CategoryTheory.inv := fun {_} _ {X Y} f I =>
  the (fun g : Y ⟶ X => f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y) I.1 fun g g' h k =>
    (Category.comp_id g).symm.trans <| (congrArg (g ≫ ·) k.1.symm).trans <| (Category.assoc g f g').symm.trans <|
      (congrArg (· ≫ g') h.2).trans (Category.id_comp g')
again CategoryTheory.IsIso.hom_inv_id := fun {_} _ {X Y} f I => (the_spec (fun g : Y ⟶ X => f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y) I.1 _).1
again CategoryTheory.IsIso.inv_hom_id := fun {_} _ {X Y} f I => (the_spec (fun g : Y ⟶ X => f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y) I.1 _).2
end

section
open scoped Classical
again ComplexShape.next := fun c i => if h : ∃ j, c.Rel i j then the (fun j => c.Rel i j) h fun _ _ => c.next_eq else i
again ComplexShape.prev := fun c i => if h : ∃ j, c.Rel j i then the (fun j => c.Rel j i) h fun _ _ => c.prev_eq else i
again ComplexShape.next_eq' := fun c i j h => (dite_eq_left ⟨j, h⟩).trans (c.next_eq (the_spec (fun j => c.Rel i j) _ _) h)
again ComplexShape.prev_eq' := fun c i j h => (dite_eq_left ⟨j, h⟩).trans (c.prev_eq (the_spec (fun j => c.Rel j i) _ _) h)
end

again CauSeq.lim := fun {_} _ _ _ {_} _ {abv} _ _ s =>
  the (fun b => s ≈ CauSeq.const abv b) (CauSeq.complete s) fun _ _ h k =>
    CauSeq.const_equiv.1 (Setoid.trans (Setoid.symm h) k)
again CauSeq.equiv_lim := fun {_} _ _ _ {_} _ {abv} _ _ s => the_spec (fun b => s ≈ CauSeq.const abv b) _ _

theorem Real.cos_lt_cos_of_mem_Icc_one_two {x y : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) (hy : y ∈ Set.Icc (1 : ℝ) 2) (h : y < x) :
    cos x < cos y := by
  have a : 0 < sin ((x + y) / 2) := sin_pos_of_pos_of_le_two (by linarith [hx.1, hy.1]) (by linarith [hx.2, hy.2])
  have b : 0 < sin ((x - y) / 2) := sin_pos_of_pos_of_le_two (by linarith) (by linarith [hx.2, hy.1])
  rw [← sub_neg, cos_sub_cos]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos two_pos) a) b

theorem Real.cos_eq_zero_unique (x y : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 2 ∧ cos x = 0) (hy : y ∈ Set.Icc (1 : ℝ) 2 ∧ cos y = 0) :
    x = y :=
  le_antisymm (le_of_not_gt fun h => (cos_lt_cos_of_mem_Icc_one_two hx.1 hy.1 h).ne (hx.2.trans hy.2.symm))
    (le_of_not_gt fun h => (cos_lt_cos_of_mem_Icc_one_two hy.1 hx.1 h).ne (hy.2.trans hx.2.symm))

again Real.pi := 2 * the (fun x => x ∈ Set.Icc (1 : ℝ) 2 ∧ Real.cos x = 0) Real.exists_cos_eq_zero Real.cos_eq_zero_unique
theorem Real.pi_div_two_spec : TrOv.Real.pi / 2 ∈ Set.Icc (1 : ℝ) 2 ∧ cos (TrOv.Real.pi / 2) = 0 :=
  (mul_div_cancel_left₀ _ two_ne_zero : TrOv.Real.pi / 2 = _).symm ▸ the_spec _ exists_cos_eq_zero cos_eq_zero_unique
again Real.cos_pi_div_two := Real.pi_div_two_spec.2
again Real.one_le_pi_div_two := Real.pi_div_two_spec.1.1
again Real.pi_div_two_le_two := Real.pi_div_two_spec.1.2

theorem exists_floor_of_bounded {α : Type u} [Ring α] [LinearOrder α] [IsOrderedRing α] [Nontrivial α]
    (bounded : ∀ x : α, ∃ n : ℕ, x ≤ n) (x : α) : ∃ fl : ℤ, ∀ z : ℤ, z ≤ fl ↔ (z : α) ≤ x :=
  exists_floor' x
    ((bounded (-x)).elim fun n hn => ⟨-n, by rw [Int.cast_neg, Int.cast_natCast]; exact neg_le.1 hn⟩)
    ((bounded x).elim fun n hn => ⟨n, (Int.cast_natCast n : ((n : ℤ) : α) = n).symm ▸ hn⟩)

again FloorRing.ofBounded := fun α _ _ _ _ bounded =>
  .ofFloor α
    (fun x => the (fun fl : ℤ => ∀ z : ℤ, z ≤ fl ↔ (z : α) ≤ x) (exists_floor_of_bounded bounded x) fun a b h k =>
      Int.le_antisymm ((k a).2 ((h a).1 (Int.le_refl a))) ((h b).2 ((k b).1 (Int.le_refl b))))
    fun n x => (the_spec (fun fl : ℤ => ∀ z : ℤ, z ≤ fl ↔ (z : α) ≤ x) _ _ n).symm

again toIcoDiv := fun {_} _ _ _ _ {p} hp a b =>
  the (fun n : ℤ => b - n • p ∈ Set.Ico a (a + p)) (existsUnique_sub_zsmul_mem_Ico hp b a).exists
    fun _ _ => (existsUnique_sub_zsmul_mem_Ico hp b a).unique
again sub_toIcoDiv_zsmul_mem_Ico := fun {_} _ _ _ _ {p} _ a b => the_spec (fun n : ℤ => b - n • p ∈ Set.Ico a (a + p)) _ _
again toIcoDiv_eq_iff := fun hp a b _ =>
  ⟨fun e => e ▸ TrOv.sub_toIcoDiv_zsmul_mem_Ico hp a b,
    (existsUnique_sub_zsmul_mem_Ico hp b a).unique (TrOv.sub_toIcoDiv_zsmul_mem_Ico hp a b)⟩
again toIocDiv := fun {_} _ _ _ _ {p} hp a b =>
  the (fun n : ℤ => b - n • p ∈ Set.Ioc a (a + p)) (existsUnique_sub_zsmul_mem_Ioc hp b a).exists
    fun _ _ => (existsUnique_sub_zsmul_mem_Ioc hp b a).unique
again sub_toIocDiv_zsmul_mem_Ioc := fun {_} _ _ _ _ {p} _ a b => the_spec (fun n : ℤ => b - n • p ∈ Set.Ioc a (a + p)) _ _
again toIocDiv_eq_iff := fun hp a b _ =>
  ⟨fun e => e ▸ TrOv.sub_toIocDiv_zsmul_mem_Ioc hp a b,
    (existsUnique_sub_zsmul_mem_Ioc hp b a).unique (TrOv.sub_toIocDiv_zsmul_mem_Ioc hp a b)⟩

again ringChar := fun R _ => the (CharP R) (CharP.existsUnique R).exists fun _ _ => (CharP.existsUnique R).unique
again ringChar.spec := fun R _ => @CharP.cast_eq_zero_iff R _ _ (the_spec (CharP R) _ _)
again ringChar.eq := fun R _ _ C => (CharP.existsUnique R).unique (the_spec (CharP R) _ _) C

section
open scoped Classical
again Cardinal.toENatAux := fun c =>
  if h : ∃ n : ℕ, (n : Cardinal) = c then
    (the (fun n : ℕ => (n : Cardinal) = c) h fun _ _ e k => Nat.cast_injective (e.trans k.symm) : ℕ)
  else ⊤
again Cardinal.toENatAux_nat := fun n =>
  (dite_eq_left ⟨n, rfl⟩).trans (congrArg Nat.cast (Nat.cast_injective (the_spec (fun m : ℕ => (m : Cardinal) = n) _ _)))
again Cardinal.toENatAux_eq_top := fun ha => dite_eq_right fun ⟨_, hn⟩ => ha.not_gt (hn ▸ Cardinal.natCast_lt_aleph0)

theorem WellFoundedLT.exists_isLeast {α : Type u} [LinearOrder α] [WellFoundedLT α] {s : Set α} (hs : s.Nonempty) :
    ∃ a, IsLeast s a :=
  (wellFounded_lt.has_min s hs).imp fun _ h => ⟨h.1, fun x hx => le_of_not_gt (h.2 x hx)⟩

again WellFoundedLT.conditionallyCompleteLinearOrderBot := fun α i₁ i₂ _ =>
  { __ := i₁
    __ := i₂
    __ := LinearOrder.toLattice
    __ :=
      let : InfSet α :=
        ⟨fun s => if hs : s.Nonempty then the (IsLeast s) (WellFoundedLT.exists_isLeast hs) fun _ _ => IsLeast.unique else ⊥⟩
      conditionallyCompleteLatticeOfLatticeOfsInf α fun s _ hn =>
        (congrArg (IsGLB s) (dite_eq_left hn)).mpr (IsLeast.isGLB (the_spec (IsLeast s) _ _))
    csSup_empty :=
      have hb : (⊥ : α) ∈ upperBounds (∅ : Set α) := fun _ h => h.elim
      (dite_eq_left ⟨⊥, hb⟩).trans (bot_unique ((the_spec (IsLeast (upperBounds ∅)) _ _).2 hb))
    csSup_of_not_bddAbove := fun _ H =>
      have hb : (⊥ : α) ∈ upperBounds (∅ : Set α) := fun _ h => h.elim
      (dite_eq_right H).trans (Eq.symm ((dite_eq_left (c := (upperBounds (∅ : Set α)).Nonempty) ⟨⊥, hb⟩).trans
        (bot_unique ((the_spec (IsLeast (upperBounds ∅)) _ _).2 hb))))
    csInf_of_not_bddBelow := fun s H => (H (OrderBot.bddBelow s)).elim }
end

section
open Polynomial
again Polynomial.roots := fun {R} _ _ p =>
  haveI := Classical.decEq R
  haveI := Classical.dec (p = 0)
  if h : p = 0 then ∅ else
    the (fun s : Multiset R => (Multiset.card s : WithBot ℕ) ≤ degree p ∧ ∀ a, s.count a = rootMultiplicity a p)
      (exists_multiset_roots h) fun _ _ e k => Multiset.ext.2 fun a => (e.2 a).trans (k.2 a).symm
again Polynomial.roots_def := fun {R} _ _ iR p ip0 => by
  obtain rfl := Subsingleton.elim iR (Classical.decEq R)
  obtain rfl := Subsingleton.elim ip0 (Classical.dec (p = 0))
  let _ := Classical.decEq R
  exact congrArg (@dite _ _ (Classical.dec (p = 0)) _) (funext fun h => Multiset.ext.2 fun a =>
    ((the_spec (fun s : Multiset R => (Multiset.card s : WithBot ℕ) ≤ degree p ∧ ∀ a, s.count a = rootMultiplicity a p)
      (exists_multiset_roots h) _).2 a).trans ((Classical.choose_spec (exists_multiset_roots h)).2 a).symm)
end

/-! Proofs that had unfolded one of these -/
again Equiv.ofBijective.eq_1 := fun _ _ => Equiv.ext fun _ => rfl
again OrderIso.ofSurjective_symm_apply := @(inverse% _root_.OrderIso.ofSurjective_symm_apply)
again Finset.equivMap_symm_apply := @(inverse% _root_.Finset.equivMap_symm_apply)
again IsHomeomorph.homeomorph_symm_apply := @(inverse% _root_.IsHomeomorph.homeomorph_symm_apply)
again CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective_symm_apply :=
  @(inverse% _root_.CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective_symm_apply)
again CochainComplex.HomComplex.CohomologyClass.equivOfIsKProjective_symm_apply :=
  @(inverse% _root_.CochainComplex.HomComplex.CohomologyClass.equivOfIsKProjective_symm_apply)
again FiniteField.frobeniusAlgEquivOfAlgebraic_symm_apply := @(inverse% _root_.FiniteField.frobeniusAlgEquivOfAlgebraic_symm_apply)
again FiniteField.frobeniusAlgEquiv_symm_apply := @(inverse% _root_.FiniteField.frobeniusAlgEquiv_symm_apply)
again SemidirectProduct.mulEquivSubgroup_symm_apply := @(inverse% _root_.SemidirectProduct.mulEquivSubgroup_symm_apply)
again Field.absoluteGaloisGroup.mapOfAlgebra_toFun_symm_apply := @(inverse% _root_.Field.absoluteGaloisGroup.mapOfAlgebra_toFun_symm_apply)
again Field.absoluteGaloisGroup.map_toFun_symm_apply := @(inverse% _root_.Field.absoluteGaloisGroup.map_toFun_symm_apply)
again IsGaloisGroup.mulEquivAlgEquiv_symm_apply := @(inverse% _root_.IsGaloisGroup.mulEquivAlgEquiv_symm_apply)
again Matrix.det_mul := @(folded% _root_.Matrix.det_mul)

section
open scoped Classical
again ComplexShape.next.eq_1 := fun c i =>
  dite_congr rfl (fun h => c.next_eq (the_spec (fun j => c.Rel i j) h _) h.choose_spec) fun _ => rfl
again ComplexShape.prev.eq_1 := fun c i =>
  dite_congr rfl (fun h => c.prev_eq (the_spec (fun j => c.Rel j i) h _) h.choose_spec) fun _ => rfl
again ComplexShape.next_eq_self' := fun _ _ hj => dite_eq_right fun h => h.elim hj
again ComplexShape.prev_eq_self' := fun _ _ hj => dite_eq_right fun h => h.elim hj
end
theorem TrOv.ChainComplex.next_nat_zero : TrOv.ComplexShape.next (.down ℕ) 0 = 0 :=
  ComplexShape.next_eq_self' _ _ fun _ h => Nat.noConfusion h
theorem TrOv.CochainComplex.prev_nat_zero : TrOv.ComplexShape.prev (.up ℕ) 0 = 0 :=
  ComplexShape.prev_eq_self' _ _ fun _ h => Nat.noConfusion h

theorem TrOv.Ordinal.sInf_empty :
    @sInf _ (TrOv.WellFoundedLT.conditionallyCompleteLinearOrderBot Ordinal.{u}).toInfSet ∅ = ⊥ :=
  dite_eq_right Set.not_nonempty_empty
theorem TrOv.Cardinal.sInf_empty :
    @sInf _ (TrOv.WellFoundedLT.conditionallyCompleteLinearOrderBot Cardinal.{u}).toInfSet ∅ = ⊥ :=
  dite_eq_right Set.not_nonempty_empty

section
open Polynomial Multiset
again Polynomial.roots_zero := fun {_} _ _ => @dite_eq_left _ (Classical.dec _) rfl _ _ _
again Polynomial.card_roots := fun {R} _ _ {p} hp0 => by
  let _ := Classical.decEq R
  exact (congrArg (fun s : Multiset R => (Multiset.card s : WithBot ℕ) ≤ degree p) (@dite_eq_right _ (Classical.dec _) hp0 _ _ _)).mpr
    (the_spec (fun s : Multiset R => (Multiset.card s : WithBot ℕ) ≤ degree p ∧ ∀ a, s.count a = rootMultiplicity a p)
      (exists_multiset_roots hp0) _).1
theorem TrOv.Polynomial.card_nthRoots {R : Type u} [CommRing R] [IsDomain R] (n : ℕ) (a : R) :
    Multiset.card (nthRoots n a) ≤ n := by
  classical exact
  (if hn : n = 0 then
    if h : (X : R[X]) ^ n - C a = 0 then by
      rw [nthRoots, h, _root_.Polynomial.roots_zero]; exact Nat.zero_le _
    else
      WithBot.coe_le_coe.1
        (le_trans (_root_.Polynomial.card_roots h)
          (by
            rw [hn, pow_zero, ← C_1, ← map_sub]
            exact degree_C_le))
  else by
    rw [← Nat.cast_le (α := WithBot ℕ)]
    rw [← degree_X_pow_sub_C (Nat.pos_of_ne_zero hn) a]
    exact _root_.Polynomial.card_roots (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) a))
end

section
open Cardinal Set Order Ordinal
open private Ordinal.mul_le_of_limit_aux from Mathlib.SetTheory.Ordinal.Arithmetic in
open Lean Meta Elab Term in
/-- Lean's proof, with `enum` folded again. -/
elab "enum_folded%" : term => do
  lambdaTelescope ((← getConstInfo ``Ordinal.mul_le_of_limit_aux).instantiateValueLevelParams! [.param `u] true) fun xs v => do
    let some e := v.find? fun e => e.isAppOfArity ``DFunLike.coe 6 && e.appFn!.appArg!.isAppOf ``Ordinal.enum | throwError "enum"
    let (a, b) := (← mkAppM ``Prod.snd #[e], ← mkAppM ``Prod.fst #[e])
    mkLambdaFVars xs <| v.replace fun x =>
      if x.isAppOfArity ``irrefl 5 then some (mkApp2 x.appFn!.appFn! e (mkApp2 x.appArg!.getAppFn a b)) else none

theorem TrOv.Ordinal.mul_le_of_limit_aux : ∀ {α β : Type u} {r s} [IsWellOrder α r] [IsWellOrder β s] {c}, IsSuccLimit (type s) →
    (∀ b' < type s, type r * b' ≤ c) → c < type r * type s → False := @(enum_folded%)

attribute [local instance] WellFoundedLT.toOrderBot _root_.WellFoundedLT.conditionallyCompleteLinearOrderBot in
theorem TrOv.IsClub.sInter {α : Type u} [LinearOrder α] [WellFoundedLT α] {s : Set (Set α)} (hα : cof α ≠ ℵ₀)
    (hsα : #s < cof α) (hs : ∀ x ∈ s, IsClub x) : IsClub (⋂₀ s) := by
  cases isEmpty_or_nonempty α; · simp
  obtain hα | hα := hα.lt_or_gt
  · exact .sInter_of_cof_le_one (cof_lt_aleph0_iff.1 hα) hs
  refine ⟨.sInter fun x hx ↦ (hs x hx).dirSupClosed, fun a ↦ ?_⟩
  choose f hf using fun x : s ↦ (hs _ x.2).isCofinal
  let g : ℕ → α := Nat.rec a fun _ IH ↦ sSup (.range (f · IH))
  have hg : BddAbove (.range g) := by
    refine .of_not_isCofinal fun hg ↦ (cof_le hg).not_gt (hα.trans_le' ?_)
    simpa using mk_range_le_lift (f := g)
  refine ⟨_, fun t ht ↦ ?_, le_csSup hg ⟨0, rfl⟩⟩
  apply (hs t ht).isLUB_mem (t := .range fun n ↦ f ⟨t, ht⟩ (g n)) _ (range_nonempty _)
  · refine ⟨?_, fun b hb ↦ csSup_le' ?_⟩ <;> rintro _ ⟨n, rfl⟩
    · apply (le_csSup (.of_not_isCofinal _) _).trans (le_csSup hg ⟨n + 1, rfl⟩)
      · exact fun hg' ↦ (cof_le hg').not_gt (mk_range_le.trans_lt hsα)
      · use ⟨t, ht⟩
    · exact (hf ⟨t, ht⟩ _).2.trans <| hb ⟨_, rfl⟩
  · rintro _ ⟨n, rfl⟩
    exact (hf ⟨t, ht⟩ _).1
end

open MeasureTheory Measure Set ENNReal in
again LinearMap.exists_map_addHaar_eq_smul_addHaar' := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ _ L μ ν _ _ _ h
  have : FiniteDimensional 𝕜 E := .of_locallyCompactSpace 𝕜
  have : ProperSpace F := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · have : Subsingleton F := Function.Surjective.subsingleton h
      infer_instance
    · have : ProperSpace 𝕜 := .of_locallyCompact_module 𝕜 E
      have : FiniteDimensional 𝕜 F := Module.Finite.of_surjective L h
      exact FiniteDimensional.proper 𝕜 F
  let S : Submodule 𝕜 E := LinearMap.ker L
  obtain ⟨T, hT⟩ : ∃ T : Submodule 𝕜 E, IsCompl S T := Submodule.exists_isCompl S
  let M : (S × T) ≃ₗ[𝕜] E := Submodule.prodEquivOfIsCompl S T hT
  have M_cont : Continuous M.symm := LinearMap.continuous_of_finiteDimensional _
  let P : S × T →ₗ[𝕜] T := LinearMap.snd 𝕜 S T
  have P_cont : Continuous P := LinearMap.continuous_of_finiteDimensional _
  have I : Function.Bijective (LinearMap.domRestrict L T) :=
    ⟨LinearMap.injective_domRestrict_iff.2 hT.disjoint.symm,
    (LinearMap.surjective_domRestrict_iff h).2 hT.symm.codisjoint⟩
  let L' : T ≃ₗ[𝕜] F := _root_.LinearEquiv.ofBijective (LinearMap.domRestrict L T) I
  have L'_cont : Continuous L' := LinearMap.continuous_of_finiteDimensional _
  have A : L = (L' : T →ₗ[𝕜] F).comp (P.comp (M.symm : E →ₗ[𝕜] (S × T))) := by
    ext x
    obtain ⟨y, z, hyz⟩ : ∃ (y : S) (z : T), M.symm x = (y, z) := ⟨(M.symm x).1, (M.symm x).2, rfl⟩
    have : x = M (y, z) := by
      rw [← hyz]; simp only [LinearEquiv.apply_symm_apply]
    simp [L', P, M, this]
  have I : μ.map L = ((μ.map M.symm).map P).map L' := by
    rw [Measure.map_map, Measure.map_map, A]
    · rfl
    · exact L'_cont.measurable.comp P_cont.measurable
    · exact M_cont.measurable
    · exact L'_cont.measurable
    · exact P_cont.measurable
  let μS : Measure S := addHaar
  let μT : Measure T := addHaar
  obtain ⟨c₀, c₀_pos, c₀_fin, h₀⟩ :
      ∃ c₀ : ℝ≥0∞, c₀ ≠ 0 ∧ c₀ ≠ ∞ ∧ μ.map M.symm = c₀ • μS.prod μT := by
    have : IsAddHaarMeasure (μ.map M.symm) :=
      M.toContinuousLinearEquiv.symm.isAddHaarMeasure_map μ
    refine ⟨addHaarScalarFactor (μ.map M.symm) (μS.prod μT), ?_, ENNReal.coe_ne_top,
      isAddLeftInvariant_eq_smul _ _⟩
    simpa only [ne_eq, ENNReal.coe_eq_zero] using
      (addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map M.symm) (μS.prod μT)).ne'
  have J : (μS.prod μT).map P = (μS univ) • μT := map_snd_prod
  obtain ⟨c₁, c₁_pos, c₁_fin, h₁⟩ : ∃ c₁ : ℝ≥0∞, c₁ ≠ 0 ∧ c₁ ≠ ∞ ∧ μT.map L' = c₁ • ν := by
    have : IsAddHaarMeasure (μT.map L') :=
      L'.toContinuousLinearEquiv.isAddHaarMeasure_map μT
    refine ⟨addHaarScalarFactor (μT.map L') ν, ?_, ENNReal.coe_ne_top,
      isAddLeftInvariant_eq_smul _ _⟩
    simpa only [ne_eq, ENNReal.coe_eq_zero] using
      (addHaarScalarFactor_pos_of_isAddHaarMeasure (μT.map L') ν).ne'
  refine ⟨c₀ * c₁, by simp [pos_iff_ne_zero, c₀_pos, c₁_pos],
    ENNReal.mul_lt_top c₀_fin.lt_top c₁_fin.lt_top, ?_⟩
  simp only [I, h₀, Measure.map_smul, J, smul_smul, h₁, P_cont.aemeasurable, L'_cont.aemeasurable]
  rw [mul_assoc, mul_comm _ c₁, ← mul_assoc]
