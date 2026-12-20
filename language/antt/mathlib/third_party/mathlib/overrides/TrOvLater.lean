-- Copyright (c) 2021 David Wärn. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: David Wärn
-- Copyright (c) 2023 Dagur Asgeirsson. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Dagur Asgeirsson
-- Copyright (c) 2022 Yuma Mizuno. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Yuma Mizuno, Junyan Xu
-- Modified by Anthropic, 2026-12-13
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Bicategory.Coherence
/-! Generators as elements of the group itself, a small category taken as it is, and a naturality with no cast. Changed from Mathlib's definitions and proofs. -/
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
universe v u

set_option backward.isDefEq.respectTransparency.types false in
@[reducible] noncomputable def TrOv.IsFreeGroupoid.actionGroupoidIsFree {G A : Type u} [Group G] [IsFreeGroup G] [MulAction G A] :
    IsFreeGroupoid (ActionCategory G A) where
  quiverGenerators :=
    ⟨fun a b => { e : IsFreeGroup.Generators G // IsFreeGroup.of e • a.back = b.back }⟩
  of := fun (e : Subtype _) => ⟨@IsFreeGroup.of G _ _ e.1, e.property⟩
  unique_lift := by
    intro X _ f
    let f' : IsFreeGroup.Generators G → (A → X) ⋊[mulAutArrow] G := fun e =>
      ⟨fun b ↦ (@f (Functor.elementsMk _ () _) (Functor.elementsMk _ () b) ⟨e, smul_inv_smul _ b⟩),
        IsFreeGroup.of e⟩
    rcases IsFreeGroup.unique_lift f' with ⟨F', hF', uF'⟩
    refine ⟨uncurry F' ?_, ?_, ?_⟩
    · suffices SemidirectProduct.rightHom.comp F' = MonoidHom.id _ by
        exact DFunLike.ext_iff.mp this
      apply IsFreeGroup.ext_hom (fun x ↦ ?_)
      rw [MonoidHom.comp_apply, hF']
      rfl
    · intro a b e
      induction a with | mk a
      induction b with | mk b
      induction e with | mk e h
      change A at a b
      change IsFreeGroup.of e • a = b at h
      change (F' (@IsFreeGroup.of G _ _ e)).left _ = _
      rw [hF']
      cases inv_smul_eq_iff.mpr h.symm
      rfl
    · intro E hE
      have : curry E = F' := by
        apply uF'
        intro e
        ext
        · convert! hE _ _ _
          rfl
        · rfl
      apply Functor.hext
      · intro
        apply Unit.ext
      · refine ActionCategory.cases ?_
        intros
        simp only [← this, uncurry_map, curry_apply_left, coe_back, homOfPair_hom]
        rfl

@[reducible] noncomputable def TrOv.CategoryTheory.CountableCategory.instSmallCategoryHomAsType (α : Type u) [Category.{v} α] [CountableCategory α] :
    SmallCategory (CountableCategory.HomAsType α) :=
  ShrinkHoms.instCategory (CountableCategory.ObjAsType α)

namespace CategoryTheory.FreeBicategory
open Bicategory Category Quiver.Path
variable {B : Type u} [Quiver.{v} B]
attribute [local instance] homCategory'

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem _root_.TrOv.CategoryTheory.FreeBicategory.normalize_naturality {a b c : B} (p : Path a b) {f g : Hom b c} (η : f ⟶ g) :
    (preinclusion B).map ⟨p⟩ ◁ η ≫ (normalizeIso p g).hom =
      (normalizeIso p f).hom ≫
        (preinclusion B).map₂ (eqToHom (Discrete.ext (normalizeAux_congr p η))) := by
  have pm : ∀ {a b : B} (f g : Discrete (Path.{v} a b)) (η : f ⟶ g),
      (preinclusion B).map₂ η = eqToHom (congr_arg _ (Discrete.ext (Discrete.eq_of_hom η))) := preinclusion_map₂
  rw [pm]
  rcases η with ⟨η'⟩; clear η pm
  induction η' with
  | id => simp
  | vcomp η θ ihf ihg =>
    simp only [mk_vcomp, whiskerLeft_comp]
    slice_lhs 2 3 => rw [ihg]
    slice_lhs 1 2 => rw [ihf]
    simp
  | whisker_left _ _ ih =>
    dsimp
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, ih]
    simp
  | whisker_right h η' ih =>
    dsimp
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ih, comp_whiskerRight]
    have := dcongr_arg (fun x => (normalizeIso x h).hom) (normalizeAux_congr p (Quot.mk _ η'))
    dsimp at this; simp [this]
  | _ => simp
end CategoryTheory.FreeBicategory
