-- Copyright (c) 2022 Kim Morrison. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kim Morrison
-- Copyright (c) 2025 Jakob von Raumer. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jakob von Raumer
-- Copyright (c) 2026 Dagur Asgeirsson. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Dagur Asgeirsson
-- Modified by Anthropic, 2026-12-13
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Enriched.EnrichedCat
import Mathlib.CategoryTheory.Profunctor.Bicategory
/-! Three bicategories of Mathlib, changed: the categories of their morphisms are named. -/
open CategoryTheory MonoidalCategory
universe w v u

section
variable (C : Type u) [i : Category.{v} C] [MonoidalCategory C]

/-- The objects of `C` as the morphisms of the one object. -/
@[reducible] def CategoryTheory.MonoidalSingleObj.categoryStruct : CategoryStruct (MonoidalSingleObj C) where
  Hom _ _ := C
  id _ := 𝟙_ C
  comp X Y := tensorObj X Y

open MonoidalSingleObj

/-- `C` as the category of these morphisms. -/
@[reducible] def CategoryTheory.MonoidalSingleObj.homCategory (a b : MonoidalSingleObj C) : Category ((categoryStruct C).toQuiver.Hom a b) := i

variable {C} {a b : MonoidalSingleObj C} {X Y : @Quiver.Hom _ (categoryStruct C).toQuiver a b}

/-- A morphism of `C` as a 2-morphism. -/
@[reducible] def CategoryTheory.MonoidalSingleObj.ofHom (f : @Quiver.Hom C _ X Y) : @Quiver.Hom _ (homCategory C a b).toQuiver X Y := f

/-- A 2-morphism as a morphism of `C`. -/
@[reducible] def CategoryTheory.MonoidalSingleObj.toHom (f : @Quiver.Hom _ (homCategory C a b).toQuiver X Y) : @Quiver.Hom C _ X Y := f

/-- An isomorphism of `C` as a 2-isomorphism. -/
@[reducible] def CategoryTheory.MonoidalSingleObj.ofIso (e : @Iso C _ X Y) : @Iso _ (homCategory C a b) X Y :=
  @Iso.mk _ (homCategory C a b) X Y (ofHom e.hom) (ofHom e.inv) e.hom_inv_id e.inv_hom_id

@[reducible] def TrOv.CategoryTheory.instBicategoryMonoidalSingleObj (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Bicategory (MonoidalSingleObj C) where
  toCategoryStruct := categoryStruct C
  homCategory := MonoidalSingleObj.homCategory C
  whiskerLeft X _ _ f := ofHom (@whiskerLeft C _ _ X _ _ (toHom f))
  whiskerRight f Z := ofHom (@whiskerRight C _ _ _ _ (toHom f) Z)
  associator X Y Z := ofIso (@associator C _ _ X Y Z)
  leftUnitor X := ofIso (@leftUnitor C _ _ X)
  rightUnitor X := ofIso (@rightUnitor C _ _ X)
  whiskerLeft_id X Y := congrArg ofHom (MonoidalCategory.whiskerLeft_id (C := C) X Y)
  whiskerLeft_comp X _ _ _ f g := congrArg ofHom (MonoidalCategory.whiskerLeft_comp (C := C) X (toHom f) (toHom g))
  id_whiskerLeft f := congrArg ofHom (MonoidalCategory.id_whiskerLeft (C := C) (toHom f))
  comp_whiskerLeft X Y _ _ f := congrArg ofHom (tensor_whiskerLeft (C := C) X Y (toHom f))
  id_whiskerRight X Y := congrArg ofHom (MonoidalCategory.id_whiskerRight (C := C) X Y)
  comp_whiskerRight f g Z := congrArg ofHom (MonoidalCategory.comp_whiskerRight (C := C) (toHom f) (toHom g) Z)
  whiskerRight_id f := congrArg ofHom (MonoidalCategory.whiskerRight_id (C := C) (toHom f))
  whiskerRight_comp f Y Z := congrArg ofHom (whiskerRight_tensor (C := C) (toHom f) Y Z)
  whisker_assoc X _ _ f Z := congrArg ofHom (MonoidalCategory.whisker_assoc (C := C) X (toHom f) Z)
  whisker_exchange f g := congrArg (ofHom (C := C)) (MonoidalCategory.whisker_exchange (C := C) (toHom f) (toHom g))
  pentagon W X Y Z := congrArg (ofHom (C := C)) (MonoidalCategory.pentagon (C := C) W X Y Z)
  triangle X Y := congrArg (ofHom (C := C)) (MonoidalCategory.triangle (C := C) X Y)

open MonoidalSingleObj in
@[reducible] def TrOv.CategoryTheory.MonoidalSingleObj.instMonoidalEndMonoidalStarEndMonoidalStarFunctor (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (endMonoidalStarFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ C)
      μIso := fun X Y ↦ Iso.refl (tensorObj (C := C) X Y)
      μIso_hom_natural_left := fun {X Y : C} (f : X ⟶ Y) (Z : C) ↦ show f ▷ Z ≫ 𝟙 (Y ⊗ Z) = 𝟙 (X ⊗ Z) ≫ f ▷ Z by simp
      μIso_hom_natural_right := fun {X Y : C} (Z : C) (f : X ⟶ Y) ↦ show Z ◁ f ≫ 𝟙 (Z ⊗ Y) = 𝟙 (Z ⊗ X) ≫ Z ◁ f by simp
      associativity := fun (X Y Z : C) ↦ show 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _ by simp
      left_unitality := fun (X : C) ↦ show (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom by simp
      right_unitality := fun (X : C) ↦ show (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X).hom by simp }
end

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
open EnrichedCat in
@[reducible] def TrOv.CategoryTheory.EnrichedCat.bicategory {V : Type v} [Category.{w} V] [MonoidalCategory V] :
    Bicategory (EnrichedCat.{w, v, u} V) where
  Hom C D := EnrichedFunctor V C D
  id C := EnrichedFunctor.id V C
  comp F G := EnrichedFunctor.comp V F G
  homCategory _ _ := EnrichedFunctor.category
  whiskerLeft F G H := EnrichedCat.whiskerLeft F
  whiskerRight := EnrichedCat.whiskerRight
  associator := EnrichedCat.associator
  leftUnitor := EnrichedCat.leftUnitor
  rightUnitor := EnrichedCat.rightUnitor
  comp_whiskerRight := EnrichedCat.comp_whiskerRight
  whisker_exchange := EnrichedCat.whisker_exchange

open Profunctor in
@[reducible] noncomputable def TrOv.CategoryTheory.ProfCat.bicategory : Bicategory ProfCat.{u, u} where
  Hom X Y := Profunctor.{u} X Y
  id X := .id
  comp P Q := P.comp Q
  homCategory X Y := Functor.category (C := X) (D := Yᵒᵖ ⥤ Type u)
  whiskerLeft {_ _ _} P {_ _} f := P.whiskerLeft f
  whiskerRight f R := Profunctor.whiskerRight R f
  associator P Q R := P.associator Q R
  leftUnitor P := P.leftUnitor
  rightUnitor P := P.rightUnitor
