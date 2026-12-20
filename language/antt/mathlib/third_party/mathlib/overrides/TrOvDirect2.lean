-- Copyright (c) 2021 Andrew Yang. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Andrew Yang
-- Copyright (c) 2018 Kim Morrison. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kim Morrison, Markus Himmel
-- Copyright (c) 2017 Kim Morrison. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Stephen Morgan, Kim Morrison, Floris van Doorn
-- Copyright (c) 2021 Adam Topaz. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Adam Topaz, Joël Riou
-- Modified by Anthropic, 2026-12-13
import Mathlib.CategoryTheory.Limits.Bicones
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
/-! Functors and cones that go by cases, and the discrete category, with no cast. Changed from Mathlib's definitions. -/
open CategoryTheory Limits Opposite
universe v₁ u₁

def TrOv.CategoryTheory.biconeMk (J : Type v₁) [SmallCategory J] {C : Type u₁} [Category.{v₁} C] {F : J ⥤ C} (c₁ c₂ : Cone F) :
    Bicone J ⥤ C where
  obj X := Bicone.casesOn X c₁.pt c₂.pt fun j => F.obj j
  map f := BiconeHom.casesOn
    (motive := fun X Y _ => (Bicone.casesOn X c₁.pt c₂.pt fun j => F.obj j : C) ⟶ (Bicone.casesOn Y c₁.pt c₂.pt fun j => F.obj j : C))
    f (𝟙 c₁.pt) (𝟙 c₂.pt) c₁.π.app c₂.π.app F.map
  map_id X := Bicone.casesOn X rfl rfl F.map_id
  map_comp f g := by
    rcases f with (_ | _ | _ | _ | _)
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · cases g
      exact (Category.id_comp _).symm.trans (c₁.π.naturality _)
    · cases g
      exact (Category.id_comp _).symm.trans (c₂.π.naturality _)
    · cases g
      apply F.map_comp

theorem TrOv.CategoryTheory.biconeMk_map : type_of% @_root_.CategoryTheory.biconeMk_map.{v₁, u₁} := by
  intro J _ C _ F c₁ c₂ X Y f
  cases f <;> rfl

theorem TrOv.CategoryTheory.biconeCategoryStruct_comp : type_of% @_root_.CategoryTheory.biconeCategoryStruct_comp.{v₁, u₁} := by
  intro J _ X Y Z f g
  cases f <;> cases g <;> rfl

open WalkingParallelPair WalkingParallelPairHom in
def TrOv.CategoryTheory.Limits.walkingParallelPairOp : WalkingParallelPair ⥤ WalkingParallelPairᵒᵖ where
  obj x := op (x.casesOn one zero)
  map f := WalkingParallelPairHom.casesOn
    (motive := fun X Y _ => op (X.casesOn one zero : WalkingParallelPair) ⟶ op (Y.casesOn one zero))
    f (Quiver.Hom.op left) (Quiver.Hom.op right) fun _ => Quiver.Hom.op (WalkingParallelPairHom.id _)
  map_id _ := rfl
  map_comp := by rintro _ _ _ (_ | _ | _) g <;> cases g <;> rfl

@[reducible] def TrOv.CategoryTheory.discreteCategory (α : Type u₁) : SmallCategory (Discrete α) where
  Hom X Y := Discrete.Hom X.as Y.as
  id _ := ⟨rfl⟩
  comp g f := ⟨g.eq.trans f.eq⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

open WalkingParallelPair in
def TrOv.CategoryTheory.Limits.Fork.ofι {C : Type u₁} {X Y : C} [Category.{v₁} C] {f g : X ⟶ Y} {P : C} (ι : P ⟶ X) (w : ι ≫ f = ι ≫ g) :
    Fork f g where
  pt := P
  π := { app := fun j => j.casesOn (motive := fun j => P ⟶ (parallelPair f g).obj j) ι (ι ≫ f)
         naturality := fun _ _ k => k.casesOn (Category.id_comp _) ((Category.id_comp _).trans w)
           fun j => (Category.id_comp _).trans (by rw [show WalkingParallelPairHom.id j = 𝟙 j from rfl, (parallelPair f g).map_id, Category.comp_id]) }

theorem TrOv.CategoryTheory.Limits.Fork.ofι_π_app : type_of% @_root_.CategoryTheory.Limits.Fork.ofι_π_app.{v₁, u₁} := by
  intro C X Y _ f g P ι w j
  cases j <;> rfl

open WalkingParallelPair in
def TrOv.CategoryTheory.Limits.Cofork.ofπ {C : Type u₁} {X Y : C} [Category.{v₁} C] {f g : Y ⟶ X} {P : C} (π : X ⟶ P) (w : f ≫ π = g ≫ π) :
    Cofork f g where
  pt := P
  ι := { app := fun j => j.casesOn (motive := fun j => (parallelPair f g).obj j ⟶ P) (f ≫ π) π
         naturality := fun _ _ k => k.casesOn (Category.comp_id _).symm (w.symm.trans (Category.comp_id _).symm)
           fun j => .trans (by rw [show WalkingParallelPairHom.id j = 𝟙 j from rfl, (parallelPair f g).map_id, Category.id_comp]) (Category.comp_id _).symm }

theorem TrOv.CategoryTheory.Limits.Cofork.ofπ_ι_app : type_of% @_root_.CategoryTheory.Limits.Cofork.ofπ_ι_app.{v₁, u₁} := by
  intro C X Y _ f g P π w j
  cases j <;> rfl

theorem TrOv.CategoryTheory.Limits.Fork.«ofι.eq_1» : type_of% @_root_.CategoryTheory.Limits.Fork.ofι.eq_1.{v₁, u₁} := by
  intro C X Y _ f g P ι w
  exact congrArg (Cone.mk P) (NatTrans.ext (x := (_root_.CategoryTheory.Limits.Fork.ofι ι w).π) (funext fun j => Fork.ofι_π_app ι w j))

theorem TrOv.CategoryTheory.Limits.Cofork.«ofπ.eq_1» : type_of% @_root_.CategoryTheory.Limits.Cofork.ofπ.eq_1.{v₁, u₁} := by
  intro C X Y _ f g P π w
  exact congrArg (Cocone.mk P) (NatTrans.ext (x := (_root_.CategoryTheory.Limits.Cofork.ofπ π w).ι) (funext fun j => Cofork.ofπ_ι_app π w j))

theorem TrOv.CategoryTheory.Limits.MulticospanIndex.multiforkEquivPiFork_functor_obj_π_app.{a, b, c, d} :
    type_of% @_root_.CategoryTheory.Limits.MulticospanIndex.multiforkEquivPiFork_functor_obj_π_app.{a, b, c, d} := by
  intro C _ J I _ _ K j
  cases j
  · rfl
  · exact (I.multiforkEquivPiFork.functor.obj K).condition

theorem TrOv.CategoryTheory.Limits.MultispanIndex.multicoforkEquivSigmaCofork_functor_obj_ι_app.{a, b, c, d} :
    type_of% @_root_.CategoryTheory.Limits.MultispanIndex.multicoforkEquivSigmaCofork_functor_obj_ι_app.{a, b, c, d} := by
  intro C _ J I _ _ K j
  cases j
  · exact (I.multicoforkEquivSigmaCofork.functor.obj K).condition
  · rfl
