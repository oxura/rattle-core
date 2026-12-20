-- Copyright (c) 2022 Yuma Mizuno. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Yuma Mizuno
-- Modified by Anthropic, 2026-12-13
import Mathlib.CategoryTheory.Bicategory.Free
/-! Mathlib's `liftHom₂`, changed: by the recursor. -/
open CategoryTheory Bicategory FreeBicategory
universe w₂ v₁ v₂ u₁ u₂

noncomputable def TrOv.CategoryTheory.FreeBicategory.liftHom₂ {B : Type u₁} [Quiver.{v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : Prefunctor B C)
    {a b : FreeBicategory B} {f g : a ⟶ b} (η : Hom₂ f g) : liftHom F f ⟶ liftHom F g :=
  η.rec (motive := fun {_ _ f g} _ => liftHom F f ⟶ liftHom F g)
    (fun f => 𝟙 (liftHom F f))
    (fun _ _ η θ => η ≫ θ)
    (fun f _ _ _ η => liftHom F f ◁ η)
    (fun h _ η => η ▷ liftHom F h)
    (fun f g h => (α_ (liftHom F f) (liftHom F g) (liftHom F h)).hom)
    (fun f g h => (α_ (liftHom F f) (liftHom F g) (liftHom F h)).inv)
    (fun f => (ρ_ (liftHom F f)).hom)
    (fun f => (ρ_ (liftHom F f)).inv)
    (fun f => (λ_ (liftHom F f)).hom)
    (fun f => (λ_ (liftHom F f)).inv)
