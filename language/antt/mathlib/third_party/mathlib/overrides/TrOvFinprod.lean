-- Copyright (c) 2020 Kexing Ying and Kevin Buzzard. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kexing Ying, Kevin Buzzard, Yury Kudryashov
-- Modified by Anthropic, 2026-12-13
import Mathlib.Algebra.BigOperators.Finprod
/-! A sum over the proofs of a proposition, by cases: Lean's proofs go through `PLift` at that proposition. -/
open scoped Classical

theorem TrOv.MonoidHom.map_finprod_Prop {M N : Type*} [CommMonoid M] [CommMonoid N] {p : Prop} (f : M →* N) (g : p → M) :
    f (∏ᶠ x, g x) = ∏ᶠ x, f (g x) := by
  rw [finprod_eq_dif, finprod_eq_dif, apply_dite f, f.map_one]

theorem TrOv.AddMonoidHom.map_finsum_Prop {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] {p : Prop} (f : M →+ N) (g : p → M) :
    f (∑ᶠ x, g x) = ∑ᶠ x, f (g x) := by
  rw [finsum_eq_dif, finsum_eq_dif, apply_dite f, f.map_zero]
