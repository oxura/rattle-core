-- Copyright (c) 2025 Oliver Nash. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Oliver Nash
-- Modified by Anthropic, 2026-12-13
import Mathlib.LinearAlgebra.RootSystem.Finite.G2
import Batteries.Tactic.OpenPrivate
/-! A finite check in place of a search by cases. -/
open private RootPairing.EmbeddedG2.isOrthogonal_short_and_long_aux from Mathlib.LinearAlgebra.RootSystem.Finite.G2 in
theorem TrOv.RootPairing.EmbeddedG2.isOrthogonal_short_and_long_aux : type_of% @RootPairing.EmbeddedG2.isOrthogonal_short_and_long_aux := by
  intro a b c d e f a' b' c' d' e' f' S S_def ha hb hc hd he hf h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  let L : List (ℤ × ℤ) := [(0, 0), (1, 1), (-1, -1), (1, 2), (2, 1), (-1, -2), (-2, -1), (1, 3), (3, 1), (-1, -3), (-3, -1)]
  have mem : ∀ p, p ∈ S → p ∈ L := fun p hp ↦ by simpa only [S_def, L, Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false] using hp
  have key : ∀ p ∈ L, ∀ q ∈ L, (p.1 + 3 * q.1, p.2 + q.2) ∈ L → (2 * p.1 + 3 * q.1, 2 * p.2 + q.2) ∈ L →
      (p.1 + q.1, 3 * p.2 + q.2) ∈ L → (p.1 + 2 * q.1, 3 * p.2 + 2 * q.2) ∈ L → p.1 = 0 ∧ q.1 = 0 := by decide
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact key _ (mem _ ha) _ (mem _ hb) (mem _ hc) (mem _ hd) (mem _ he) (mem _ hf)
