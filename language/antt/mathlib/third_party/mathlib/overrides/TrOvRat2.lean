-- Copyright (c) 2019 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro
-- Modified by Anthropic, 2026-12-13
import Mathlib.Algebra.Ring.Rat
/-! Mathlib's ring of rationals, changed: it casts a natural number as Lean's core does. -/

@[instance_reducible] def TrOv.Rat.commRing : CommRing ℚ where
  __ := Rat.addCommGroup
  __ := Rat.commMonoid
  zero_mul := Rat.zero_mul
  mul_zero := Rat.mul_zero
  left_distrib := Rat.mul_add
  right_distrib := Rat.add_mul
  intCast := fun n => n
  natCast n := @Nat.cast ℚ Rat.instNatCast n
  natCast_zero := rfl
  natCast_succ n := Rat.natCast_add n 1
  intCast_ofNat := Rat.intCast_natCast
  intCast_negSucc n := Rat.intCast_neg (n + 1 : ℕ)
