-- Copyright (c) 2016 Jeremy Avigad. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jeremy Avigad, Mario Carneiro, Kim Morrison, Markus Himmel
-- Modified by Anthropic, 2026-12-13
import Init
/-! `TrOv.X` replaces `X`. Lean's proof decides a conjunction by computing through `&&` at a stuck test, where std's `&&` doesn't convert with Lean's body. The proof is that of Init/Data/Int/DivMod/Lemmas.lean, changed. -/
set_option autoImplicit false
open Int

theorem TrOv.Int.sign_ediv (a b : Int) : sign (a / b) = if 0 ≤ a ∧ a < b.natAbs then 0 else sign a * sign b := by
  induction b using wlog_sign
  case inv => simp; split <;> simp [Int.mul_neg]
  case w b =>
    match b with
    | 0 => simp
    | b + 1 =>
      have : ((b + 1 : Nat) : Int).natAbs = b + 1 := by omega
      rw [this]
      match a with
      | 0 => simp
      | (a + 1 : Nat) =>
        norm_cast
        simp only [Nat.le_add_left, Nat.add_lt_add_iff_right, true_and, Int.natCast_add,
          cast_ofNat_Int, sign_natCast_add_one, Int.mul_one]
        split
        · rw [Nat.div_eq_of_lt (by omega)]
          simp
        · have := Nat.div_pos (a := a + 1) (b := b + 1) (by omega) (by omega)
          rw [sign_eq_one_of_pos (mod_cast this)]
      | negSucc a =>
        rw [ite_eq_right fun h => absurd h.1 (Int.not_le.2 (negSucc_lt_zero a))]
        exact (Int.mul_one _).symm
