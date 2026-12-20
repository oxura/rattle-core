-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

prelude
import Init.Data.Int.Basic
/-! min and max on ℕ and ℤ as definitions, so that they stay shut and tactics read them. -/
protected def Nat.lesser (a b : Nat) : Nat := if a ≤ b then a else b
protected def Nat.greater (a b : Nat) : Nat := if a ≤ b then b else a
protected def Int.lesser (a b : Int) : Int := if a ≤ b then a else b
protected def Int.greater (a b : Int) : Int := if a ≤ b then b else a
@[reducible] def TrOv.instMinNat : Min Nat := ⟨Nat.lesser⟩
@[reducible] def TrOv.Nat.instMax : Max Nat := ⟨_root_.Nat.greater⟩
@[reducible] def TrOv.Int.instMin : Min Int := ⟨_root_.Int.lesser⟩
@[reducible] def TrOv.Int.instMax : Max Int := ⟨_root_.Int.greater⟩
