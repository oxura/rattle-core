-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import Mathlib.Basic.Complex.Basic
/-! The operations of ℂ as definitions, so that they stay shut and tactics read them. -/
open ComplexConjugate
namespace Complex
protected def add (z w : ℂ) : ℂ := ⟨z.re + w.re, z.im + w.im⟩
protected def neg (z : ℂ) : ℂ := ⟨-z.re, -z.im⟩
protected def sub (z w : ℂ) : ℂ := ⟨z.re - w.re, z.im - w.im⟩
protected def mul (z w : ℂ) : ℂ := mulAux z.re z.im w
protected noncomputable def inv (z : ℂ) : ℂ := conj z * ((normSq z)⁻¹ : ℝ)
end Complex
@[reducible] def TrOv.Complex.instAdd : Add ℂ := ⟨_root_.Complex.add⟩
@[reducible] def TrOv.Complex.instNeg : Neg ℂ := ⟨_root_.Complex.neg⟩
@[reducible] def TrOv.Complex.instSub : Sub ℂ := ⟨_root_.Complex.sub⟩
@[reducible] def TrOv.Complex.instMul : Mul ℂ := ⟨_root_.Complex.mul⟩
@[reducible] noncomputable def TrOv.Complex.instInv : Inv ℂ := ⟨_root_.Complex.inv⟩

