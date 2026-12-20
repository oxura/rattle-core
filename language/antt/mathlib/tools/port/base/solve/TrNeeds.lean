-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.NNReal.Defs
/-! What the adapter names, so that every dump has it. -/
theorem Solver.needs : True :=
  have := @NNRatCast.ofScientific_eq_ite.{0}; have := @NNRat.cast_divNat_of_ne_zero.{0}; have := @NNRat.cast_natCast.{0}; have := @Rat.intCast_natCast
  have := @Rat.mkRat_eq_div; have := @Rat.ofScientific_false_def; have := @Rat.ofScientific_true_def; have := @ite_eq_left.{1}; have := @ite_eq_right.{1}
  have := @PosMulReflectLT.{0}; have := @Real.instIsStrictOrderedRing; have := @NNReal.instSemifield; have := @Real.linearOrder; have := @Real.instField
  trivial
