-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Main
import Bridge

/-! The proof is Levent Alpöge's, with Claude. This file joins it to the bridge. -/

universe u

theorem Final.characters : Bridge.MathlibGRH :=
  fun q _ ψ z zero strip => LFunction_eq_zero_re q ψ z strip.1 strip.2 zero

theorem Final.grh : type_of% (@Bridge.model.{u} riemannHypothesis Final.characters) :=
  @Bridge.model.{u} riemannHypothesis Final.characters
