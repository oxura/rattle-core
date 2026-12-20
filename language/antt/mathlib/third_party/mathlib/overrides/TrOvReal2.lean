-- Copyright (c) 2025 Yaël Dillies. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Yaël Dillies
-- Modified by Anthropic, 2026-12-13
import Mathlib.Probability.CondVar
/-! The one proof outside Basic/Real/Basic that names `Real.ofCauchy`: unification had unfolded the numeral 2. Copied from the imported file, changed. -/
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} {X : Ω → ℝ} {μ : Measure[m₀] Ω}

theorem TrOv.ProbabilityTheory.condVar_ae_eq_condExp_sq_sub_sq_condExp (hm : m ≤ m₀) [IsFiniteMeasure μ] (hX : MemLp X 2 μ) :
    Var[X; μ | m] =ᵐ[μ] μ[X ^ 2 | m] - μ[X | m] ^ 2 := by
  calc
    Var[X; μ | m]
    _ = μ[X ^ 2 - 2 * X * μ[X | m] + μ[X | m] ^ 2 | m] := by rw [condVar, sub_sq]
    _ =ᵐ[μ] μ[X ^ 2 | m] - 2 * μ[X | m] ^ 2 + μ[X | m] ^ 2 := by
      have aux₀ : Integrable (X ^ 2) μ := hX.integrable_sq
      have aux₁ : Integrable (2 * X * μ[X | m]) μ := by
        rw [mul_assoc]
        exact (memLp_one_iff_integrable.1 <| hX.mul (hX.condExp one_le_two)).const_mul 2
      have aux₂ : Integrable (μ[X | m] ^ 2) μ := (hX.condExp one_le_two).integrable_sq
      filter_upwards [condExp_add (m := m) (aux₀.sub aux₁) aux₂, condExp_sub (m := m) aux₀ aux₁,
        condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp aux₁
          ((hX.integrable one_le_two).const_mul 2), condExp_ofNat (m := m) 2 X]
        with ω hω₀ hω₁ hω₂ hω₃
      simp [hω₀, hω₁, hω₂, hω₃,
        condExp_of_stronglyMeasurable hm (stronglyMeasurable_condExp.pow _) aux₂]
      simp [mul_assoc, sq]
    _ = μ[X ^ 2 | m] - μ[X | m] ^ 2 := by ring
