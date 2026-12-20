-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Bridge
open Filter Topology Finset

/-! A control: the statements of src/Riemann.antt, written over Mathlib's reals, give back the hypotheses in Mathlib's terms. -/

namespace Conv
open Bridge

noncomputable def size (σ : ℝ) (k : ℕ) : ℝ := Real.exp (-σ * Real.log (k + 1))
noncomputable def angle (t : ℝ) (k : ℕ) : ℝ := t * Real.log (k + 1)

def SeriesRH : Prop := ∀ σ t : ℝ, 0 < σ → σ < 1 →
  Tendsto (fun M : ℕ => ∑ k ∈ range M, (-1 : ℝ) ^ k * (size σ k * Real.cos (angle t k))) atTop (𝓝 0) →
  Tendsto (fun M : ℕ => ∑ k ∈ range M, (-1 : ℝ) ^ k * (size σ k * Real.sin (angle t k))) atTop (𝓝 0) →
  σ = 1 / 2

def Cop (m n : ℕ) : Prop := ∀ d : ℕ, d ∣ m → d ∣ n → d = 1

structure DC (N : ℕ) where
  re : ℕ → ℝ
  im : ℕ → ℝ
  one : re 1 = 1 ∧ im 1 = 0
  re_mul : ∀ m n, re (m * n) = re m * re n - im m * im n
  im_mul : ∀ m n, im (m * n) = re m * im n + im m * re n
  periodic : ∀ n, re (n + N) = re n ∧ im (n + N) = im n
  off_units : ∀ n, ¬ Cop n N → re n = 0 ∧ im n = 0

def NonPrincipal {N : ℕ} (χ : DC N) : Prop := ∃ n, Cop n N ∧ ¬ (χ.re n = 1 ∧ χ.im n = 0)

def SeriesGRH : Prop := SeriesRH ∧ ∀ N : ℕ, 0 < N → ∀ χ : DC N, NonPrincipal χ → ∀ σ t : ℝ, 0 < σ → σ < 1 →
  Tendsto (fun M : ℕ => ∑ k ∈ range M, size σ k *
    (χ.re (k + 1) * Real.cos (angle t k) + χ.im (k + 1) * Real.sin (angle t k))) atTop (𝓝 0) →
  Tendsto (fun M : ℕ => ∑ k ∈ range M, size σ k *
    (χ.im (k + 1) * Real.cos (angle t k) - χ.re (k + 1) * Real.sin (angle t k))) atTop (𝓝 0) →
  σ = 1 / 2

theorem parts (f : ℕ → ℂ) (A B : ℕ → ℝ) (h : ∀ k, f k = (A k : ℂ) + (B k : ℂ) * Complex.I)
    (hf : Tendsto (fun M : ℕ => ∑ k ∈ range M, f k) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ => ∑ k ∈ range M, A k) atTop (𝓝 0) ∧
      Tendsto (fun M : ℕ => ∑ k ∈ range M, B k) atTop (𝓝 0) := by
  constructor
  · have h1 := (Complex.continuous_re.tendsto 0).comp hf
    rw [Complex.zero_re] at h1
    refine h1.congr fun M => ?_
    simp only [Function.comp, Complex.re_sum, h, re_point]
  · have h1 := (Complex.continuous_im.tendsto 0).comp hf
    rw [Complex.zero_im] at h1
    refine h1.congr fun M => ?_
    simp only [Function.comp, Complex.im_sum, h, im_point]

theorem split (σ t : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
      ((size σ k : ℝ) : ℂ) * (((Real.cos (angle t k) : ℝ) : ℂ) + -((Real.sin (angle t k) : ℝ) : ℂ) * Complex.I) := by
  rw [cpow_split, size, angle, neg_mul σ]

theorem zeta_strip (H : SeriesRH) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) :
    s.re = 1 / 2 := by
  have hne : s ≠ 1 := fun h => h1.ne (congrArg Complex.re h)
  have hT := tendsto_LFunction alt sum_alt h0
  rw [LFunction_alt hne, hz, mul_zero] at hT
  have hs : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
  have hp := parts _ (fun k => (-1 : ℝ) ^ k * (size s.re k * Real.cos (angle s.im k)))
    (fun k => -((-1 : ℝ) ^ k * (size s.re k * Real.sin (angle s.im k)))) (fun k => by
      have e := split s.re s.im k
      rw [← hs] at e
      rw [alt_succ, e]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      ring) hT
  refine H s.re s.im h0 h1 hp.1 ?_
  have h2 := hp.2.neg
  rw [neg_zero] at h2
  refine h2.congr fun M => ?_
  rw [Finset.sum_neg_distrib, neg_neg]

/-- The whole of Mathlib's form, with the regions off the strip. -/
theorem rh_conv (H : SeriesRH) : RiemannHypothesis := by
  intro s hz hnt hne
  by_cases h1 : 1 ≤ s.re
  · exact absurd hz (riemannZeta_ne_zero_of_one_le_re h1)
  by_cases h0 : 0 < s.re
  · exact zeta_strip H s h0 (not_le.mp h1) hz
  exfalso
  have h0' : s.re ≤ 0 := not_lt.mp h0
  have hw : 1 ≤ (1 - s).re := by simp; linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  have hw1 : 1 - s ≠ 1 := fun h => hs0 (by linear_combination -h)
  have hwn : ∀ n : ℕ, 1 - s ≠ -n := fun n h => by
    have := congrArg Complex.re h
    rw [Complex.neg_re, Complex.natCast_re] at this
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have fe := riemannZeta_one_sub hwn hw1
  rw [sub_sub_cancel, hz] at fe
  have hζ := riemannZeta_ne_zero_of_one_le_re hw
  have hΓ : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hwn
  have hp : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h, -⟩
    exact (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) h
  have hc : Complex.cos (Real.pi * (1 - s) / 2) = 0 := by
    by_contra hc
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hp) hΓ) hc) hζ) fe.symm
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk2 : s = -2 * (k : ℂ) := by
    have : (Real.pi : ℂ) * (s + 2 * k) = 0 := by linear_combination -2 * hk
    have h4 := (mul_eq_zero.mp this).resolve_left hπ
    linear_combination h4
  have hk0 : (0 : ℤ) ≤ k := by
    have h5 : s.re = -2 * (k : ℝ) := by rw [hk2]; simp
    have h6 : (0 : ℝ) ≤ k := by linarith
    exact_mod_cast h6
  have hk1 : k ≠ 0 := fun h => hs0 (by rw [hk2, h]; simp)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  exact hnt ⟨n, by rw [hk2, hn]; push_cast; ring⟩

theorem cop_iff (m n : ℕ) : Cop m n ↔ Nat.Coprime m n :=
  ⟨fun h => h _ (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n),
    fun h d a b => Nat.eq_one_of_dvd_coprimes h a b⟩

/-- Every Dirichlet character is such a record. -/
noncomputable def toDC {N : ℕ} (χ : DirichletCharacter ℂ N) : DC N where
  re n := (χ (n : ZMod N)).re
  im n := (χ (n : ZMod N)).im
  one := by simp
  re_mul m n := by rw [Nat.cast_mul, map_mul, Complex.mul_re]
  im_mul m n := by rw [Nat.cast_mul, map_mul, Complex.mul_im]
  periodic n := by simp
  off_units n h := by
    have hu : ¬ IsUnit (n : ZMod N) := fun hu =>
      h ((cop_iff n N).mpr ((ZMod.isUnit_iff_coprime n N).mp hu))
    rw [MulChar.map_nonunit χ hu]
    simp

theorem nonprincipal_of_ne {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (h : χ ≠ 1) :
    NonPrincipal (toDC χ) := by
  by_contra hn
  apply h
  rw [MulChar.eq_one_iff]
  intro a
  by_contra ha
  refine hn ⟨(a : ZMod N).val, (cop_iff _ _).mpr (ZMod.val_coe_unit_coprime a), fun h2 => ha ?_⟩
  have e1 : (χ (((a : ZMod N).val : ℕ) : ZMod N)).re = 1 := h2.1
  have e2 : (χ (((a : ZMod N).val : ℕ) : ZMod N)).im = 0 := h2.2
  rw [ZMod.natCast_zmod_val] at e1 e2
  exact Complex.ext e1 e2

theorem grh_conv (H : SeriesGRH) : MathlibGRH := by
  intro N _ χ s hz ⟨h0, h1⟩
  have hne : s ≠ 1 := fun h => h1.ne (congrArg Complex.re h)
  by_cases hχ : χ = 1
  · subst hχ
    have e := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hne
    have hz' : DirichletCharacter.LFunctionTrivChar N s = 0 := hz
    rw [hz'] at e
    refine zeta_strip H.1 s h0 h1 ((mul_eq_zero.mp e.symm).resolve_left ?_)
    refine Finset.prod_ne_zero_iff.mpr fun p hp h => ?_
    have hp1 : 1 < p := (Nat.prime_of_mem_primeFactors hp).one_lt
    have h2 := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re] at h2
    have h3 : (p : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp1) (by linarith)
    exact h3.ne h2.symm
  · have hT := tendsto_LFunction χ (MulChar.sum_eq_zero_of_ne_one hχ) h0
    have hz' : ZMod.LFunction χ s = 0 := hz
    rw [hz'] at hT
    have hs : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
    have hp := parts _
      (fun k => size s.re k * ((toDC χ).re (k + 1) * Real.cos (angle s.im k) + (toDC χ).im (k + 1) * Real.sin (angle s.im k)))
      (fun k => size s.re k * ((toDC χ).im (k + 1) * Real.cos (angle s.im k) - (toDC χ).re (k + 1) * Real.sin (angle s.im k)))
      (fun k => by
        have e := split s.re s.im k
        rw [← hs] at e
        rw [e, ← term_parts]
        congr 1
        exact (Complex.re_add_im _).symm) hT
    exact H.2 N (NeZero.pos N) (toDC χ) (nonprincipal_of_ne χ hχ) s.re s.im h0 h1 hp.1 hp.2

/-- And forward, so that the two are equivalent. -/
theorem grh_fwd (H : RiemannHypothesis) (G : MathlibGRH) : SeriesGRH := by
  refine ⟨fun σ t h0 h1 A B => ?_, fun N hN χ np σ t h0 h1 A B => ?_⟩
  · have := rh_real H σ t h0 h1 (by simpa only [size, angle, neg_mul] using A)
      (by simpa only [size, angle, neg_mul] using B)
    linarith
  · obtain ⟨n, c, hn⟩ := np
    have := grh_real G N hN.ne' χ.re χ.im χ.one.1 χ.one.2 χ.re_mul χ.im_mul (fun n => (χ.periodic n).1)
      (fun n => (χ.periodic n).2) (fun n h => χ.off_units n fun c => h ((cop_iff _ _).mp c))
      ⟨n, (cop_iff _ _).mp c, hn⟩ σ t h0 h1 (by simpa only [size, angle, neg_mul] using A)
      (by simpa only [size, angle, neg_mul] using B)
    linarith

/-- The form for L-functions alone gives the form for zeta in the strip. -/
theorem rh_of_grh_strip (G : MathlibGRH) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) :
    s.re = 1 / 2 :=
  G 1 1 s (by rw [DirichletCharacter.LFunction_modOne_eq]; exact hz) ⟨h0, h1⟩

end Conv
