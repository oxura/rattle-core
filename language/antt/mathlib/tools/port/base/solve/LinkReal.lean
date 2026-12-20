-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import Mathlib
open Filter Topology

/-! Mathlib's functions on ℝ, each as the only one with a short list of properties. Link.Real gives the functions of antt's
library `reals` and their facts, so the two are equal. The facts are stated over bare operations that `Ops` says are Mathlib's. -/

namespace RealLink

theorem hasDerivAt_of_sq (f : ℝ → ℝ) (a : ℝ)
    (hb : ∀ h : ℝ, |h| ≤ 1 / 2 → |f h - f 0 - h * a| ≤ 2 * (h * h)) : HasDerivAt f a 0 := by
  refine HasDerivAt.of_isLittleO ?_
  have h2 : (fun h : ℝ => h ^ 2) =o[𝓝 0] fun h : ℝ => h := Asymptotics.isLittleO_pow_id Nat.one_lt_two
  have h3 : (fun h : ℝ => h ^ 2) =o[𝓝 0] fun h : ℝ => h - 0 :=
    h2.congr_right (fun h => (sub_zero h).symm)
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 2 ?_) h3
  have hp : (0 : ℝ) < 1 / 2 := one_half_pos
  refine (Metric.eventually_nhds_iff.2 ⟨1 / 2, hp, fun h hh => ?_⟩)
  rw [Real.dist_eq, sub_zero] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, smul_eq_mul, abs_of_nonneg (sq_nonneg h), pow_two]
  exact hb h hh.le

theorem hasDerivAt_shift {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f a 0) (x : ℝ) :
    HasDerivAt (fun y => f (y - x)) a x :=
  HasDerivAt.comp_sub_const x x (by rw [sub_self]; exact hd)

theorem const_of_hasDerivAt {g : ℝ → ℝ} (hg : ∀ x, HasDerivAt g 0 x) (x : ℝ) : g x = g 0 :=
  is_const_of_deriv_eq_zero (fun y => (hg y).differentiableAt) (fun y => (hg y).deriv) x 0

theorem exp_zero' (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x) :
    e 0 = 1 := by
  have h1 := hadd 0 0
  have h2 := hlow 0
  rw [add_zero] at h1 h2
  have h3 : e 0 ≠ 0 := (lt_of_lt_of_le one_pos h2).ne'
  exact (mul_left_cancel₀ h3 ((mul_one _).trans h1)).symm

theorem exp_upper (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x)
    (h : ℝ) (h1 : -(1 / 2) ≤ h) (h2 : h ≤ 1 / 2) : e h ≤ 1 + h + 2 * (h * h) := by
  have a1 : e h * e (-h) = 1 := by rw [← hadd, add_neg_cancel, exp_zero' e hadd hlow]
  have a2 : 0 ≤ e h := le_trans (by linarith) (hlow h)
  have a3 : e h * (1 + -h) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (hlow (-h)) a2) a1.le
  have a4 : 0 ≤ (h * h) * (1 - 2 * h) := mul_nonneg (mul_self_nonneg h) (by linarith)
  have a5 : (1 + h + 2 * (h * h)) * (1 + -h) = 1 + (h * h) * (1 - 2 * h) := by ring
  have a6 : 0 < 1 + -h := by linarith
  exact le_of_mul_le_mul_right (le_trans a3 (le_trans (le_add_of_nonneg_right a4) a5.ge)) a6

theorem exp_deriv_zero (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x) :
    HasDerivAt e 1 0 := by
  refine hasDerivAt_of_sq e 1 (fun h hh => ?_)
  have b1 := exp_upper e hadd hlow h (abs_le.1 hh).1 (abs_le.1 hh).2
  have b2 := hlow h
  have b3 : 0 ≤ e h - 1 - h := by linarith
  rw [exp_zero' e hadd hlow, mul_one, abs_of_nonneg b3]
  linarith

theorem exp_deriv (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x)
    (x : ℝ) : HasDerivAt e (e x) x := by
  have h1 := (hasDerivAt_shift (exp_deriv_zero e hadd hlow) x).const_mul (e x)
  have h2 : (fun y => e x * e (y - x)) = e := funext fun y => by rw [← hadd, add_sub_cancel]
  rw [h2, mul_one] at h1
  exact h1

theorem eq_exp (e : ℝ → ℝ) (hadd : ∀ x y, e (x + y) = e x * e y) (hlow : ∀ x, 1 + x ≤ e x)
    (x : ℝ) : e x = Real.exp x := by
  have h1 : ∀ y, HasDerivAt (fun y => e y * Real.exp (-y)) 0 y := fun y => by
    have h := (exp_deriv e hadd hlow y).fun_mul (hasDerivAt_neg y).exp
    have h0 : e y * Real.exp (-y) + e y * (Real.exp (-y) * -1) = 0 := by ring
    rw [h0] at h
    exact h
  have h2 : e x * Real.exp (-x) = e 0 * Real.exp (-0) := const_of_hasDerivAt h1 x
  rw [exp_zero' e hadd hlow, neg_zero, Real.exp_zero, mul_one, Real.exp_neg] at h2
  exact (mul_inv_eq_one₀ (Real.exp_ne_zero x)).1 h2

/-- The laws of a cosine and a sine on the reals. -/
structure Trig (c s : ℝ → ℝ) : Prop where
  sin_add : ∀ x y, s (x + y) = s x * c y + c x * s y
  cos_add : ∀ x y, c (x + y) = c x * c y + -(s x * s y)
  pyth : ∀ x, s x * s x + c x * c x = 1
  near : ∀ x m, -m ≤ x → x ≤ m → m + m ≤ 1 → -(m * m) ≤ s x + -x ∧ s x + -x ≤ m * m

theorem Trig.near_abs {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) (hx : |x| ≤ 1 / 2) :
    |s x - x| ≤ x * x := by
  have h := T.near x |x| (neg_abs_le x) (le_abs_self x) (by linarith)
  rw [abs_mul_abs_self, ← sub_eq_add_neg] at h
  exact abs_le.2 h

theorem Trig.sin_zero {c s : ℝ → ℝ} (T : Trig c s) : s 0 = 0 := by
  have h := T.near_abs 0 (by rw [abs_zero]; exact one_half_pos.le)
  rw [sub_zero, mul_zero] at h
  exact abs_nonpos_iff.1 h

theorem Trig.cos_zero {c s : ℝ → ℝ} (T : Trig c s) : c 0 = 1 := by
  have h1 := T.cos_add 0 0
  have h2 := T.pyth 0
  rw [T.sin_zero, mul_zero] at h1 h2
  rw [add_zero, neg_zero, add_zero] at h1
  rw [zero_add] at h2
  exact h1.trans h2

theorem Trig.sin_deriv_zero {c s : ℝ → ℝ} (T : Trig c s) : HasDerivAt s 1 0 := by
  refine hasDerivAt_of_sq s 1 (fun h hh => ?_)
  rw [T.sin_zero, sub_zero, mul_one]
  have h1 := T.near_abs h hh
  have h2 := mul_self_nonneg h
  linarith

theorem Trig.abs_sin_le {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) (hx : |x| ≤ 1 / 2) :
    |s x| ≤ |x + x| := by
  have h1 := T.near_abs x hx
  have h2 : |s x| - |x| ≤ |s x - x| := abs_sub_abs_le_abs_sub _ _
  have h3 : |x| * |x| ≤ |x| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg x)
  rw [abs_mul_abs_self, mul_one] at h3
  rw [← two_mul, abs_mul, abs_two]
  linarith

theorem Trig.cos_deriv_zero {c s : ℝ → ℝ} (T : Trig c s) : HasDerivAt c 0 0 := by
  refine hasDerivAt_of_sq c 0 (fun h hh => ?_)
  have h0 : |h / 2| ≤ 1 / 2 := by
    have := abs_le.1 hh
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h1 := abs_le_iff_mul_self_le.1 (T.abs_sin_le (h / 2) h0)
  have h2 := T.cos_add (h / 2) (h / 2)
  have h3 := T.pyth (h / 2)
  have h4 := mul_self_nonneg (s (h / 2))
  rw [add_halves] at h1 h2
  rw [T.cos_zero, mul_zero, sub_zero]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem Trig.sin_deriv {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) : HasDerivAt s (c x) x := by
  have h1 := ((hasDerivAt_shift T.cos_deriv_zero x).const_mul (s x)).fun_add
    ((hasDerivAt_shift T.sin_deriv_zero x).const_mul (c x))
  have h2 : (fun y => s x * c (y - x) + c x * s (y - x)) = s :=
    funext fun y => by rw [← T.sin_add, add_sub_cancel]
  rw [h2, mul_zero, mul_one, zero_add] at h1
  exact h1

theorem Trig.cos_deriv {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) : HasDerivAt c (-s x) x := by
  have h1 := ((hasDerivAt_shift T.cos_deriv_zero x).const_mul (c x)).fun_add
    ((hasDerivAt_shift T.sin_deriv_zero x).const_mul (s x)).fun_neg
  have h2 : (fun y => c x * c (y - x) + -(s x * s (y - x))) = c :=
    funext fun y => by rw [← T.cos_add, add_sub_cancel]
  rw [h2, mul_zero, mul_one, zero_add] at h1
  exact h1

theorem Trig.eq_cos_sin {c s : ℝ → ℝ} (T : Trig c s) (x : ℝ) :
    c x = Real.cos x ∧ s x = Real.sin x := by
  have h1 : ∀ y, HasDerivAt (fun y => (c y - Real.cos y) * (c y - Real.cos y)
      + (s y - Real.sin y) * (s y - Real.sin y)) 0 y := fun y => by
    have hc := (T.cos_deriv y).fun_sub (Real.hasDerivAt_cos y)
    have hs := (T.sin_deriv y).fun_sub (Real.hasDerivAt_sin y)
    have h := (hc.fun_mul hc).fun_add (hs.fun_mul hs)
    have h0 : ∀ u v w z : ℝ, (-w - -z) * (u - v) + (u - v) * (-w - -z)
      + ((u - v) * (w - z) + (w - z) * (u - v)) = 0 := fun u v w z => by ring
    rw [h0] at h
    exact h
  have h2 : (c x - Real.cos x) * (c x - Real.cos x) + (s x - Real.sin x) * (s x - Real.sin x)
      = (c 0 - Real.cos 0) * (c 0 - Real.cos 0) + (s 0 - Real.sin 0) * (s 0 - Real.sin 0) :=
    const_of_hasDerivAt h1 x
  rw [T.cos_zero, T.sin_zero, Real.cos_zero, Real.sin_zero, sub_self, sub_self, mul_zero, add_zero] at h2
  have h3 := mul_self_add_mul_self_eq_zero.1 h2
  exact ⟨sub_eq_zero.1 h3.1, sub_eq_zero.1 h3.2⟩


/-! ### Over bare operations -/

/-- These are Mathlib's operations on ℝ. -/
structure Ops (zero one : ℝ) (add mul : ℝ → ℝ → ℝ) (neg : ℝ → ℝ) (lt le : ℝ → ℝ → Prop) : Prop where
  zero_eq : (0 : ℝ) = zero
  one_eq : (1 : ℝ) = one
  add_eq : (fun x y : ℝ => x + y) = add
  mul_eq : (fun x y : ℝ => x * y) = mul
  neg_eq : (fun x : ℝ => -x) = neg
  lt_eq : (fun x y : ℝ => x < y) = lt
  le_eq : (fun x y : ℝ => x ≤ y) = le

variable {zero one : ℝ} {add mul : ℝ → ℝ → ℝ} {neg : ℝ → ℝ} {lt le : ℝ → ℝ → Prop}

theorem ops (add_eq : (fun x y : ℝ => x + y) = add) (mul_eq : (fun x y : ℝ => x * y) = mul) (neg_eq : (fun x : ℝ => -x) = neg)
    (lt_eq : (fun x y : ℝ => x < y) = lt) (le_eq : (fun x y : ℝ => x ≤ y) = le)
    (add_zero : ∀ x, add x zero = x) (mul_one : ∀ x, mul x one = x) : Ops zero one add mul neg lt le := by
  subst add_eq mul_eq
  exact ⟨(add_zero 0).symm.trans (zero_add zero), (mul_one 1).symm.trans (one_mul one), rfl, rfl, neg_eq, lt_eq, le_eq⟩

theorem zero_eq (O : Ops zero one add mul neg lt le) : (0 : ℝ) = zero := O.zero_eq
theorem one_eq (O : Ops zero one add mul neg lt le) : (1 : ℝ) = one := O.one_eq

theorem sub_eq (O : Ops zero one add mul neg lt le) (x y : ℝ) : x - y = add x (neg y) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  exact sub_eq_add_neg x y

theorem inv_eq (O : Ops zero one add mul neg lt le) (i : ℝ → ℝ)
    (mul_inv : ∀ x, ¬ x = zero → mul x (i x) = one) (inv_zero : i zero = zero) (x : ℝ) : x⁻¹ = i x := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  by_cases h : x = 0
  · rw [h, inv_zero, _root_.inv_zero]
  · exact (eq_inv_of_mul_eq_one_right (mul_inv x h)).symm

theorem max_eq (O : Ops zero one add mul neg lt le) (m : ℝ → ℝ → ℝ)
    (h : ∀ x y z, le (m x y) z ↔ le x z ∧ le y z) (x y : ℝ) : max x y = m x y := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  exact le_antisymm (max_le_iff.2 ((h x y _).1 le_rfl)) ((h x y _).2 (max_le_iff.1 le_rfl))

theorem min_eq (O : Ops zero one add mul neg lt le) (m : ℝ → ℝ → ℝ)
    (h : ∀ x y z, le z (m x y) ↔ le z x ∧ le z y) (x y : ℝ) : min x y = m x y := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  exact le_antisymm ((h x y _).2 (le_min_iff.1 le_rfl)) (le_min_iff.2 ((h x y _).1 le_rfl))

theorem abs_eq (O : Ops zero one add mul neg lt le) (m : ℝ → ℝ → ℝ)
    (h : ∀ x y z, le (m x y) z ↔ le x z ∧ le y z) (x : ℝ) : |x| = m x (neg x) := by
  have e := max_eq O m h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  exact abs_eq_max_neg.trans (e x (-x))

theorem natCast_eq (O : Ops zero one add mul neg lt le) (w : ℕ → ℝ) (h0 : w Nat.zero = zero)
    (hs : ∀ n, w (Nat.succ n) = add (w n) one) (n : ℕ) : (n : ℝ) = w n := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  induction n with
  | zero => exact Nat.cast_zero.trans h0.symm
  | succ n ih => exact (Nat.cast_succ n).trans ((congrArg (· + 1) ih).trans (hs n).symm)

theorem intCast_eq (O : Ops zero one add mul neg lt le) (w : ℕ → ℝ) (hw : ∀ n : ℕ, (n : ℝ) = w n) (z : ℤ) :
    (z : ℝ) = add (w z.toNat) (neg (w (-z).toNat)) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  show (z : ℝ) = w z.toNat + -w (-z).toNat
  rw [← hw, ← hw, ← sub_eq_add_neg, ← Int.cast_natCast z.toNat, ← Int.cast_natCast (-z).toNat, ← Int.cast_sub, Int.toNat_sub_toNat_neg]

theorem ratCast_eq (O : Ops zero one add mul neg lt le) (r : ℚ → ℝ) (o : ℚ) (ho : ∀ q, q * o = q) (h1 : r o = one)
    (ha : ∀ p q, r (p + q) = add (r p) (r q)) (hm : ∀ p q, r (p * q) = mul (r p) (r q)) (q : ℚ) : (q : ℝ) = r q := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  obtain rfl : o = 1 := (one_mul o).symm.trans (ho 1)
  exact (eq_ratCast (RingHom.mk' ⟨⟨r, h1⟩, hm⟩ ha) q).symm

theorem pow_eq (O : Ops zero one add mul neg lt le) (p : ℝ → ℕ → ℝ) (h0 : ∀ x, p x Nat.zero = one)
    (hs : ∀ x n, p x (Nat.succ n) = mul x (p x n)) (x : ℝ) (n : ℕ) : x ^ n = p x n := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  induction n with
  | zero => exact (pow_zero x).trans (h0 x).symm
  | succ n ih => exact (pow_succ' x n).trans ((congrArg (x * ·) ih).trans (hs x n).symm)

theorem sum_eq (O : Ops zero one add mul neg lt le) (f A : ℕ → ℝ) (h0 : A Nat.zero = zero)
    (hs : ∀ k, A (Nat.succ k) = add (A k) (f k)) (n : ℕ) : ∑ k ∈ Finset.range n, f k = A n := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  induction n with
  | zero => exact (Finset.sum_range_zero f).trans h0.symm
  | succ n ih => exact (Finset.sum_range_succ f n).trans ((congrArg (· + f n) ih).trans (hs n).symm)

theorem sSup_eq (O : Ops zero one add mul neg lt le) (S : Set ℝ) (m : ℝ) (some : ∃ x, x ∈ S)
    (above : ∀ x, x ∈ S → le x m) (least : ∀ c, (∀ x, x ∈ S → le x c) → le m c) : sSup S = m := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  exact IsLUB.csSup_eq ⟨above, least⟩ some

theorem isLUB_iff (O : Ops zero one add mul neg lt le) (S : Set ℝ) (m : ℝ) :
    IsLUB S m ↔ (∀ x, x ∈ S → le x m) ∧ ∀ c, (∀ x, x ∈ S → le x c) → le m c := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem floor_eq (O : Ops zero one add mul neg lt le) (w : ℕ → ℝ) (hw : ∀ n : ℕ, (n : ℝ) = w n) (x : ℝ) (n : ℕ)
    (h : le (w n) x) (k : lt x (w (Nat.succ n))) : ⌊x⌋₊ = n := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  rw [← hw] at h k
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans h)).2 ⟨h, k.trans_eq (Nat.cast_succ n)⟩

theorem tendsto_iff (O : Ops zero one add mul neg lt le) (plus : ℕ → ℕ → ℕ) (plus_zero : ∀ m, plus m Nat.zero = m)
    (plus_succ : ∀ m n, plus m (Nat.succ n) = Nat.succ (plus m n)) (s : ℕ → ℝ) (y : ℝ) :
    Tendsto s atTop (𝓝 y) ↔ ∀ e, lt zero e → ∃ M, ∀ n,
      le (neg e) (add (s (plus M n)) (neg y)) ∧ le (add (s (plus M n)) (neg y)) e := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  have hp : ∀ m n, plus m n = m + n := fun m n => by
    induction n with
    | zero => exact plus_zero m
    | succ n ih => exact (plus_succ m n).trans (congrArg Nat.succ ih)
  refine Metric.tendsto_atTop.trans ⟨fun h e he => ?_, fun h e he => ?_⟩
  · obtain ⟨M, hM⟩ := h e he
    refine ⟨M, fun n => ?_⟩
    have k := hM (M + n) (Nat.le_add_right M n)
    rw [Real.dist_eq, sub_eq_add_neg, ← hp] at k
    exact abs_le.1 k.le
  · obtain ⟨M, hM⟩ := h (e / 2) (half_pos he)
    refine ⟨M, fun n hn => ?_⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
    rw [Real.dist_eq, sub_eq_add_neg, hd, ← hp]
    exact lt_of_le_of_lt (abs_le.2 (hM d)) (half_lt_self he)

theorem exp_eq (O : Ops zero one add mul neg lt le) (e : ℝ → ℝ)
    (exp_add : ∀ x y, e (add x y) = mul (e x) (e y)) (lower : ∀ x, le (add one x) (e x)) (x : ℝ) :
    Real.exp x = e x := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  exact (eq_exp e exp_add lower x).symm

theorem cos_sin_eq (O : Ops zero one add mul neg lt le) (c s : ℝ → ℝ)
    (sin_add : ∀ x y, s (add x y) = add (mul (s x) (c y)) (mul (c x) (s y)))
    (cos_add : ∀ x y, c (add x y) = add (mul (c x) (c y)) (neg (mul (s x) (s y))))
    (pythagoras : ∀ x, add (mul (s x) (s x)) (mul (c x) (c x)) = one)
    (near : ∀ x m, le (neg m) x → le x m → le (add m m) one →
      le (neg (mul m m)) (add (s x) (neg x)) ∧ le (add (s x) (neg x)) (mul m m)) (x : ℝ) :
    Real.cos x = c x ∧ Real.sin x = s x := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  have h := Trig.eq_cos_sin ⟨sin_add, cos_add, pythagoras, near⟩ x
  exact ⟨h.1.symm, h.2.symm⟩

theorem tan_eq (O : Ops zero one add mul neg lt le) (x t : ℝ) (h : ¬ Real.cos x = zero)
    (e : mul t (Real.cos x) = Real.sin x) : Real.tan x = t := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  rw [Real.tan_eq_sin_div_cos, div_eq_iff h]
  exact e.symm

theorem log_eq (x y : ℝ) (e : Real.exp y = x) : Real.log x = y := by
  rw [← e, Real.log_exp]

theorem pi_eq (O : Ops zero one add mul neg lt le) (p : ℝ) (h0 : le one p) (h1 : le p (add one one))
    (e : Real.cos p = zero) : Real.pi = add p p := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  have h2 : p ≤ 2 := le_of_le_of_eq h1 one_add_one_eq_two
  have h : p = Real.pi / 2 :=
    Real.injOn_cos ⟨zero_le_one.trans h0, h2.trans Real.two_le_pi⟩
      ⟨Real.pi_div_two_pos.le, half_le_self Real.pi_pos.le⟩ (e.trans Real.cos_pi_div_two.symm)
  show Real.pi = p + p
  rw [h, add_halves]

theorem arcsin_eq (O : Ops zero one add mul neg lt le) (p : ℝ) (hp : Real.pi = add p p) (s a : ℝ)
    (h0 : le (neg p) a) (h1 : le a p) (e : Real.sin a = s) : Real.arcsin s = a := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  have h : p = Real.pi / 2 := (add_self_div_two p).symm.trans (congrArg (· / 2) hp.symm)
  rw [h] at h0 h1
  rw [← e, Real.arcsin_sin h0 h1]

theorem arctan_eq (O : Ops zero one add mul neg lt le) (p : ℝ) (hp : Real.pi = add p p) (t a : ℝ)
    (h0 : lt (neg p) a) (h1 : lt a p) (e : Real.sin a = mul t (Real.cos a)) : Real.arctan t = a := by
  have k := fun h => tan_eq O a t h e.symm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  have h : p = Real.pi / 2 := (add_self_div_two p).symm.trans (congrArg (· / 2) hp.symm)
  rw [h] at h0 h1
  rw [← k (Real.cos_pos_of_mem_Ioo ⟨h0, h1⟩).ne', Real.arctan_tan h0 h1]

theorem sqrt_eq (O : Ops zero one add mul neg lt le) (m : ℝ → ℝ → ℝ)
    (h : ∀ x y z, le (m x y) z ↔ le x z ∧ le y z) (x s : ℝ) (h0 : le zero s) (e : mul s s = m x zero) :
    Real.sqrt x = s := by
  have k := max_eq O m h x zero
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  have e' : s * s = max x 0 := e.trans k.symm
  rw [← Real.sqrt_mul_self h0, e']
  rcases le_total x 0 with l | l
  · rw [max_eq_right l, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos l]
  · rw [max_eq_left l]

theorem rpow_eq (O : Ops zero one add mul neg lt le) (x y : ℝ) (h : lt zero x) :
    Real.rpow x y = Real.exp (mul y (Real.log x)) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  exact (Real.rpow_def_of_pos h y).trans (congrArg Real.exp (mul_comm _ _))

theorem mem_Icc (O : Ops zero one add mul neg lt le) (a b x : ℝ) : x ∈ Set.Icc a b ↔ le a x ∧ le x b := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  exact Set.mem_Icc

/-! ### Continuity, derivatives, integrals and series, with each ε and δ from a family `rat` of positive reals that come near 0 -/

/-- `near u v` says that the size of u is at most v. -/
structure Gauge {Q : Type} (rat : Q → ℝ) (pos : Q → Prop) (near : ℝ → ℝ → Prop) (size : ℝ → ℝ) : Prop where
  pos_of : ∀ q, pos q → 0 < rat q
  below : ∀ e, 0 < e → ∃ q, pos q ∧ rat q < e
  size_eq : ∀ u, |u| = size u
  near_iff : ∀ u v, near u v ↔ size u ≤ v

variable {Q : Type} {rat : Q → ℝ} {pos : Q → Prop} {near : ℝ → ℝ → Prop} {size : ℝ → ℝ}

theorem gauge (O : Ops zero one add mul neg lt le) (pos_of : ∀ q, pos q → lt zero (rat q))
    (below : ∀ e, lt zero e → ∃ q, pos q ∧ lt (rat q) e) (size_eq : ∀ u, |u| = size u)
    (near_iff : ∀ u v, near u v ↔ le (size u) v) : Gauge rat pos near size := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := O
  exact ⟨pos_of, below, size_eq, near_iff⟩

theorem Gauge.near_abs (G : Gauge rat pos near size) {u v : ℝ} : near u v ↔ |u| ≤ v := by
  rw [G.near_iff, G.size_eq]

theorem Gauge.eventually (G : Gauge rat pos near size) (S : Set ℝ) (x : ℝ) (P : ℝ → Prop) :
    (∀ᶠ y in 𝓝[S] x, P y) ↔ ∃ δ, pos δ ∧ ∀ y, y ∈ S → near (y - x) (rat δ) → P y := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨fun ⟨e, he, h⟩ => ?_, fun ⟨δ, hδ, h⟩ => ⟨rat δ, G.pos_of δ hδ, fun y hy hS => h y hS (G.near_abs.2 hy.le)⟩⟩
  obtain ⟨δ, hδ, lt⟩ := G.below e he
  exact ⟨δ, hδ, fun y hS hy => h ((G.near_abs.1 hy).trans_lt lt) hS⟩

theorem Gauge.small (G : Gauge rat pos near size) {P : ℝ → Prop} (more : ∀ e e', e < e' → P e → P e') :
    (∀ e, 0 < e → P e) ↔ ∀ ε, pos ε → P (rat ε) :=
  ⟨fun h ε hε => h _ (G.pos_of ε hε), fun h e he => (G.below e he).elim fun ε k => more _ _ k.2 (h ε k.1)⟩

theorem continuousWithinAt_iff (G : Gauge rat pos near size) (f : ℝ → ℝ) (S : Set ℝ) (x : ℝ) :
    ContinuousWithinAt f S x ↔ ∀ ε, pos ε → ∃ δ, pos δ ∧ ∀ y, y ∈ S → near (y - x) (rat δ) → near (f y - f x) (rat ε) := by
  have h : ContinuousWithinAt f S x ↔ ∀ e, 0 < e → ∀ᶠ y in 𝓝[S] x, |f y - f x| ≤ e :=
    Metric.nhds_basis_closedBall.tendsto_right_iff
  rw [h, G.small fun e e' l k => k.mono fun y m => m.trans l.le]
  exact forall₂_congr fun ε _ => (G.eventually S x _).trans
    (exists_congr fun δ => and_congr_right fun _ => forall₃_congr fun y _ _ => G.near_abs.symm)

theorem continuousOn_iff (G : Gauge rat pos near size) (f : ℝ → ℝ) (S : Set ℝ) :
    ContinuousOn f S ↔ ∀ x, x ∈ S → ∀ ε, pos ε → ∃ δ, pos δ ∧
      ∀ y, y ∈ S → near (x - y) (rat δ) → near (f x - f y) (rat ε) := by
  have turn : ∀ u v e, near (u - v) e ↔ near (v - u) e := fun u v e => by rw [G.near_abs, G.near_abs, abs_sub_comm]
  exact forall₂_congr fun x _ => (continuousWithinAt_iff G f S x).trans (forall₂_congr fun ε _ => exists_congr fun δ =>
    and_congr_right fun _ => forall₂_congr fun y _ => imp_congr (turn _ _ _) (turn _ _ _))

theorem uniformContinuousOn_iff (G : Gauge rat pos near size) (f : ℝ → ℝ) (S : Set ℝ) :
    UniformContinuousOn f S ↔ ∀ ε, pos ε → ∃ δ, pos δ ∧
      ∀ x y, x ∈ S → y ∈ S → near (x - y) (rat δ) → near (f x - f y) (rat ε) := by
  refine Metric.uniformContinuousOn_iff_le.trans ⟨fun h ε hε => ?_, fun h e he => ?_⟩
  · obtain ⟨d, hd, k⟩ := h _ (G.pos_of ε hε)
    obtain ⟨δ, hδ, lt⟩ := G.below d hd
    exact ⟨δ, hδ, fun x y hx hy n => G.near_abs.2 (k x hx y hy ((G.near_abs.1 n).trans lt.le))⟩
  · obtain ⟨ε, hε, lt⟩ := G.below e he
    obtain ⟨δ, hδ, k⟩ := h ε hε
    exact ⟨rat δ, G.pos_of δ hδ, fun x hx y hy n => (G.near_abs.1 (k x y hx hy (G.near_abs.2 n))).trans lt.le⟩

theorem continuousOn_Icc_iff (f : ℝ → ℝ) (a b : ℝ) :
    ContinuousOn f (Set.Icc a b) ↔ UniformContinuousOn f (Set.Icc a b) :=
  ⟨isCompact_Icc.uniformContinuousOn_of_continuous, UniformContinuousOn.continuousOn⟩

theorem hasDerivWithinAt_iff (G : Gauge rat pos near size) (f : ℝ → ℝ) (d : ℝ) (S : Set ℝ) (x : ℝ) :
    HasDerivWithinAt f d S x ↔ ∀ ε, pos ε → ∃ δ, pos δ ∧
      ∀ y, y ∈ S → near (y - x) (rat δ) → near (f y - f x - (y - x) * d) (rat ε * size (y - x)) := by
  have h : HasDerivWithinAt f d S x ↔ ∀ e, 0 < e → ∀ᶠ y in 𝓝[S] x, |f y - f x - (y - x) * d| ≤ e * |y - x| :=
    hasDerivWithinAt_iff_isLittleO.trans Asymptotics.isLittleO_iff
  rw [h, G.small fun e e' l k => k.mono fun y m => m.trans (mul_le_mul_of_nonneg_right l.le (abs_nonneg _))]
  exact forall₂_congr fun ε _ => (G.eventually S x _).trans
    (exists_congr fun δ => and_congr_right fun _ => forall₃_congr fun y _ _ => by rw [G.near_abs, G.size_eq (y - x)])

theorem hasDerivAt_iff (f : ℝ → ℝ) (d x : ℝ) : HasDerivAt f d x ↔ HasDerivWithinAt f d Set.univ x :=
  hasDerivWithinAt_univ.symm

theorem continuousAt_iff (f : ℝ → ℝ) (x : ℝ) : ContinuousAt f x ↔ ContinuousWithinAt f Set.univ x :=
  (continuousWithinAt_univ f x).symm

theorem mem_univ (x : ℝ) : x ∈ Set.univ := Set.mem_univ x

/-- A continuous derivative on a closed interval has one δ for all points. -/
theorem uniform_deriv (G : Gauge rat pos near size) (f f' : ℝ → ℝ) (a b : ℝ)
    (hd : ∀ x, x ∈ Set.Icc a b → HasDerivWithinAt f (f' x) (Set.Icc a b) x) (hc : ContinuousOn f' (Set.Icc a b))
    (ε : Q) (hε : pos ε) : ∃ δ, pos δ ∧ ∀ x y, x ∈ Set.Icc a b → y ∈ Set.Icc a b → near (y - x) (rat δ) →
      near (f y - f x - (y - x) * f' x) (rat ε * size (y - x)) := by
  obtain ⟨δ, hδ, k⟩ := (uniformContinuousOn_iff G f' _).1 ((continuousOn_Icc_iff f' a b).1 hc) ε hε
  refine ⟨δ, hδ, fun x y hx hy n => ?_⟩
  have c : Convex ℝ (Set.Icc a b ∩ Metric.closedBall x (rat δ)) := (convex_Icc a b).inter (convex_closedBall x (rat δ))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc a b ∩ Metric.closedBall x (rat δ))
    (f := fun t => f t - t * f' x) (f' := fun t => f' t - f' x) (C := rat ε)
    (fun t ht => ((hd t ht.1).mono Set.inter_subset_left).fun_sub (hasDerivAt_mul_const (f' x)).hasDerivWithinAt)
    (fun t ht => G.near_abs.1 (k t x ht.1 hx (G.near_abs.2 (Metric.mem_closedBall.1 ht.2)))) c
    (Set.mem_inter hx (Metric.mem_closedBall_self (G.pos_of δ hδ).le))
    (Set.mem_inter hy (Metric.mem_closedBall.2 (G.near_abs.1 n)))
  have e : f y - y * f' x - (f x - x * f' x) = f y - f x - (y - x) * f' x := by ring
  rw [G.near_abs, ← G.size_eq, ← e]
  exact h

theorem integral_eq (F f : ℝ → ℝ) (a b : ℝ) (h : a ≤ b)
    (hF : ∀ x, x ∈ Set.Icc a b → HasDerivWithinAt F (f x) (Set.Icc a b) x) (hf : ContinuousOn f (Set.Icc a b)) :
    ∫ x in a..b, f x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h (fun x hx => (hF x hx).continuousWithinAt)
    (fun x hx => (hF x (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)) (hf.intervalIntegrable_of_Icc h)

theorem summable_iff (G : Gauge rat pos near size) (f B : ℕ → ℝ) (hB : ∀ n, ∑ k ∈ Finset.range n, size (f k) = B n) :
    Summable f ↔ ∃ z, Tendsto B atTop (𝓝 z) := by
  rw [← funext hB, ← funext G.size_eq, ← summable_abs_iff]
  exact exists_congr fun z => hasSum_iff_tendsto_nat_of_nonneg (fun k => abs_nonneg (f k)) z

theorem hasSum_iff (f A : ℕ → ℝ) (hA : ∀ n, ∑ k ∈ Finset.range n, f k = A n) (y : ℝ) :
    HasSum f y ↔ Tendsto A atTop (𝓝 y) ∧ Summable f := by
  rw [← funext hA]
  exact ⟨fun h => ⟨h.tendsto_sum_nat, h.summable⟩, fun h => h.2.hasSum_iff_tendsto_nat.2 h.1⟩

theorem hasSum_conditional_iff (f A : ℕ → ℝ) (hA : ∀ n, ∑ k ∈ Finset.range n, f k = A n) (y : ℝ) :
    HasSum f y (SummationFilter.conditional ℕ) ↔ Tendsto A atTop (𝓝 y) := by
  rw [← funext hA, HasSum, SummationFilter.conditional_filter_eq_map_range]
  exact tendsto_map'_iff

theorem tsum_eq (f : ℕ → ℝ) (y : ℝ) (h : HasSum f y) : ∑' k, f k = y := h.tsum_eq

theorem deriv_eq (f : ℝ → ℝ) (d x : ℝ) (h : HasDerivAt f d x) : deriv f x = d := h.deriv

theorem continuousSMul : ContinuousSMul ℝ ℝ := inferInstance

end RealLink
