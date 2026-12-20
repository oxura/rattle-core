-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

prelude
import TrOmega
/-! The same for ℤ: an integer is up z - down z. -/
set_option autoImplicit false
namespace Arith
open TrBase
@[reducible] noncomputable def up (z : Int) : Nat := z.rec (fun n => n) fun _ => 0
@[reducible] noncomputable def down (z : Int) : Nat := z.rec (fun _ => 0) fun n => n.succ
end Arith
axiom TrLaw.Arith.up_eq_rec (z : Int) : Arith.up z = z.rec (fun n => n) fun _ => 0
axiom TrLaw.Arith.down_eq_rec (z : Int) : Arith.down z = z.rec (fun _ => 0) fun n => n.succ
namespace Arith
open TrBase
theorem up_ofNat (n : Nat) : up (.ofNat n) = n := rfl
theorem down_ofNat (n : Nat) : down (.ofNat n) = 0 := rfl
theorem up_negSucc (n : Nat) : up (.negSucc n) = 0 := rfl
theorem down_negSucc (n : Nat) : down (.negSucc n) = n.succ := rfl
theorem one_side (z : Int) : up z = 0 ∨ down z = 0 := z.rec (fun _ => .inr rfl) fun _ => .inl rfl
theorem sides_inj {a b : Int} (h : up a = up b) (k : down a = down b) : a = b := by
  cases a <;> cases b
  · exact congrArg _ h
  · exact nomatch k
  · exact nomatch k
  · exact congrArg _ (Nat.succ.inj k)
theorem sides_sub (m n : Nat) : up (Int.subNatNat m n) + n = down (Int.subNatNat m n) + m := by
  cases h : n - m with
  | zero => rw [Int.subNatNat_of_sub_eq_zero h]; show m - n + n = 0 + m; omega
  | succ k => rw [Int.subNatNat_of_sub_eq_succ h]; show 0 + n = k + 1 + m; omega
theorem sides_neg (n : Nat) : up (Int.negOfNat n) = 0 ∧ down (Int.negOfNat n) = n := n.rec ⟨rfl, rfl⟩ fun _ _ => ⟨rfl, rfl⟩
theorem add_spec (a b : Int) : up (a + b) + down a + down b = down (a + b) + up a + up b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => exact (congrArg (· + n) (Nat.zero_add m)).symm
    | negSucc n => exact sides_sub m (n + 1)
  | negSucc m => cases b with
    | ofNat n => exact sides_sub n (m + 1)
    | negSucc n => show 0 + (m + 1) + (n + 1) = m + n + 1 + 1; omega
theorem neg_sides (a : Int) : up (-a) = down a ∧ down (-a) = up a := a.rec sides_neg fun _ => ⟨rfl, rfl⟩
theorem sub_spec (a b : Int) : up (a - b) + down a + up b = down (a - b) + up a + down b :=
  (neg_sides b).1 ▸ (neg_sides b).2 ▸ add_spec a (-b)
theorem mul_spec (a b : Int) : up (a * b) + up a * down b + down a * up b = down (a * b) + up a * up b + down a * down b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => show m * n + m * 0 + 0 * n = 0 + m * n + 0 * 0; omega
    | negSucc n =>
      show up (.negOfNat (m * (n + 1))) + m * (n + 1) + 0 * 0 = down (.negOfNat (m * (n + 1))) + m * 0 + 0 * (n + 1)
      have := sides_neg (m * (n + 1)); omega
  | negSucc m => cases b with
    | ofNat n =>
      show up (.negOfNat ((m + 1) * n)) + 0 * 0 + (m + 1) * n = down (.negOfNat ((m + 1) * n)) + 0 * n + (m + 1) * 0
      have := sides_neg ((m + 1) * n); omega
    | negSucc n => show (m + 1) * (n + 1) + 0 * (n + 1) + (m + 1) * 0 = 0 + 0 * 0 + (m + 1) * (n + 1); omega
theorem down_zero {a : Int} (h : 0 ≤ a) : down a = 0 := by obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h; rfl
theorem of_down_zero {a : Int} (h : down a = 0) : 0 ≤ a := by
  cases a
  · exact Int.natCast_nonneg _
  · exact nomatch h
theorem le_spec {a b : Int} : a ≤ b ↔ up a + down b ≤ up b + down a :=
  ⟨fun h => by have := down_zero (Int.sub_nonneg.2 h); have := sub_spec b a; omega,
   fun h => Int.sub_nonneg.1 (of_down_zero ((one_side (b - a)).elim (fun k => by have := sub_spec b a; omega) id))⟩
theorem emod_spec (a : Int) (k : Nat) : up (a % (k.succ : Nat)) ≤ k ∧ down (a % (k.succ : Nat)) = 0 ∧
    k.succ * up (a / (k.succ : Nat)) + up (a % (k.succ : Nat)) + down a = k.succ * down (a / (k.succ : Nat)) + up a := by
  have d := down_zero (Int.emod_nonneg a (b := (k.succ : Nat)) nofun)
  have l : ¬ k.succ + down (a % (k.succ : Nat)) ≤ up (a % (k.succ : Nat)) + 0 :=
    (mt (le_spec (a := (k.succ : Nat))).2 (Int.not_le.2 (Int.emod_lt_of_pos a (b := (k.succ : Nat)) (Int.ofNat_lt.2 (Nat.zero_lt_succ k)))))
  have e := add_spec ((k.succ : Nat) * (a / (k.succ : Nat))) (a % (k.succ : Nat))
  have m : _ + k.succ * _ + 0 * _ = _ + k.succ * _ + 0 * _ := mul_spec (k.succ : Nat) (a / (k.succ : Nat))
  rw [Int.mul_ediv_add_emod] at e
  exact ⟨by omega, d, by omega⟩

/-! As omega reads them. a +' b is the native b + a, so the term that a law is about stands last. -/
local infixl:65 " +' " => Fast.add
local infixl:65 " -' " => Fast.sub
local infixl:70 " *' " => Fast.mul
theorem plus (a b : Nat) : a +' b = a + b := (Fast.add_eq a b).symm
theorem times (a b : Nat) : a *' b = a * b := (Fast.mul_eq a b).symm
theorem minus (a b : Nat) : a -' b = a - b := (Fast.sub_eq a b).symm
theorem int_le_out {a b : Int} (h : a ≤ b) : Le (up a +' down b) (up b +' down a) := le_out (by rw [plus, plus]; exact le_spec.1 h)
theorem int_le_in {a b : Int} (h : Le (up a +' down b) (up b +' down a)) : a ≤ b := by have k := le_in h; rw [plus, plus] at k; exact le_spec.2 k
theorem int_not_le_out {a b : Int} (h : ¬ a ≤ b) : Le (up b +' down a).succ (up a +' down b) := not_le_out (by rw [plus, plus]; exact mt le_spec.2 h)
theorem int_lt_out {a b : Int} (h : a < b) : Le (up a +' down b).succ (up b +' down a) := int_not_le_out (Int.not_le.2 h)
theorem int_lt_in {a b : Int} (h : Le (up a +' down b).succ (up b +' down a)) : a < b := by
  have k := lt_in h; rw [plus, plus] at k; exact Int.not_le.1 (mt le_spec.1 (Nat.not_le_of_lt k))
theorem int_not_lt_out {a b : Int} (h : ¬ a < b) : Le (up b +' down a) (up a +' down b) := int_le_out (Int.not_lt.1 h)
theorem int_eq_out {a b : Int} (h : a = b) : up a +' down b = up b +' down a := h ▸ rfl
theorem int_eq_in {a b : Int} (h : up a +' down b = up b +' down a) : a = b := by
  rw [plus, plus] at h; exact Int.le_antisymm (le_spec.2 (Nat.le_of_eq h)) (le_spec.2 (Nat.le_of_eq h.symm))
theorem int_ne_out {a b : Int} (h : a ≠ b) : up a +' down b ≠ up b +' down a := fun e => h (int_eq_in e)
theorem add_is (a b : Int) : down a +' (down b +' up (a + b)) = up a +' (up b +' down (a + b)) := by rw [plus, plus, plus, plus]; have := add_spec a b; omega
theorem sub_is (a b : Int) : down a +' (up b +' up (a - b)) = up a +' (down b +' down (a - b)) := by rw [plus, plus, plus, plus]; have := sub_spec a b; omega
theorem neg_is (a : Int) : up (-a) = down a ∧ down (-a) = up a := neg_sides a
theorem mul_is (a b : Int) : up a *' down b +' (down a *' up b +' up (a * b)) = up a *' up b +' (down a *' down b +' down (a * b)) := by
  rw [plus, plus, plus, plus, times, times, times, times]; have := mul_spec a b; omega
theorem nat_mul_is (k : Nat) (b : Int) : k *' down b +' up (.ofNat k * b) = k *' up b +' down (.ofNat k * b) := by
  have h : _ + k * _ + 0 * _ = _ + k * _ + 0 * _ := mul_spec (.ofNat k) b
  rw [plus, plus, times, times]; omega
theorem mul_nat_is (k : Nat) (b : Int) : k *' down b +' up (b * .ofNat k) = k *' up b +' down (b * .ofNat k) := Int.mul_comm _ b ▸ nat_mul_is k b
theorem neg_mul_is (a b : Int) : up (-a * b) = down (a * b) ∧ down (-a * b) = up (a * b) := (Int.neg_mul a b).symm ▸ neg_sides (a * b)
theorem mul_neg_is (a b : Int) : up (a * -b) = down (a * b) ∧ down (a * -b) = up (a * b) := (Int.mul_neg a b).symm ▸ neg_sides (a * b)
theorem toNat_is (a : Int) : a.toNat = up a -' down a := (a.rec (fun _ => rfl) fun _ => (Nat.zero_sub _).symm : a.toNat = up a - down a).trans (minus _ _).symm
theorem natAbs_is (a : Int) : a.natAbs = (up a -' down a) +' (down a -' up a) := by
  rw [plus, minus, minus]; exact a.rec (fun n => congrArg (n + ·) (Nat.zero_sub n).symm) fun n => by show n + 1 = 0 - (n + 1) + (n + 1); omega
theorem int_min_is (a b : Int) : ((up a +' down b) -' (up b +' down a)) +' (down a +' up (min a b)) = up a +' down (min a b) := by
  rw [plus, plus, plus, plus, plus, minus]
  exact (Int.le_total a b).elim (fun h => by rw [Int.min_eq_left h]; have := le_spec.1 h; omega) fun h => by rw [Int.min_eq_right h]; have := le_spec.1 h; omega
theorem int_max_is (a b : Int) : down a +' up (max a b) = ((up b +' down a) -' (up a +' down b)) +' (up a +' down (max a b)) := by
  rw [plus, plus, plus, plus, plus, minus]
  exact (Int.le_total a b).elim (fun h => by rw [Int.max_eq_right h]; have := le_spec.1 h; omega) fun h => by rw [Int.max_eq_left h]; have := le_spec.1 h; omega
theorem emod_is (a : Int) (k : Nat) : Le (up (a % (k.succ : Nat))) k ∧ down (a % (k.succ : Nat)) = 0 ∧
    down a +' (k.succ *' up (a / (k.succ : Nat)) +' up (a % (k.succ : Nat))) = up a +' k.succ *' down (a / (k.succ : Nat)) := by
  have e := (emod_spec a k).2.2
  exact ⟨le_out (emod_spec a k).1, (emod_spec a k).2.1, by rw [plus, plus, plus, times, times]; omega⟩
theorem ediv_is (a : Int) (k : Nat) :
    Le (down a +' k.succ *' up (a / (k.succ : Nat))) (up a +' k.succ *' down (a / (k.succ : Nat))) ∧
    Le (up a +' k.succ *' down (a / (k.succ : Nat))) (k +' (down a +' k.succ *' up (a / (k.succ : Nat)))) := by
  have h := (emod_spec a k).1
  have e := (emod_spec a k).2.2
  exact ⟨le_out (by rw [plus, plus, times, times]; omega), le_out (by rw [plus, plus, plus, times, times]; omega)⟩
theorem int_dvd_out {a : Int} {k : Nat} (h : ((k.succ : Nat) : Int) ∣ a) : up (a % (k.succ : Nat)) = 0 := congrArg up (Int.emod_eq_zero_of_dvd h)
theorem int_dvd_in {a : Int} {k : Nat} (h : up (a % (k.succ : Nat)) = 0) : ((k.succ : Nat) : Int) ∣ a :=
  Int.dvd_of_emod_eq_zero (sides_inj h (emod_spec a k).2.1)
theorem int_not_dvd_out {a : Int} {k : Nat} (h : ¬ ((k.succ : Nat) : Int) ∣ a) : up (a % (k.succ : Nat)) ≠ 0 := fun e => h (int_dvd_in e)
theorem int_le_out' {a b : Int} (h : id (a ≤ b)) : Le (up a +' down b) (up b +' down a) := int_le_out h
theorem int_le_in' {a b : Int} (h : Le (up a +' down b) (up b +' down a)) : id (a ≤ b) := int_le_in h
theorem int_lt_out' {a b : Int} (h : id (a < b)) : Le (up a +' down b).succ (up b +' down a) := int_lt_out h
theorem int_lt_in' {a b : Int} (h : Le (up a +' down b).succ (up b +' down a)) : id (a < b) := int_lt_in h
theorem int_not_le_out' {a b : Int} (h : id (¬ a ≤ b)) : Le (up b +' down a).succ (up a +' down b) := int_not_le_out h
theorem int_not_lt_out' {a b : Int} (h : id (¬ a < b)) : Le (up b +' down a) (up a +' down b) := int_not_lt_out h
theorem int_eq_out' {a b : Int} (h : id (a = b)) : up a +' down b = up b +' down a := int_eq_out h
theorem int_eq_in' {a b : Int} (h : up a +' down b = up b +' down a) : id (a = b) := int_eq_in h
theorem int_ne_out' {a b : Int} (h : id (¬ a = b)) : up a +' down b ≠ up b +' down a := int_ne_out h
theorem int_dvd_out' {a : Int} {k : Nat} (h : id (((k.succ : Nat) : Int) ∣ a)) : up (a % (k.succ : Nat)) = 0 := int_dvd_out h
theorem int_not_dvd_out' {a : Int} {k : Nat} (h : id (¬ ((k.succ : Nat) : Int) ∣ a)) : up (a % (k.succ : Nat)) ≠ 0 := int_not_dvd_out h
end Arith

/-- A ruleset, as nat_arith. -/
theorem int_arith : True := trivial
