-- Copyright (c) 2022 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro
-- Copyright (c) 2022 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro, Johannes Hölzl, Robin Arnez
-- Copyright (c) 2019 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro
-- Modified by Anthropic, 2026-12-13
import Init
/-! Lean's `Rat` as the ℚ of antt's library `native`, a quotient of fractions. The axioms aren't assumed: NAMES.tsv maps each to what
the library's Base defines or proves. `TrOv.X` replaces `X`. `TrLaw.X` is the theorem `X`, and stands for a step that Lean takes by computing. Some proofs follow Init/Data/Rat/Lemmas.lean. -/
set_option autoImplicit false
noncomputable section
universe u

axiom TrOv.Rat : Type
axiom TrOv.mkRat (num : Int) (den : Nat) : _root_.Rat
axiom TrOv.Rat.num (self : _root_.Rat) : Int
axiom TrOv.Rat.den (self : _root_.Rat) : Nat
axiom TrOv.Rat.add (a b : _root_.Rat) : _root_.Rat
axiom TrOv.Rat.mul (a b : _root_.Rat) : _root_.Rat
axiom TrOv.Rat.neg (a : _root_.Rat) : _root_.Rat
axiom TrOv.Rat.inv (a : _root_.Rat) : _root_.Rat
axiom TrOv.Rat.pow (q : _root_.Rat) (n : Nat) : _root_.Rat
axiom TrOv.Rat.blt (a b : _root_.Rat) : Bool
axiom TrOv.Rat.floor (a : _root_.Rat) : Int
axiom TrOv.Rat.ceil (a : _root_.Rat) : Int

local notation "over" => TrOv.mkRat

namespace TrBase.Rat
open Int (ofNat)
/-- what computes on closed numbers has it on its line -/
axiom computes : Unit
axiom nat (n : Nat) : Rat
axiom ble (a b : Rat) : Bool
axiom le (a b : Rat) : Prop
axiom lt (a b : Rat) : Prop
axiom min (a b : Rat) : Rat
axiom max (a b : Rat) : Rat
axiom over_zero (n : Int) : over n 0 = over (ofNat 0) 1
axiom over_eq (n m : Int) (d e : Nat) (hd : ¬ d = 0) (he : ¬ e = 0) (h : n.mul (ofNat e) = m.mul (ofNat d)) : over n d = over m e
axiom num_over (n : Int) (d : Nat) (hd : ¬ d = 0) (h : ∀ k a b : Nat, n.natAbs = a.mul k → d = b.mul k → k = 1) : (over n d).num = n
axiom den_over (n : Int) (d : Nat) (hd : ¬ d = 0) (h : ∀ k a b : Nat, n.natAbs = a.mul k → d = b.mul k → k = 1) : (over n d).den = d
axiom over_num_den (q : Rat) : over q.num q.den = q
axiom den_nz (q : Rat) : ¬ q.den = 0
axiom reduced (q : Rat) (k a b : Nat) (hn : q.num.natAbs = a.mul k) (hd : q.den = b.mul k) : k = 1
axiom nat_over (n : Nat) : nat n = over (ofNat n) 1
axiom add_over (n m : Int) (d e : Nat) (hd : ¬ d = 0) (he : ¬ e = 0) :
  TrOv.Rat.add (over n d) (over m e) = over ((n.mul (ofNat e)).add (m.mul (ofNat d))) (d.mul e)
axiom mul_over (n m : Int) (d e : Nat) (hd : ¬ d = 0) (he : ¬ e = 0) : TrOv.Rat.mul (over n d) (over m e) = over (n.mul m) (d.mul e)
axiom neg_over (n : Int) (d : Nat) : TrOv.Rat.neg (over n d) = over n.neg d
axiom inv_over (n : Int) (d : Nat) (hd : ¬ d = 0) : TrOv.Rat.inv (over n d) = over (n.sign.mul (ofNat d)) n.natAbs
axiom pow_over (n : Int) (d : Nat) (hd : ¬ d = 0) (k : Nat) : TrOv.Rat.pow (over n d) k = over (n.pow k) (d.pow k)
axiom ble_iff (a b : Rat) : ble a b = true ↔ (a.num.mul (ofNat b.den)).le (b.num.mul (ofNat a.den))
axiom blt_iff (a b : Rat) : TrOv.Rat.blt a b = true ↔ ble b a = false
axiom le_iff (a b : Rat) : le a b ↔ ble a b = true
axiom lt_iff (a b : Rat) : lt a b ↔ ble b a = false
axiom min_true (a b : Rat) (h : ble a b = true) : min a b = a
axiom min_false (a b : Rat) (h : ble a b = false) : min a b = b
axiom max_true (a b : Rat) (h : ble a b = true) : max a b = b
axiom max_false (a b : Rat) (h : ble a b = false) : max a b = a
axiom floor_eq (a : Rat) : TrOv.Rat.floor a = a.num.ediv (ofNat a.den)
axiom ceil_eq (a : Rat) : TrOv.Rat.ceil a = (TrOv.Rat.floor (TrOv.Rat.neg a)).neg
end TrBase.Rat

open TrBase.Rat (ble over_num_den)

/-! The constructor, the fields and the recursor -/

@[reducible] def TrOv.Rat.mk' (num : Int) (den : Nat) (_den_nz : den ≠ 0) (_reduced : num.natAbs.Coprime den) : _root_.Rat := over num den
@[reducible] def TrOv.Rat.normalize (num : Int) (den : Nat) (_den_nz : den ≠ 0) : _root_.Rat := over num den
@[reducible] def TrOv.Rat.ofInt (num : Int) : _root_.Rat := TrOv.Rat.mk' num 1 Nat.one_ne_zero (Nat.coprime_one_right _)

theorem Rat.Frac.coprime_iff {m n : Nat} : m.Coprime n ↔ ∀ k a b : Nat, m = Nat.mul a k → n = Nat.mul b k → k = 1 :=
  ⟨fun h k a b p q => Nat.eq_one_of_dvd_one
      (h.gcd_eq_one ▸ Nat.dvd_gcd ⟨a, p.trans (Nat.mul_comm a k)⟩ ⟨b, q.trans (Nat.mul_comm b k)⟩),
    fun h => h _ _ _ (Nat.div_mul_cancel (Nat.gcd_dvd_left m n)).symm (Nat.div_mul_cancel (Nat.gcd_dvd_right m n)).symm⟩

theorem TrOv.Rat.den_nz (self : _root_.Rat) : self.den ≠ 0 := TrBase.Rat.den_nz self
theorem TrOv.Rat.reduced (self : _root_.Rat) : self.num.natAbs.Coprime self.den := Rat.Frac.coprime_iff.2 (TrBase.Rat.reduced self)

theorem Rat.Frac.mk'_eq (n : Int) (d : Nat) (h : d ≠ 0) (c : n.natAbs.Coprime d) : TrOv.Rat.mk' n d h c = over n d := rfl
theorem Rat.Frac.normalize_eq (n : Int) {d : Nat} (h : d ≠ 0) : TrOv.Rat.normalize n d h = over n d := rfl

theorem TrLaw.Rat.num_mk' (num : Int) (den : Nat) (den_nz : den ≠ 0) (reduced : num.natAbs.Coprime den) :
    (TrOv.Rat.mk' num den den_nz reduced).num = num :=
  (congrArg Rat.num (Rat.Frac.mk'_eq num den den_nz reduced)).trans
    (TrBase.Rat.num_over num den den_nz (Rat.Frac.coprime_iff.1 reduced))

theorem TrLaw.Rat.den_mk' (num : Int) (den : Nat) (den_nz : den ≠ 0) (reduced : num.natAbs.Coprime den) :
    (TrOv.Rat.mk' num den den_nz reduced).den = den :=
  (congrArg Rat.den (Rat.Frac.mk'_eq num den den_nz reduced)).trans
    (TrBase.Rat.den_over num den den_nz (Rat.Frac.coprime_iff.1 reduced))

theorem TrLaw.Rat.mk'_self (q : Rat) : TrOv.Rat.mk' q.num q.den q.den_nz q.reduced = q :=
  (Rat.Frac.mk'_eq _ _ _ _).trans (over_num_den q)

def TrOv.Rat.«rec» {motive : _root_.Rat → Sort u}
    (mk' : ∀ num den den_nz reduced, motive (TrOv.Rat.mk' num den den_nz reduced)) (t : _root_.Rat) : motive t :=
  @Eq.rec _ _ (fun q _ => motive q) (mk' t.num t.den t.den_nz t.reduced) t (TrLaw.Rat.mk'_self t)
def TrOv.Rat.casesOn {motive : _root_.Rat → Sort u} (t : _root_.Rat)
    (mk' : ∀ num den den_nz reduced, motive (TrOv.Rat.mk' num den den_nz reduced)) : motive t :=
  TrOv.Rat.rec mk' t
def TrOv.Rat.recOn {motive : _root_.Rat → Sort u} (t : _root_.Rat)
    (mk' : ∀ num den den_nz reduced, motive (TrOv.Rat.mk' num den den_nz reduced)) : motive t :=
  TrOv.Rat.rec mk' t

@[reducible] def TrOv.Rat.noConfusionType (P : Sort u) (t t' : _root_.Rat) : Sort u := (t.num = t'.num → t.den = t'.den → P) → P
@[reducible] def TrOv.Rat.noConfusion {P : Sort u} {t t' : _root_.Rat} (eq : t = t') : TrOv.Rat.noConfusionType P t t' :=
  fun k => k (congrArg _root_.Rat.num eq) (congrArg _root_.Rat.den eq)
@[reducible] def TrOv.Rat.mk'.noConfusion {P : Sort u} {num : Int} {den : Nat} {den_nz : den ≠ 0} {reduced : num.natAbs.Coprime den}
    {num' : Int} {den' : Nat} {den_nz' : den' ≠ 0} {reduced' : num'.natAbs.Coprime den'}
    (eq : TrOv.Rat.mk' num den den_nz reduced = TrOv.Rat.mk' num' den' den_nz' reduced') (k : num = num' → den = den' → P) : P :=
  k ((TrLaw.Rat.num_mk' ..).symm.trans ((congrArg _root_.Rat.num eq).trans (TrLaw.Rat.num_mk' ..)))
    ((TrLaw.Rat.den_mk' ..).symm.trans ((congrArg _root_.Rat.den eq).trans (TrLaw.Rat.den_mk' ..)))

/-! Lean's definitions -/

theorem TrLaw.Rat.normalize_eq_maybeNormalize (num : Int) (den : Nat) (den_nz : den ≠ 0) : TrOv.Rat.normalize num den den_nz =
    Rat.maybeNormalize num den (num.natAbs.gcd den) (Rat.normalize.dvd_num rfl) (Rat.normalize.dvd_den rfl)
      (Rat.normalize.den_nz den_nz rfl) (Rat.normalize.reduced den_nz rfl) := by
  rw [Rat.Frac.normalize_eq]
  unfold Rat.maybeNormalize
  split
  · exact over_num_den (Rat.mk' num den _ _)
  · refine (TrBase.Rat.over_eq _ _ _ _ den_nz (Rat.normalize.den_nz den_nz rfl) ?_).trans (over_num_den (Rat.mk' _ _ _ _))
    show num * (den / num.natAbs.gcd den : Nat) = num / num.natAbs.gcd den * den
    conv => rhs; rhs; rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right num.natAbs den), Nat.mul_comm, Int.natCast_mul]
    rw [← Int.mul_assoc, Int.ediv_mul_cancel (Rat.normalize.dvd_num rfl)]

theorem TrLaw.mkRat_eq_dite (num : Int) (den : Nat) : over num den =
    if den_nz : den = 0 then TrOv.Rat.mk' 0 1 Nat.one_ne_zero (Nat.coprime_one_right _) else TrOv.Rat.normalize num den den_nz := by
  split
  · next h => rw [h, Rat.Frac.mk'_eq]; exact TrBase.Rat.over_zero num
  · exact (Rat.Frac.normalize_eq _ _).symm

theorem TrLaw.Rat.nat_eq (n : Nat) :
    TrBase.Rat.nat n = TrOv.Rat.mk' (.ofNat n) 1 Nat.one_ne_zero (Nat.coprime_one_right _) :=
  (TrBase.Rat.nat_over n).trans (Rat.Frac.mk'_eq _ _ _ _).symm

@[instance_reducible] def TrOv.Rat.instNatCast : NatCast _root_.Rat := ⟨TrBase.Rat.nat⟩

theorem TrLaw.Rat.add_eq (a b : Rat) : TrOv.Rat.add a b =
    TrOv.Rat.normalize (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz) := by
  rw [Rat.Frac.normalize_eq]
  refine Eq.trans ?_ (TrBase.Rat.add_over _ _ _ _ a.den_nz b.den_nz)
  rw [over_num_den, over_num_den]

theorem TrLaw.Rat.mul_eq (a b : Rat) : TrOv.Rat.mul a b =
    TrOv.Rat.normalize (a.num * b.num) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz) := by
  rw [Rat.Frac.normalize_eq]
  refine Eq.trans ?_ (TrBase.Rat.mul_over _ _ _ _ a.den_nz b.den_nz)
  rw [over_num_den, over_num_den]

theorem TrLaw.Rat.neg_eq (a : Rat) : TrOv.Rat.neg a =
    TrOv.Rat.mk' (-a.num) a.den a.den_nz (by rw [Int.natAbs_neg]; exact a.reduced) := by
  rw [Rat.Frac.mk'_eq]
  refine Eq.trans ?_ (TrBase.Rat.neg_over _ _)
  rw [over_num_den]

theorem TrLaw.Rat.inv_eq (a : Rat) : TrOv.Rat.inv a =
    if h : a.num < 0 then
      TrOv.Rat.mk' (-a.den) a.num.natAbs (Nat.ne_of_gt (Int.natAbs_pos.2 (Int.ne_of_lt h))) (Int.natAbs_neg a.den ▸ a.reduced.symm)
    else if h : a.num > 0 then
      TrOv.Rat.mk' a.den a.num.natAbs (Nat.ne_of_gt (Int.natAbs_pos.2 (Int.ne_of_gt h))) a.reduced.symm
    else a := by
  have e : TrOv.Rat.inv a = over (a.num.sign * a.den) a.num.natAbs :=
    (congrArg TrOv.Rat.inv (over_num_den a)).symm.trans (TrBase.Rat.inv_over _ _ a.den_nz)
  split
  · next h => rw [Rat.Frac.mk'_eq, e, Int.sign_eq_neg_one_of_neg h, Int.neg_one_mul]
  · split
    · next h => rw [Rat.Frac.mk'_eq, e, Int.sign_eq_one_of_pos h, Int.one_mul]
    · next h k =>
      have z : a.num = 0 := Int.le_antisymm (Int.not_lt.1 k) (Int.not_lt.1 h)
      refine e.trans (Eq.trans ?_ (over_num_den a))
      rw [z]
      exact (TrBase.Rat.over_zero _).trans
        (TrBase.Rat.over_eq _ _ _ _ Nat.one_ne_zero a.den_nz ((Int.zero_mul _).trans (Int.zero_mul _).symm))

theorem TrLaw.Rat.pow_eq (q : Rat) (n : Nat) : TrOv.Rat.pow q n =
    TrOv.Rat.mk' (q.num ^ n) (q.den ^ n) (Nat.ne_of_gt (Nat.pow_pos (Nat.pos_of_ne_zero q.den_nz)))
      (by rw [Int.natAbs_pow]; exact q.reduced.pow _ _) := by
  rw [Rat.Frac.mk'_eq]
  refine Eq.trans ?_ (TrBase.Rat.pow_over _ _ q.den_nz n)
  rw [over_num_den]

theorem TrLaw.Rat.floor_eq_ite (a : Rat) : TrOv.Rat.floor a = if a.den = 1 then a.num else a.num / a.den := by
  refine (TrBase.Rat.floor_eq a).trans ?_
  split
  · next h => rw [h]; exact Int.ediv_one _
  · rfl

theorem TrLaw.Rat.ceil_eq_ite (a : Rat) : TrOv.Rat.ceil a = if a.den = 1 then a.num else a.num / a.den + 1 := by
  have e : TrOv.Rat.ceil a = -(-a.num / a.den) := by
    rw [TrBase.Rat.ceil_eq, TrBase.Rat.floor_eq, TrLaw.Rat.neg_eq, TrLaw.Rat.num_mk', TrLaw.Rat.den_mk']; rfl
  split
  · next h => rw [e, h]; exact (congrArg _ (Int.ediv_one _)).trans (Int.neg_neg _)
  · next h =>
    rw [e, Int.neg_ediv, ite_eq_right, Int.sign_natCast_of_ne_zero a.den_nz, Int.neg_sub, Int.sub_neg, Int.add_comm]
    exact fun k => h (Nat.eq_one_of_dvd_one (a.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd_left.1 k) (Nat.dvd_refl _)))

theorem Rat.Frac.ble_iff (a b : Rat) : ble a b = true ↔ a.num * b.den ≤ b.num * a.den := TrBase.Rat.ble_iff a b

theorem Rat.Frac.blt_iff (a b : Rat) : TrOv.Rat.blt a b = true ↔ a.num * b.den < b.num * a.den := by
  rw [TrBase.Rat.blt_iff, ← Int.not_le, ← Rat.Frac.ble_iff, Bool.not_eq_true]

theorem TrLaw.Rat.blt_eq (a b : Rat) : TrOv.Rat.blt a b =
    if a.num < 0 && 0 ≤ b.num then true
    else if a.num = 0 then decide (0 < b.num)
    else if 0 < a.num && b.num ≤ 0 then false
    else decide (a.num * b.den < b.num * a.den) := by
  have da : (0 : Int) < a.den := Int.natCast_pos.2 (Nat.pos_of_ne_zero a.den_nz)
  have db : (0 : Int) < b.den := Int.natCast_pos.2 (Nat.pos_of_ne_zero b.den_nz)
  refine Bool.eq_iff_iff.2 ((Rat.Frac.blt_iff a b).trans ?_)
  split
  · next h =>
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    exact iff_of_true (Int.lt_of_lt_of_le (Int.mul_neg_of_neg_of_pos h.1 db) (Int.mul_nonneg h.2 (Int.le_of_lt da))) rfl
  · split
    · next h =>
      rw [h, Int.zero_mul, decide_eq_true_eq]
      exact ⟨fun k => Int.pos_of_mul_pos_left k da, fun k => Int.mul_pos k da⟩
    · split
      · next h =>
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
        exact iff_of_false (Int.not_lt.2 (Int.le_trans (Int.mul_nonpos_of_nonpos_of_nonneg h.2 (Int.le_of_lt da))
          (Int.le_of_lt (Int.mul_pos h.1 db)))) Bool.false_ne_true
      · rw [decide_eq_true_eq]

theorem TrLaw.Rat.ble_eq (a b : Rat) : ble a b = !TrOv.Rat.blt b a := by
  cases h : ble a b
  · rw [(TrBase.Rat.blt_iff b a).2 h]; rfl
  · cases k : TrOv.Rat.blt b a
    · rfl
    · exact h.symm.trans ((TrBase.Rat.blt_iff b a).1 k)

theorem TrLaw.Rat.lt_eq (a b : Rat) : TrBase.Rat.lt a b = (TrOv.Rat.blt a b = true) :=
  propext ((TrBase.Rat.lt_iff a b).trans (TrBase.Rat.blt_iff a b).symm)

theorem TrLaw.Rat.le_eq (a b : Rat) : TrBase.Rat.le a b = (TrOv.Rat.blt b a = false) := by
  rw [propext (TrBase.Rat.le_iff a b), TrLaw.Rat.ble_eq, Bool.not_eq_true']

@[instance_reducible] def TrOv.Rat.instLT : LT _root_.Rat := ⟨TrBase.Rat.lt⟩
@[instance_reducible] def TrOv.Rat.instLE : LE _root_.Rat := ⟨TrBase.Rat.le⟩
@[instance_reducible] def TrOv.Rat.instMin : Min _root_.Rat := ⟨TrBase.Rat.min⟩
@[instance_reducible] def TrOv.Rat.instMax : Max _root_.Rat := ⟨TrBase.Rat.max⟩

theorem Rat.Frac.reflects {b : Bool} {p : Prop} (h : p ↔ b = true) : b.Reflects p := by
  cases b
  · exact fun k => Bool.false_ne_true (h.1 k)
  · exact h.2 rfl

@[instance_reducible] def TrOv.Rat.instDecidableLt (a b : _root_.Rat) : Decidable (TrBase.Rat.lt a b) :=
  ⟨TrOv.Rat.blt a b, Rat.Frac.reflects ((TrBase.Rat.lt_iff a b).trans (TrBase.Rat.blt_iff a b).symm)⟩
@[instance_reducible] def TrOv.Rat.instDecidableLe (a b : _root_.Rat) : Decidable (TrBase.Rat.le a b) :=
  ⟨ble a b, Rat.Frac.reflects (TrBase.Rat.le_iff a b)⟩

theorem TrLaw.Rat.min_eq (a b : Rat) :
    TrBase.Rat.min a b = @ite _ (TrBase.Rat.le a b) (TrOv.Rat.instDecidableLe a b) a b := by
  cases h : ble a b
  · rw [TrBase.Rat.min_false a b h, ite_eq_right fun k => Bool.false_ne_true (h.symm.trans ((TrBase.Rat.le_iff a b).1 k))]
  · rw [TrBase.Rat.min_true a b h, ite_eq_left ((TrBase.Rat.le_iff a b).2 h)]

theorem TrLaw.Rat.max_eq (a b : Rat) :
    TrBase.Rat.max a b = @ite _ (TrBase.Rat.le a b) (TrOv.Rat.instDecidableLe a b) b a := by
  cases h : ble a b
  · rw [TrBase.Rat.max_false a b h, ite_eq_right fun k => Bool.false_ne_true (h.symm.trans ((TrBase.Rat.le_iff a b).1 k))]
  · rw [TrBase.Rat.max_true a b h, ite_eq_left ((TrBase.Rat.le_iff a b).2 h)]

def TrOv.Rat.sub (a b : _root_.Rat) : _root_.Rat := TrOv.Rat.add a (TrOv.Rat.neg b)

theorem Rat.Frac.eq_iff (a b : Rat) : a = b ↔ (ble a b && ble b a) = true := by
  rw [Bool.and_eq_true, Rat.Frac.ble_iff, Rat.Frac.ble_iff]
  refine ⟨fun e => e ▸ ⟨Int.le_refl _, Int.le_refl _⟩, fun h => ?_⟩
  rw [← over_num_den a, TrBase.Rat.over_eq _ _ _ _ a.den_nz b.den_nz (Int.le_antisymm h.1 h.2), over_num_den]

def TrOv.instDecidableEqRat.decEq (x y : _root_.Rat) : Decidable (x = y) :=
  ⟨ble x y && ble y x, Rat.Frac.reflects (Rat.Frac.eq_iff x y)⟩

theorem TrOv.Rat.add_def (a b : _root_.Rat) : TrOv.Rat.add a b =
    TrOv.Rat.normalize (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz) := TrLaw.Rat.add_eq a b

theorem TrOv.Rat.mul_def (a b : _root_.Rat) : TrOv.Rat.mul a b =
    TrOv.Rat.normalize (a.num * b.num) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz) := TrLaw.Rat.mul_eq a b

theorem TrOv.Rat.sub_def (a b : _root_.Rat) : TrOv.Rat.sub a b =
    TrOv.Rat.normalize (a.num * b.den - b.num * a.den) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz) := by
  rw [Rat.Frac.normalize_eq, Int.sub_eq_add_neg, ← Int.neg_mul]
  refine Eq.trans ?_ (TrBase.Rat.add_over _ _ _ _ a.den_nz b.den_nz)
  exact (congrArg (TrOv.Rat.add · _) (over_num_den a).symm).trans
    (congrArg (TrOv.Rat.add _) ((congrArg TrOv.Rat.neg (over_num_den b).symm).trans (TrBase.Rat.neg_over _ _)))

theorem TrOv.Rat.inv_intCast_den_of_pos {a : Int} (ha0 : 0 < a) : ((a : _root_.Rat)⁻¹.den : Int) = a := by
  rw [Rat.den_inv, Rat.num_intCast, ite_eq_right (Int.ne_of_gt ha0)]
  exact Int.natAbs_of_nonneg (Int.le_of_lt ha0)

/-! Lean's own clauses, for proofs that unfold by name -/

theorem TrOv.Rat.«add.eq_1» (a b : _root_.Rat) : a.add b =
    if hg : a.den.gcd b.den = 1 then
      have den_nz := Rat.add._proof_1 a b
      have reduced := Rat.add._proof_2 a b hg
      { num := a.num * b.den + b.num * a.den, den := a.den * b.den, den_nz := den_nz, reduced := reduced }
    else
      let den := a.den / a.den.gcd b.den * b.den
      let num := a.num * ↑(b.den / a.den.gcd b.den) + b.num * ↑(a.den / a.den.gcd b.den)
      let g1 := num.natAbs.gcd (a.den.gcd b.den)
      have den_nz := Rat.add._proof_3 a b
      have e := Rat.add._proof_4 a b
      Rat.maybeNormalize num den g1 (Rat.normalize.dvd_num e) (Rat.normalize.dvd_den e) (Rat.normalize.den_nz den_nz e)
        (Rat.normalize.reduced den_nz e) := by
  refine (_root_.Rat.add_def a b).trans (Eq.symm ?_)
  dsimp only; split
  · exact Rat.mk_eq_normalize ..
  · have : a.den.gcd b.den ≠ 0 := Nat.gcd_ne_zero_left a.den_nz
    rw [Rat.maybeNormalize_eq_normalize _ _ _ _ (Int.ofNat_dvd_left.2 <| Nat.gcd_dvd_left ..)
        (Nat.dvd_trans (Nat.gcd_dvd_right ..) <| Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.dvd_mul_left ..)),
      ← Rat.normalize_mul_right _ this]; congr 1
    · simp only [Int.add_mul, Int.mul_assoc, Int.ofNat_mul_ofNat,
        Nat.div_mul_cancel (Nat.gcd_dvd_left ..), Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
    · rw [Nat.mul_right_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]

theorem TrOv.Rat.«sub.eq_1» (a b : _root_.Rat) : a.sub b =
    if hg : a.den.gcd b.den = 1 then
      have den_nz := Rat.add._proof_1 a b
      have reduced := Rat.sub._proof_1 a b hg
      { num := a.num * b.den - b.num * a.den, den := a.den * b.den, den_nz := den_nz, reduced := reduced }
    else
      let den := a.den / a.den.gcd b.den * b.den
      let num := a.num * ↑(b.den / a.den.gcd b.den) - b.num * ↑(a.den / a.den.gcd b.den)
      let g1 := num.natAbs.gcd (a.den.gcd b.den)
      have den_nz := Rat.add._proof_3 a b
      have e := Rat.sub._proof_2 a b
      Rat.maybeNormalize num den g1 (Rat.normalize.dvd_num e) (Rat.normalize.dvd_den e) (Rat.normalize.den_nz den_nz e)
        (Rat.normalize.reduced den_nz e) := by
  refine (_root_.Rat.sub_def a b).trans (Eq.symm ?_)
  dsimp only; split
  · exact Rat.mk_eq_normalize ..
  · have : a.den.gcd b.den ≠ 0 := Nat.gcd_ne_zero_left a.den_nz
    rw [Rat.maybeNormalize_eq_normalize _ _ _ _ (Int.ofNat_dvd_left.2 <| Nat.gcd_dvd_left ..)
        (Nat.dvd_trans (Nat.gcd_dvd_right ..) <| Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.dvd_mul_left ..)),
      ← Rat.normalize_mul_right _ this]; congr 1
    · simp only [Int.sub_mul, Int.mul_assoc, ← Int.natCast_mul,
        Nat.div_mul_cancel (Nat.gcd_dvd_left ..), Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
    · rw [Nat.mul_right_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]

theorem TrOv.Rat.«mul.eq_1» (a b : _root_.Rat) : a.mul b =
    { num := a.num.divExact (a.num.natAbs.gcd b.den) (Rat.mul._proof_1 a b) *
        b.num.divExact (b.num.natAbs.gcd a.den) (Rat.mul._proof_2 a b)
      den := a.den.divExact (b.num.natAbs.gcd a.den) (Rat.mul._proof_4 a b) *
        b.den.divExact (a.num.natAbs.gcd b.den) (Rat.mul._proof_5 a b)
      den_nz := Rat.mul._proof_6 a b, reduced := Rat.mul._proof_3 a b } := by
  refine (_root_.Rat.mul_def a b).trans (Eq.symm ?_)
  have H1 : a.num.natAbs.gcd b.den ≠ 0 := Nat.gcd_ne_zero_right b.den_nz
  have H2 : b.num.natAbs.gcd a.den ≠ 0 := Nat.gcd_ne_zero_right a.den_nz
  simp only [Int.divExact_eq_tdiv, Nat.divExact_eq_div]
  rw [Rat.mk_eq_normalize, ← Rat.normalize_mul_right _ (Nat.mul_ne_zero H1 H2)]; congr 1
  · rw [Int.natCast_mul, ← Int.mul_assoc, Int.mul_right_comm (Int.tdiv ..),
      Int.tdiv_mul_cancel (Int.ofNat_dvd_left.2 <| Nat.gcd_dvd_left ..), Int.mul_assoc,
      Int.tdiv_mul_cancel (Int.ofNat_dvd_left.2 <| Nat.gcd_dvd_left ..)]
  · rw [← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_right_comm (_/_),
      Nat.div_mul_cancel (Nat.gcd_dvd_right ..), Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]

/-- names all that is replaced, for a dump that lacks it -/
noncomputable def TrBase.Rat.replaced := (@Rat.pow, @Rat.blt, @Rat.floor, @Rat.ceil, @Rat.rec.{1}, @Rat.casesOn.{1}, @Rat.recOn.{1}, @Rat.noConfusion.{1},
  @Rat.mk'.noConfusion.{1}, Rat.instLT, Rat.instLE, Rat.instMin, Rat.instMax, @Rat.instDecidableLt, @Rat.instDecidableLe, @instDecidableEqRat)
