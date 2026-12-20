-- Copyright (c) 2016 Jeremy Avigad. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jeremy Avigad, Leonardo de Moura
--
-- The integers, with addition, multiplication, and subtraction.
-- Copyright (c) 2016 Jeremy Avigad. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jeremy Avigad, Mario Carneiro
-- Copyright (c) 2016 Jeremy Avigad. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jeremy Avigad, Mario Carneiro, Kim Morrison, Markus Himmel
-- Copyright (c) 2016 Jeremy Avigad. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jeremy Avigad, Deniz Aydin, Floris van Doorn, Mario Carneiro
-- Copyright (c) 2024 Lean FRO. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kim Morrison
-- Modified by Anthropic, 2026-12-13
import Init
/-! Lean's `Int` as the sealed ℤ of differences. The axioms aren't assumed: NAMES.tsv maps each to what the library's Base proves.
`TrSoft.W.X` says where antt takes Lean's step at `X` by itself. Elsewhere the step goes along the law `TrLaw.…`. -/
set_option autoImplicit false
open Int (ofNat negSucc negOfNat subNatNat)
open Nat (succ modCore)

def TrSoft.sealedInt := ()
def TrSoft.atConstructor.Int.negOfNat := ()
def TrSoft.atConstructor.Int.neg := ()
def TrSoft.atConstructor.Arith.up := ()
def TrSoft.atConstructor.Arith.down := ()
def TrSoft.always.Int.natAbs := ()
def TrSoft.atConstructor.Int.toNat := ()
def TrSoft.always.Int.sign := ()
def TrSoft.always.Int.ediv := ()
def TrSoft.atNumerals.Int.subNatNat := ()
def TrSoft.atNumerals.Int.add := ()
def TrSoft.atNumerals.Int.mul := ()
def TrSoft.atNumerals.Int.emod := ()
def TrSoft.atNumerals.Int.pow := ()
def TrSoft.atNumerals.Int.beq' := ()
def TrSoft.atNumerals.Int.ble' := ()
def TrSoft.atNumerals.Int.blt' := ()

axiom TrLaw.Int.negOfNat_eq_rec (n : Nat) : negOfNat n = n.rec (motive := fun _ => Int) (ofNat 0) fun m _ => negSucc m
axiom TrLaw.Int.neg_eq_rec (n : Int) : Int.neg n = n.rec (motive := fun _ => Int) negOfNat fun m => ofNat (succ m)
axiom TrLaw.Int.toNat_eq_rec (n : Int) : Int.toNat n = n.rec (motive := fun _ => Nat) (fun m => m) fun _ => 0
axiom TrLaw.Int.subNatNat_eq_rec (m n : Nat) :
  subNatNat m n = (n.sub m).rec (motive := fun _ => Int) (ofNat (m.sub n)) fun k _ => negSucc k
axiom TrLaw.Int.add_eq_rec (m n : Int) : Int.add m n = m.rec (motive := fun _ => Int)
  (fun a => n.rec (motive := fun _ => Int) (fun b => ofNat (a.add b)) fun b => subNatNat a (succ b))
  fun a => n.rec (motive := fun _ => Int) (fun b => subNatNat b (succ a)) fun b => negSucc (succ (a.add b))
axiom TrLaw.Int.mul_eq_rec (m n : Int) : Int.mul m n = m.rec (motive := fun _ => Int)
  (fun a => n.rec (motive := fun _ => Int) (fun b => ofNat (a.mul b)) fun b => negOfNat (a.mul (succ b)))
  fun a => n.rec (motive := fun _ => Int) (fun b => negOfNat ((succ a).mul b)) fun b => ofNat ((succ a).mul (succ b))
axiom TrLaw.Int.beq'_eq_rec (x y : Int) : Int.beq' x y = x.rec (motive := fun _ => Bool)
  (fun a => y.rec (motive := fun _ => Bool) (fun b => a.beq b) fun _ => false)
  fun a => y.rec (motive := fun _ => Bool) (fun _ => false) fun b => a.beq b
axiom TrLaw.Int.ble'_eq_rec (x y : Int) : Int.ble' x y = x.rec (motive := fun _ => Bool)
  (fun a => y.rec (motive := fun _ => Bool) (fun b => a.ble b) fun _ => false)
  fun a => y.rec (motive := fun _ => Bool) (fun _ => true) fun b => b.ble a

axiom TrBase.Int.blt_core (x y : Int) : Int.blt' x y = x.rec (motive := fun _ => Bool)
  (fun a => y.rec (motive := fun _ => Bool) (fun b => (succ a).ble b) fun _ => false)
  fun a => y.rec (motive := fun _ => Bool) (fun _ => true) fun b => (succ b).ble a
axiom TrBase.Int.emod_core (x y : Int) : Int.emod x y = x.rec (motive := fun _ => Int)
  (fun m => ofNat (modCore m y.natAbs)) fun m => subNatNat y.natAbs (succ (modCore m y.natAbs))
axiom TrBase.Int.pow_core (x : Int) (n : Nat) : Int.pow x n = x.rec (motive := fun _ => Int) (fun m => ofNat (m.pow n))
  fun m => (modCore n 2).rec (motive := fun _ => Int) (ofNat ((succ m).pow n)) fun _ _ => (ofNat ((succ m).pow n)).neg
axiom TrBase.Int.le_of_sub (a b : Int) (n : Nat) (h : b.add a.neg = ofNat n) : Int.le a b
axiom TrBase.Int.sub_of_le (a b : Int) (h : Int.le a b) : ofNat (b.add a.neg).toNat = b.add a.neg

theorem TrLaw.Int.blt'_eq_rec (x y : Int) : Int.blt' x y = x.rec (motive := fun _ => Bool)
    (fun a => y.rec (motive := fun _ => Bool) (fun b => a.blt b) fun _ => false)
    fun a => y.rec (motive := fun _ => Bool) (fun _ => true) fun b => b.blt a := TrBase.Int.blt_core x y

theorem TrLaw.Int.emod_eq_rec (x y : Int) : Int.emod x y = x.rec (motive := fun _ => Int)
    (fun m => ofNat (m % y.natAbs)) fun m => subNatNat y.natAbs (succ (m % y.natAbs)) :=
  (TrBase.Int.emod_core x y).trans (congrArg (fun f : Nat → Nat => x.rec (motive := fun _ => Int)
    (fun m => ofNat (f m)) fun m => subNatNat y.natAbs (succ (f m))) (funext fun m => Nat.modCore_eq_mod m y.natAbs))

theorem Int.natRec_eq_ite (k : Nat) (a b : Int) :
    k.rec (motive := fun _ => Int) a (fun _ _ => b) = if k = 0 then a else b := by cases k <;> rfl

theorem TrLaw.Int.pow_eq_rec (x : Int) (n : Nat) : Int.pow x n = x.rec (motive := fun _ => Int) (fun m => ofNat (m ^ n))
    fun m => if n % 2 = 0 then ofNat (succ m ^ n) else -ofNat (succ m ^ n) :=
  (TrBase.Int.pow_core x n).trans (congrArg (fun f : Nat → Int => x.rec (motive := fun _ => Int) (fun m => ofNat (m ^ n)) f)
    (funext fun m => (congrArg (Nat.rec (motive := fun _ => Int) (ofNat ((succ m).pow n)) fun _ _ => (ofNat ((succ m).pow n)).neg)
      (Nat.modCore_eq_mod n 2)).trans (Int.natRec_eq_ite _ _ _)))

theorem TrLaw.Int.le_eq_nonNeg (a b : Int) : Int.le a b = Int.NonNeg (b - a) := propext
  ⟨fun h => Eq.rec (motive := fun x _ => Int.NonNeg x) (Int.NonNeg.mk _) (TrBase.Int.sub_of_le a b h),
   fun h => Int.NonNeg.rec (motive := fun x _ => b.add a.neg = x → Int.le a b) (fun n e => TrBase.Int.le_of_sub a b n e) h rfl⟩

/-! The laws at constructors -/
theorem TrLaw.Int.add_ofNat_ofNat (a b : Nat) : Int.add (ofNat a) (ofNat b) = ofNat (a + b) := TrLaw.Int.add_eq_rec _ _
theorem TrLaw.Int.add_ofNat_negSucc (a b : Nat) : Int.add (ofNat a) (negSucc b) = subNatNat a (succ b) := TrLaw.Int.add_eq_rec _ _
theorem TrLaw.Int.add_negSucc_ofNat (a b : Nat) : Int.add (negSucc a) (ofNat b) = subNatNat b (succ a) := TrLaw.Int.add_eq_rec _ _
theorem TrLaw.Int.add_negSucc_negSucc (a b : Nat) : Int.add (negSucc a) (negSucc b) = negSucc (succ (a + b)) := TrLaw.Int.add_eq_rec _ _
theorem TrLaw.Int.mul_ofNat_ofNat (a b : Nat) : Int.mul (ofNat a) (ofNat b) = ofNat (a * b) := TrLaw.Int.mul_eq_rec _ _
theorem TrLaw.Int.mul_ofNat_negSucc (a b : Nat) : Int.mul (ofNat a) (negSucc b) = negOfNat (a * succ b) := TrLaw.Int.mul_eq_rec _ _
theorem TrLaw.Int.mul_negSucc_ofNat (a b : Nat) : Int.mul (negSucc a) (ofNat b) = negOfNat (succ a * b) := TrLaw.Int.mul_eq_rec _ _
theorem TrLaw.Int.mul_negSucc_negSucc (a b : Nat) : Int.mul (negSucc a) (negSucc b) = ofNat (succ a * succ b) := TrLaw.Int.mul_eq_rec _ _
theorem TrLaw.Int.beq'_ofNat_ofNat (a b : Nat) : Int.beq' (ofNat a) (ofNat b) = a.beq b := TrLaw.Int.beq'_eq_rec _ _
theorem TrLaw.Int.beq'_ofNat_negSucc (a b : Nat) : Int.beq' (ofNat a) (negSucc b) = false := TrLaw.Int.beq'_eq_rec _ _
theorem TrLaw.Int.beq'_negSucc_ofNat (a b : Nat) : Int.beq' (negSucc a) (ofNat b) = false := TrLaw.Int.beq'_eq_rec _ _
theorem TrLaw.Int.beq'_negSucc_negSucc (a b : Nat) : Int.beq' (negSucc a) (negSucc b) = a.beq b := TrLaw.Int.beq'_eq_rec _ _
theorem TrLaw.Int.ble'_ofNat_ofNat (a b : Nat) : Int.ble' (ofNat a) (ofNat b) = a.ble b := TrLaw.Int.ble'_eq_rec _ _
theorem TrLaw.Int.ble'_ofNat_negSucc (a b : Nat) : Int.ble' (ofNat a) (negSucc b) = false := TrLaw.Int.ble'_eq_rec _ _
theorem TrLaw.Int.ble'_negSucc_ofNat (a b : Nat) : Int.ble' (negSucc a) (ofNat b) = true := TrLaw.Int.ble'_eq_rec _ _
theorem TrLaw.Int.ble'_negSucc_negSucc (a b : Nat) : Int.ble' (negSucc a) (negSucc b) = b.ble a := TrLaw.Int.ble'_eq_rec _ _
theorem TrLaw.Int.blt'_ofNat_ofNat (a b : Nat) : Int.blt' (ofNat a) (ofNat b) = a.blt b := TrLaw.Int.blt'_eq_rec _ _
theorem TrLaw.Int.blt'_ofNat_negSucc (a b : Nat) : Int.blt' (ofNat a) (negSucc b) = false := TrLaw.Int.blt'_eq_rec _ _
theorem TrLaw.Int.blt'_negSucc_ofNat (a b : Nat) : Int.blt' (negSucc a) (ofNat b) = true := TrLaw.Int.blt'_eq_rec _ _
theorem TrLaw.Int.blt'_negSucc_negSucc (a b : Nat) : Int.blt' (negSucc a) (negSucc b) = b.blt a := TrLaw.Int.blt'_eq_rec _ _
theorem TrLaw.Int.emod_at_ofNat (m : Nat) (y : Int) : Int.emod (ofNat m) y = ofNat (m % y.natAbs) := TrLaw.Int.emod_eq_rec _ _
theorem TrLaw.Int.emod_at_negSucc (m : Nat) (y : Int) :
    Int.emod (negSucc m) y = subNatNat y.natAbs (succ (m % y.natAbs)) := TrLaw.Int.emod_eq_rec _ _
theorem TrLaw.Int.pow_at_ofNat (m n : Nat) : Int.pow (ofNat m) n = ofNat (m ^ n) := TrLaw.Int.pow_eq_rec _ _
theorem TrLaw.Int.pow_at_negSucc (m n : Nat) :
    Int.pow (negSucc m) n = if n % 2 = 0 then ofNat (succ m ^ n) else -ofNat (succ m ^ n) := TrLaw.Int.pow_eq_rec _ _

/-! The tests, the least and the greatest -/
axiom TrBase.Int.beq_iff (a b : Int) : Int.beq' a b = true ↔ a = b
axiom TrBase.Int.ble_iff (a b : Int) : Int.ble' a b = true ↔ Int.le a b
axiom TrBase.Int.blt_iff (a b : Int) : Int.blt' a b = true ↔ Int.le (a.add (ofNat 1)) b

theorem Bool.reflects_of_iff {b : Bool} {p : Prop} (h : b = true ↔ p) : b.Reflects p :=
  b.rec (motive := fun b => (b = true ↔ p) → b.Reflects p) (fun h hp => Bool.noConfusion (h.2 hp)) (fun h => h.1 rfl) h

noncomputable section
def TrOv.Int.decEq (a b : Int) : Decidable (a = b) := ⟨a.beq' b, Bool.reflects_of_iff (TrBase.Int.beq_iff a b)⟩
def TrOv.Int.decLe (a b : Int) : Decidable (a ≤ b) := ⟨a.ble' b, Bool.reflects_of_iff (TrBase.Int.ble_iff a b)⟩
def TrOv.Int.decLt (a b : Int) : Decidable (a < b) := ⟨a.blt' b, Bool.reflects_of_iff (TrBase.Int.blt_iff a b)⟩

def TrBase.Int.min (a b : Int) : Int := @ite _ _ (TrOv.Int.decLe a b) a b
def TrBase.Int.max (a b : Int) : Int := @ite _ _ (TrOv.Int.decLe a b) b a
def TrSoft.atNumerals.TrBase.Int.min := ()
def TrSoft.atNumerals.TrBase.Int.max := ()
axiom TrBase.Int.min_core (a b : Int) : TrBase.Int.min a b = (a.ble' b).rec (motive := fun _ => Int) b a
axiom TrBase.Int.max_core (a b : Int) : TrBase.Int.max a b = (a.ble' b).rec (motive := fun _ => Int) a b
theorem Int.decide_rec_eq_ite {p : Prop} (d : Decidable p) (a b : Int) :
    d.decide.rec (motive := fun _ => Int) b a = @ite _ p d a b := by cases d <;> rfl
theorem TrLaw.Int.min_eq_ite (a b : Int) : TrBase.Int.min a b = @ite _ _ (TrOv.Int.decLe a b) a b :=
  (TrBase.Int.min_core a b).trans (Int.decide_rec_eq_ite (TrOv.Int.decLe a b) a b)
theorem TrLaw.Int.max_eq_ite (a b : Int) : TrBase.Int.max a b = @ite _ _ (TrOv.Int.decLe a b) b a :=
  (TrBase.Int.max_core a b).trans (Int.decide_rec_eq_ite (TrOv.Int.decLe a b) b a)
@[reducible] def TrOv.Int.instMin : Min Int := ⟨TrBase.Int.min⟩
@[reducible] def TrOv.Int.instMax : Max Int := ⟨TrBase.Int.max⟩

/-! Proofs that went by Lean's clauses -/
axiom TrBase.Int.emod_nonneg (a b : Int) (h : b ≠ 0) : Int.le 0 (a % b)
axiom TrBase.Int.emod_lt_of_pos (a b : Int) (h : Int.le (0 + 1) b) : Int.le (a % b + 1) b
axiom TrBase.Int.emod_lt_of_neg (a b : Int) (h : Int.le (b + 1) 0) : Int.le (a % b + 1) (-b)
axiom TrBase.Int.ofNat_nonneg (n : Nat) : Int.le 0 n

theorem TrOv.Int.emod_nonneg (a : Int) {b : Int} (h : b ≠ 0) : 0 ≤ a % b := TrBase.Int.emod_nonneg a b h
theorem TrOv.Int.emod_lt_of_pos (a : Int) {b : Int} (H : 0 < b) : a % b < b := TrBase.Int.emod_lt_of_pos a b H
theorem TrOv.Int.emod_lt_of_neg (a : Int) {b : Int} (H : b < 0) : a % b < -b := TrBase.Int.emod_lt_of_neg a b H
theorem TrOv.Int.natCast_nonneg (n : Nat) : 0 ≤ (n : Int) := TrBase.Int.ofNat_nonneg n
theorem TrOv.Int.beq'_eq (a b : Int) : (a.beq' b = true) = (a = b) := propext (TrBase.Int.beq_iff a b)
theorem TrOv.Int.ble'_eq_true (a b : Int) : (a.ble' b = true) = (a ≤ b) := propext (TrBase.Int.ble_iff a b)
theorem TrOv.Int.blt'_eq_true (a b : Int) : (a.blt' b = true) = (a < b) := propext (TrBase.Int.blt_iff a b)
