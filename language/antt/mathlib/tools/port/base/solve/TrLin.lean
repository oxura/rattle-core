-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import TrRing
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Algebra.Order.Field.Basic
/-! Linear arithmetic over ordered rings and fields: a combination of the facts is sought by elimination, then checked. -/
set_option autoImplicit false
universe u

/-- Both facts, to be multiplied. By hand in base. -/
axiom TrBase.Times (p q : Prop) : Prop
axiom TrBase.Times.out {p q : Prop} (h : TrBase.Times p q) : p ∧ q
axiom TrBase.times {p q : Prop} (hp : p) (hq : q) : TrBase.Times p q

noncomputable section
namespace Solver
open Nf

inductive Fact where
  | le (a b : Expr) | lt (a b : Expr) | eq (a b : Expr) | and (p q : Fact) | times (p q : Fact) | no | yes

def Fact.says {α : Type u} [CommSemiring α] [LE α] [LT α] (X : More α) (ρ : List α) (σ : List Nat) (f : Fact) : Prop :=
  f.rec (fun a b => a.run X ρ σ ≤ b.run X ρ σ) (fun a b => a.run X ρ σ < b.run X ρ σ) (fun a b => a.run X ρ σ = b.run X ρ σ)
    (fun _ _ p q => p ∧ q) (fun _ _ p q => TrBase.Times p q) False True

/-- 0 = p, 0 ≤ p or 0 < p, by r = 0, 1, 2. -/
inductive Signs where
  | nil | cons (r : Nat) (p : Nf) (rest : Signs)
/-- Sums, each with the combination of the facts that gives it. -/
inductive Rows where
  | nil | cons (p k : Nf) (rest : Rows)

def gap (F : Flags) (a b : Expr) : Nf := (b.sub a).norm F
def Signs.append (s t : Signs) : Signs := s.rec t fun r p _ ih => .cons r p ih
def Signs.scale (F : Flags) (r : Nat) (p : Nf) (s t : Signs) : Signs :=
  s.rec t fun r' p' _ ih => .cons (pick (Nat.ble r r') r r') (mul F p p') ih
def Signs.mul (F : Flags) (s t : Signs) : Signs := s.rec .nil fun r p _ ih => Signs.scale F r p t ih
def Fact.signs (F : Flags) (f : Fact) : Signs :=
  f.rec (fun a b => .cons 1 (gap F a b) .nil) (fun a b => .cons 2 (gap F a b) .nil) (fun a b => .cons 0 (gap F a b) .nil)
    (fun _ _ s t => s.append t) (fun _ _ s t => Signs.mul F s t) (.cons 2 zero .nil) .nil
def Signs.sign (s : Signs) : Nat → Nat := s.rec (fun _ => 0) fun r _ _ ih i => i.rec r fun j _ => ih j
def Signs.sum (s : Signs) : Nat → Nf := s.rec (fun _ => zero) fun _ p _ ih i => i.rec p fun j _ => ih j

def index (m : Nf) : Nat := m.onVar (fun i => i) 0
/-- The sum of the facts by the coefficients k. -/
def total (F : Flags) (s : Signs) (k : Nf) : Nf :=
  k.rec zero zero (fun _ => zero) (fun _ => zero) (fun _ _ => zero)
    (fun c m _ _ ih => add F (scale F c one (s.sum (index m))) ih) (fun _ _ _ _ _ _ => zero)
/-- The sign of that sum: 1 or 2, or 0 if an inequality is taken negatively. -/
def strength (s : Signs) (k : Nf) : Nat :=
  k.rec 1 1 (fun _ => 1) (fun _ => 1) (fun _ _ => 1)
    (fun c m _ _ ih => pick (Nat.beq (s.sign (index m)) 0) ih (pick (both (Nat.beq c.n 0) (Nat.ble 1 ih))
      (pick (both (Nat.ble 2 (s.sign (index m))) (both (Nat.ble 1 c.p) (Nat.ble 1 c.d))) 2 ih) 0))
    (fun _ _ _ _ _ _ => 1)
def negative (t : Nf) : Bool :=
  t.onTerm (fun c m r => both (m.is 1) (both (r.is 0) (both (Nat.beq c.p 0) (both (Nat.ble 1 c.n) (Nat.ble 1 c.d))))) false
def absurdSum (r : Nat) (t : Nf) : Bool := pick (t.is 0) (Nat.ble 2 r) (both (Nat.ble 1 r) (negative t))
def check (F : Flags) (s : Signs) (k : Nf) : Bool := absurdSum (strength s k) (total F s k)

def coeff (m t : Nf) : Co :=
  t.rec (.of 0) (.of 0) (fun _ => .of 0) (fun _ => .of 0) (fun _ _ => .of 0)
    (fun c m' _ _ ih => byOrd (m.cmp m') ih c (.of 0)) (fun _ _ _ _ _ _ => .of 0)
def Signs.rows (s : Signs) : Nat → Rows := s.rec (fun _ => .nil) fun _ p _ ih i => .cons p (term (.of 1) (var i) zero) (ih (i + 1))
def Signs.size (s : Signs) : Nat := s.rec 0 fun _ _ _ ih => ih + 1
def cross (F : Flags) (a b : Co) (s t : Nf) : Nf := add F (scale F a one t) (scale F (b.mul .minus) one s)
def rid (F : Flags) (a : Co) (p k p' k' : Nf) (b : Co) (rest : Rows) : Rows :=
  pick b.isZero (.cons p' k' rest) (.cons (cross F a b p p') (cross F a b k k') rest)
def Rows.without (F : Flags) (a : Co) (m p k : Nf) (rows : Rows) : Rows :=
  rows.rec .nil fun p' k' _ ih => rid F a p k p' k' (coeff m p') ih
def tries (F : Flags) (s : Signs) (k : Nf) : Bool := pick (check F s k) true (check F s (neg F k))
def search (F : Flags) (s : Signs) (fuel : Nat) : Rows → Bool :=
  fuel.rec (fun _ => false) fun _ ih rows => rows.rec false fun p k rest _ =>
    p.onTerm (fun a m _ => pick (m.is 1) (pick (tries F s k) true (ih rest)) (ih (rest.without F a m p k)))
      (pick (tries F s k) true (ih rest))
def refutes (F : Flags) (s : Signs) : Bool := search F s s.size (s.rows 0)
def follows (F : Flags) (h g : Fact) : Bool :=
  g.rec (fun a b => refutes F (.cons 2 (gap F b a) (h.signs F))) (fun a b => refutes F (.cons 1 (gap F b a) (h.signs F)))
    (fun a b => both (refutes F (.cons 2 (gap F b a) (h.signs F))) (refutes F (.cons 2 (gap F a b) (h.signs F))))
    (fun _ _ p q => both p q) (fun _ _ _ _ => false) (refutes F (h.signs F)) true

variable {α : Type u} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] {F : Flags} {M : Model α}
def Sign (r : Nat) (x : α) : Prop := (r = 0 → x = 0) ∧ 0 ≤ x ∧ (2 ≤ r → 0 < x)
def Signs.Hold (M : Model α) : Signs → Prop
  | .nil => True
  | .cons r p s => Sign r (M.val p) ∧ s.Hold M
structure Ordered (F : Flags) (M : Model α) : Prop where
  laws : Laws F M
  ring : F.ring = true
  μ : M.μ = -1
  nonneg : ∀ d, 0 ≤ M.ι d
  pos : ∀ d, 1 ≤ d → 0 < M.ι d

omit [IsStrictOrderedRing α] in
theorem hold_append {s t : Signs} (hs : s.Hold M) (ht : t.Hold M) : (s.append t).Hold M := by
  induction s with
  | nil => exact ht
  | cons r p s ih => exact ⟨hs.1, ih hs.2⟩
theorem sign_mul {r r' : Nat} {x y : α} (hx : Sign r x) (hy : Sign r' y) : Sign (pick (Nat.ble r r') r r') (x * y) := by
  refine pick_ind (Sign · _) (fun e => ?_) fun e => ?_
  · exact ⟨fun z => by rw [hx.1 z, zero_mul], mul_nonneg hx.2.1 hy.2.1,
      fun z => mul_pos (hx.2.2 z) (hy.2.2 (z.trans (Nat.le_of_ble_eq_true e)))⟩
  · have : r' ≤ r := (Nat.le_total r' r).resolve_right (fun l => by rw [Nat.ble_eq_true_of_le l] at e; exact nomatch e)
    exact ⟨fun z => by rw [hy.1 z, mul_zero], mul_nonneg hx.2.1 hy.2.1, fun z => mul_pos (hx.2.2 (z.trans this)) (hy.2.2 z)⟩
theorem hold_mul (h : Laws F M) {s t : Signs} (hs : s.Hold M) (ht : t.Hold M) : (Signs.mul F s t).Hold M := by
  induction s with
  | nil => trivial
  | cons r p s ih =>
    have k := ih hs.2
    show (Signs.scale F r p t (Signs.mul F s t)).Hold M
    generalize Signs.mul F s t = w at k
    clear ih
    induction t with
    | nil => exact k
    | cons r' p' t ih => exact ⟨by rw [val_mul h]; exact sign_mul hs.1 ht.1, ih ht.2⟩
omit [IsStrictOrderedRing α] in
theorem hold_nth {s : Signs} (hs : s.Hold M) (i : Nat) : Sign (s.sign i) (M.val (s.sum i)) := by
  induction s generalizing i with
  | nil => exact ⟨fun _ => rfl, le_rfl, nofun⟩
  | cons r p s ih => cases i with
    | zero => exact hs.1
    | succ i => exact ih hs.2 i
theorem total_sign (o : Ordered F M) {s : Signs} (hs : s.Hold M) (k : Nf) :
    (1 ≤ strength s k → 0 ≤ M.val (total F s k)) ∧ (2 ≤ strength s k → 0 < M.val (total F s k)) := by
  induction k with
  | term c m r _ ih =>
    have e : M.val (total F s (term c m r)) = M.co c * M.val (s.sum (index m)) + M.val (total F s r) :=
      (val_add o.laws _ (total F s r)).trans (by rw [val_scale o.laws, val_one, mul_one])
    have x := hold_nth hs (index m)
    rw [e]
    refine pick_ind (fun n => (1 ≤ n → _) ∧ (2 ≤ n → _)) (fun z => ?_) fun _ => ?_
    · rw [x.1 (Nat.eq_of_beq_eq_true z), mul_zero, zero_add]; exact ih
    refine pick_ind (fun n => (1 ≤ n → _) ∧ (2 ≤ n → _)) (fun z => ?_) fun _ => ⟨nofun, nofun⟩
    have z := both_true z
    have hc : M.co c = c.p * M.ι c.d := by simp [Model.co, Nat.eq_of_beq_eq_true z.1]
    have a := mul_nonneg (mul_nonneg (Nat.cast_nonneg' c.p) (o.nonneg c.d)) x.2.1
    have b := ih.1 (Nat.le_of_ble_eq_true z.2)
    rw [hc]
    refine pick_ind (fun n => (1 ≤ n → _) ∧ (2 ≤ n → _)) (fun y => ⟨fun _ => add_nonneg a b, fun _ => ?_⟩) fun _ =>
      ⟨fun _ => add_nonneg a b, fun l => add_pos_of_nonneg_of_pos a (ih.2 l)⟩
    have y := both_true y; have y' := both_true y.2
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (Nat.cast_pos'.2 (Nat.le_of_ble_eq_true y'.1)) (o.pos _ (Nat.le_of_ble_eq_true y'.2)))
      (x.2.2 (Nat.le_of_ble_eq_true y.1))) b
  | _ => exact ⟨fun _ => le_rfl, fun l => absurd l (by decide : ¬ 2 ≤ 1)⟩
theorem val_negative (o : Ordered F M) {t : Nf} (h : negative t = true) : M.val t < 0 := by
  cases t with
  | term c m r =>
    have h := both_true h; have h2 := both_true h.2; have h3 := both_true h2.2; have h4 := both_true h3.2
    cases is_one h.1; cases is_zero h2.1
    have : M.val (term c one zero) = -(c.n * M.ι c.d) := by simp [Model.val, Model.co, Nat.eq_of_beq_eq_true h3.1, o.μ]
    rw [this]
    exact neg_neg_of_pos (mul_pos (Nat.cast_pos'.2 (Nat.le_of_ble_eq_true h4.1)) (o.pos _ (Nat.le_of_ble_eq_true h4.2)))
  | _ => exact nomatch h
theorem check_false (o : Ordered F M) {s : Signs} (hs : s.Hold M) (k : Nf) : check F s k ≠ true := by
  have t := total_sign o hs k
  refine pick_ind (· ≠ true) (fun z l => ?_) fun _ l => ?_
  · rw [is_zero z] at t; exact lt_irrefl _ (t.2 (Nat.le_of_ble_eq_true l))
  · exact not_le_of_gt (val_negative o (both_true l).2) (t.1 (Nat.le_of_ble_eq_true (both_true l).1))
theorem refutes_false (o : Ordered F M) {s : Signs} (hs : s.Hold M) : refutes F s ≠ true := by
  have t : ∀ k b, b ≠ true → pick (tries F s k) true b ≠ true := fun k b hb =>
    pick_ind (· ≠ true) (fun z => absurd z (pick_ind (· ≠ true) (fun y => absurd y (check_false o hs _)) fun _ => check_false o hs _)) fun _ => hb
  unfold refutes
  generalize s.rows 0 = rows
  induction s.size generalizing rows with
  | zero => exact nofun
  | succ n ih => cases rows with
    | nil => exact nofun
    | cons p k rest => cases p with
      | term a m r => exact pick_ind (· ≠ true) (fun _ => t _ _ (ih _)) fun _ => ih _
      | _ => exact t _ _ (ih _)

theorem follows_sound {X : More α} {ι : Nat → α} {inv : α → α} (o : ∀ ρ σ, Ordered F ⟨ρ, σ, -1, ι, inv⟩) (k : Fits F X (-1) inv) {H G : Prop}
    (h : H) (q : TrBase.Reified (Fact.says X) H G) (e : follows F q.lhs q.rhs = true) : G := by
  have o := o (nth 0 q.env) (nth 0 q.exps)
  have v : ∀ a b, Model.val ⟨nth 0 q.env, nth 0 q.exps, -1, ι, inv⟩ (gap F a b) = b.run X q.env q.exps - a.run X q.env q.exps := fun a b =>
    (val_norm o.laws k rfl rfl (b.sub a)).trans ((k.sub (b.run X q.env q.exps) (a.run X q.env q.exps)).trans
      (by rw [o.ring, sub_eq_add_neg, neg_one_mul]))
  have w : ∀ f : Fact, f.says X q.env q.exps → (f.signs F).Hold ⟨nth 0 q.env, nth 0 q.exps, -1, ι, inv⟩ := fun f => by
    induction f with
    | le a b => exact fun l => ⟨by rw [v]; exact ⟨nofun, sub_nonneg.2 l, fun z => absurd z (by decide : ¬ 2 ≤ 1)⟩, trivial⟩
    | lt a b => exact fun l => ⟨by rw [v]; exact ⟨nofun, sub_nonneg.2 (le_of_lt l), fun _ => sub_pos.2 l⟩, trivial⟩
    | eq a b => exact fun l => ⟨by rw [v, sub_eq_zero.2 (Eq.symm l)]; exact ⟨fun _ => rfl, le_rfl, nofun⟩, trivial⟩
    | and p q ih ih' => exact fun l => hold_append (ih l.1) (ih' l.2)
    | times p q ih ih' => exact fun l => hold_mul o.laws (ih l.out.1) (ih' l.out.2)
    | no => exact False.elim
    | yes => exact fun _ => trivial
  have hs := w _ (q.lhs_eq.mpr h)
  have le : ∀ a b, refutes F (.cons 2 (gap F b a) (q.lhs.signs F)) = true → a.run X q.env q.exps ≤ b.run X q.env q.exps := fun a b e =>
    le_of_not_gt fun l => refutes_false o (s := .cons _ _ _) ⟨(w (.lt b a) l).1, hs⟩ e
  refine q.rhs_eq.mp ?_
  generalize q.rhs = g at e
  induction g with
  | le a b => exact le a b e
  | lt a b => exact lt_of_not_ge fun l => refutes_false o (s := .cons _ _ _) ⟨(w (.le b a) l).1, hs⟩ e
  | eq a b => exact le_antisymm (le a b (both_true e).1) (le b a (both_true e).2)
  | and p q ih ih' => exact ⟨ih (both_true e).1, ih' (both_true e).2⟩
  | times => exact nomatch e
  | no => exact (refutes_false o hs e).elim
  | yes => trivial
end Solver

open Solver TrBase
theorem linarith_ring {α : Type u} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] {H G : Prop} (h : H)
    (q : Reified (Fact.says (.ring α)) H G) (e : follows ⟨true, false, false⟩ q.lhs q.rhs = true) : G :=
  follows_sound (fun ρ σ => ⟨laws_ring ρ σ, rfl, rfl, fun _ => zero_le_one, fun _ _ => zero_lt_one⟩) fits_ring h q e
theorem linarith {α : Type u} [Field α] [LinearOrder α] [IsStrictOrderedRing α] {H G : Prop} (h : H)
    (q : Reified (Fact.says (.field α)) H G) (e : follows ⟨true, true, true⟩ q.lhs q.rhs = true) : G :=
  follows_sound (fun ρ σ => ⟨laws_field₀ ρ σ, rfl, rfl, fun d => inv_nonneg.2 (Nat.cast_nonneg' d),
    fun _ l => inv_pos.2 (Nat.cast_pos'.2 l)⟩) (fits_field _) h q e
theorem by_numbers_ring {α : Type u} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] {G : Prop}
    (q : Reified (Fact.says (.ring α)) True G) (e : follows ⟨true, false, false⟩ q.lhs q.rhs = true) : G := linarith_ring trivial q e
theorem by_numbers {α : Type u} [Field α] [LinearOrder α] [IsStrictOrderedRing α] {G : Prop}
    (q : Reified (Fact.says (.field α)) True G) (e : follows ⟨true, true, true⟩ q.lhs q.rhs = true) : G := linarith trivial q e
theorem times_pos {α : Type u} [Field α] [LinearOrder α] [IsStrictOrderedRing α] {l x : α} (h : 0 < l) (hx : 0 < x) (n : Nat) : 0 < l * x ^ n :=
  mul_pos h (pow_pos hx n)
theorem over_pos {α : Type u} [Field α] [LinearOrder α] [IsStrictOrderedRing α] {l x : α} (h : 0 < l) (hx : 0 < x) (n : Nat) : 0 < l / x ^ n :=
  div_pos h (pow_pos hx n)
theorem unit_pos {α : Type u} [Field α] [LinearOrder α] [IsStrictOrderedRing α] : (0 : α) < 1 := zero_lt_one
theorem Solver.char_zero (α : Type u) [Field α] [PartialOrder α] [IsStrictOrderedRing α] : CharZero α := IsStrictOrderedRing.toCharZero

set_option allowUnsafeReducibility true in
attribute [reducible] Solver.Fact.says Solver.gap Solver.Signs.append Solver.Signs.scale Solver.Signs.mul Solver.Fact.signs Solver.Signs.sign Solver.Signs.sum Solver.index Solver.total Solver.strength Solver.negative Solver.absurdSum Solver.check Solver.coeff Solver.Signs.rows Solver.Signs.size Solver.cross Solver.rid Solver.Rows.without Solver.tries Solver.search Solver.refutes Solver.follows
