-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import TrRing
/-! Equations in a field: what is known not to vanish is cleared from the denominators. -/
set_option autoImplicit false
universe u
noncomputable section
namespace Solver
open Nf

inductive Claim where
  | eq (a b : Expr) | ne (a b : Expr) | and (p q : Claim) | same (p q : Claim) | yes

def Claim.says {α : Type u} [CommSemiring α] (X : More α) (ρ : List α) (σ : List Nat) (f : Claim) : Prop :=
  f.rec (fun a b => a.run X ρ σ = b.run X ρ σ) (fun a b => ¬ a.run X ρ σ = b.run X ρ σ) (fun _ _ p q => p ∧ q) (fun _ _ p q => p = q) True

inductive Sums where
  | nil | cons (p : Nf) (rest : Sums)
def Sums.any (s : Sums) (f : Nf → Bool) : Bool := s.rec false fun p _ ih => pick (f p) true ih
def diff (F : Flags) (a b : Expr) : Nf := (a.sub b).norm F
/-- The sums that the claim makes zero, or that it keeps from zero, before those of s. -/
def Claim.zeros (F : Flags) (c : Claim) : Sums → Sums :=
  c.rec (fun a b s => .cons (diff F a b) s) (fun _ _ s => s) (fun _ _ p q s => p (q s)) (fun _ _ _ _ s => s) fun s => s
def Claim.units (F : Flags) (c : Claim) : Sums → Sums :=
  c.rec (fun _ _ s => s) (fun a b s => .cons (diff F a b) s) (fun _ _ p q s => p (q s)) (fun _ _ _ _ s => s) fun s => s

def lead (t : Nf) : Co := t.onTerm (fun c _ _ => c) (.of 0)
def Co.nonzero (F : Flags) (c : Co) : Bool :=
  pick c.isUnit true (both F.char0 (both (Nat.ble 1 c.d) (pick (Nat.beq c.n 0) (Nat.ble 1 c.p) (Nat.beq c.p 0))))
def asSum (b : Nf) : Nf := pick (b.is 5) b (atom b)
/-- t is a multiple of p. -/
def like (F : Flags) (t p : Nf) : Bool :=
  pick (same t p) true (both ((lead t).nonzero F) (same (scale F (lead t) one p) (scale F (lead p) one t)))
def knownM (f : Nf → Bool) (m : Nf) : Bool :=
  m.rec false true (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ _ _ _ => false)
    fun b _ _ _ _ ih => both (b.onInv f (f b)) ih
/-- t does not vanish: it is a multiple of a unit, or a term whose bases are. -/
def known (F : Flags) (us : Sums) (t : Nf) : Bool :=
  pick (us.any (like F t)) true (t.onTerm (fun c m r => both (r.is 0) (both (c.nonzero F)
    (knownM (fun b => pick (us.any (like F (asSum b))) true (b.onTerm (fun c m r => both (m.is 1) (both (r.is 0) (c.nonzero F))) false)) m))) false)

def expOf (y m : Nf) : Nf :=
  m.rec zero zero (fun _ => zero) (fun _ => zero) (fun _ _ => zero) (fun _ _ _ _ _ => zero) fun b e _ _ _ ih => pick (same b y) e ih
def without (y m : Nf) : Nf :=
  m.rec zero one var cast (fun s _ => inv s) (fun c m r _ _ => term c m r) fun b e r _ _ ih => pick (same b y) r (fac b e ih)
def signed : Flags := ⟨true, false, false⟩
def positive (t : Nf) : Nf :=
  t.rec zero zero (fun _ => zero) (fun _ => zero) (fun _ _ => zero) (fun c m _ _ ih => pick (Nat.beq c.n 0) (term c m ih) ih) fun _ _ _ _ _ _ => zero
/-- What e lacks of k. -/
def lacks (k e : Nf) : Nf := positive (add signed k (neg signed e))
def most (y t : Nf) : Nf :=
  t.rec zero zero (fun _ => zero) (fun _ => zero) (fun _ _ => zero)
    (fun _ m _ _ ih => add plain (expOf y m) (lacks ih (expOf y m))) fun _ _ _ _ _ _ => zero
def fills (y k t : Nf) : Bool :=
  t.rec true false (fun _ => false) (fun _ => false) (fun _ _ => false)
    (fun _ m _ _ ih => both (same (add plain (expOf y m) (lacks k (expOf y m))) k) ih) fun _ _ _ _ _ _ => false
/-- b ^ k times t, where y is the inverse of b. -/
def lift (F : Flags) (b y k t : Nf) : Nf :=
  t.rec zero zero (fun _ => zero) (fun _ => zero) (fun _ _ => zero)
    (fun c m _ _ ih => add F (scale F c (without y m) (pow F b (lacks k (expOf y m)))) ih) fun _ _ _ _ _ _ => zero
def belowM (f : Nf → Bool) (d m : Nf) : Nf :=
  m.rec d d (fun _ => d) (fun _ => d) (fun _ _ => d) (fun _ _ _ _ _ => d) fun b _ _ _ _ ih => b.onInv (fun s => pick (f s) b ih) ih
/-- An inverse in t whose base passes f; else zero. -/
def below (f : Nf → Bool) (t : Nf) : Nf :=
  t.rec zero zero (fun _ => zero) (fun _ => zero) (fun _ _ => zero) (fun _ m _ _ ih => belowM f ih m) fun _ _ _ _ _ _ => zero
def step (F : Flags) (f : Nf → Bool) (next : Nf → Nf) (t y : Nf) : Nf :=
  y.onInv (fun b => pick (both (f b) (fills y (most y t) t)) (next (lift F (asSum b) y (most y t) t)) t) t
def passes (F : Flags) (us : Sums) (ih : Nf → Nf) (b : Nf) : Bool := pick (known F us (asSum b)) true (both (b.is 5) (known F us (ih b)))
/-- A multiple of t by a unit, with no unit left in a denominator. -/
def clear (F : Flags) (us : Sums) (fuel : Nat) : Nf → Nf :=
  fuel.rec (fun t => t) fun _ ih t => step F (passes F us ih) ih t (below (passes F us ih) t)

/-! A quotient is guessed by long division, and checked. -/
def dividesM (m m' : Nf) : Bool :=
  m.rec false true (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ _ _ _ => false)
    fun b e _ _ _ ih => both ((lacks e (expOf b m')).is 0) ih
def lessM (b e m : Nf) : Nf := pick (e.is 0) m (mulM (fac b e one) m)
def overM (m : Nf) : Nf → Nf :=
  m.rec (fun x => x) (fun x => x) (fun _ x => x) (fun _ x => x) (fun _ _ x => x) (fun _ _ _ _ _ x => x)
    fun b e _ _ _ ih x => ih (lessM b (lacks (expOf b x) e) (without b x))
def first (F : Flags) (c m c' m' : Nf) (next : Nf → Nf) (t p : Nf) : Nf :=
  add F (scale F ((lead c').mul (lead c).inv) (overM m m') unit) (next (add F t (scale F (((lead c').mul (lead c).inv).mul .minus) (overM m m') p)))
def quotient (F : Flags) (p : Nf) (fuel : Nat) : Nf → Nf :=
  fuel.rec (fun _ => zero) fun _ ih t => t.onTerm (fun _ m' _ => p.onTerm (fun _ m _ => pick (dividesM m m') (first F p m t m' ih t p) zero) zero) zero
def multiple (F : Flags) (t p : Nf) : Bool := same (mul F (quotient F p 200 t) p) t
def stripOne (F : Flags) (t p : Nf) : Nf := pick (both (p.onTerm (fun _ m _ => (m.is 1).rec true false) false) (multiple F t p)) (quotient F p 200 t) t
def strip (F : Flags) (us : Sums) : Nf → Nf := us.rec (fun t => t) fun p _ ih t => ih (stripOne F (stripOne F t p) p)
def follows' (F : Flags) (t p : Nf) : Bool := pick (same t p) true (pick (same t (neg F p)) true (multiple F t p))
/-- What is left of t once the multiples of p's first term are taken out. -/
def remainder (F : Flags) (p : Nf) (fuel : Nat) : Nf → Nf :=
  fuel.rec (fun t => t) fun _ ih t => t.onTerm (fun c' m' r => p.onTerm (fun c m _ => pick (both (dividesM m m') (c.nonzero F))
    (ih (add F t (scale F ((c'.mul c.inv).mul .minus) (overM m m') p))) (term c' m' (ih r))) t) t
def reduce (F : Flags) (zs : Sums) : Nf → Nf := zs.rec (fun t => t) fun p _ ih t => ih (remainder F p 300 t)
def reduced (F : Flags) (f : Nf → Nf) (zs : Sums) : Sums := zs.rec .nil fun p _ ih => .cons (reduce F ih (reduce F ih (f p))) ih
def reduces (F : Flags) (zs : Sums) (t : Nf) : Bool := (reduce F zs (reduce F zs (reduce F zs t))).is 0
def vanishes (F : Flags) (us zs : Sums) (t : Nf) : Bool :=
  pick (pick (t.is 0) true (reduces F (reduced F (fun z => strip F us (clear F us 30 z)) zs) t)) true (zs.any fun z => pick (follows' F t (clear F us 30 z)) true (follows' F t (strip F us (clear F us 30 z))))
def entails (F : Flags) (g : Claim) : Claim → Bool :=
  g.rec (fun a b h => vanishes F (h.units F .nil) (h.zeros F .nil) (clear F (h.units F .nil) 30 (diff F a b)))
    (fun a b h => known F (h.units F .nil) (clear F (h.units F .nil) 30 (diff F a b)))
    (fun _ _ p q h => both (p h) (q h)) (fun p q x y h => both (y (.and p h)) (x (.and q h))) fun _ => true
def settles (F : Flags) (h g : Claim) : Bool := entails F g h

def ensues (F : Flags) (h g : Claim) : Bool :=
  g.rec (fun a b => reduces F (reduced F (fun z => z) (h.zeros F .nil)) (diff F a b)) (fun _ _ => false) (fun _ _ p q => both p q) (fun _ _ _ _ => false) true

def Sums.All (s : Sums) (P : Nf → Prop) : Prop := s.rec True fun p _ ih => P p ∧ ih
section
variable {α : Type u} [CommSemiring α] {F : Flags} {M : Model α}
theorem val_remainder (h : Laws F M) {p : Nf} (z : M.val p = 0) (fuel : Nat) (t : Nf) : M.val (remainder F p fuel t) = M.val t := by
  induction fuel generalizing t with
  | zero => rfl
  | succ n ih => cases t with
    | term c' m' r => cases p with
      | term c m s =>
        exact pick_ind (M.val · = _) (fun _ => (ih _).trans (by rw [val_add h, val_scale h, z, mul_zero, add_zero])) fun _ => congrArg (_ + ·) (ih r)
      | _ => rfl
    | _ => rfl
theorem val_reduce (h : Laws F M) {zs : Sums} (z : zs.All (M.val · = 0)) (t : Nf) : M.val (reduce F zs t) = M.val t := by
  induction zs generalizing t with
  | nil => rfl
  | cons p s ih => exact (ih z.2 _).trans (val_remainder h z.1 _ t)
theorem reduced_zero (h : Laws F M) {f : Nf → Nf} (hf : ∀ p, M.val p = 0 → M.val (f p) = 0) {zs : Sums} (z : zs.All (M.val · = 0)) :
    (reduced F f zs).All (M.val · = 0) := by
  induction zs with
  | nil => trivial
  | cons p s ih => exact ⟨(val_reduce h (ih z.2) _).trans ((val_reduce h (ih z.2) _).trans (hf p z.1)), ih z.2⟩
theorem reduces_zero (h : Laws F M) {zs : Sums} (z : zs.All (M.val · = 0)) {t : Nf} (e : reduces F zs t = true) : M.val t = 0 := by
  rw [← val_reduce h z t, ← val_reduce h z (reduce F zs t), ← val_reduce h z (reduce F zs _), is_zero e]; rfl
end

variable {α : Type u} [Field α] {F : Flags} {M : Model α}
structure InField (F : Flags) (M : Model α) : Prop where
  laws : Laws F M
  μ : M.μ = -1
  inv : ∀ a, M.inv a = a⁻¹
theorem any_true {s : Sums} {P : Nf → Prop} {f : Nf → Bool} (hs : s.All P) (h : s.any f = true) : ∃ p, P p ∧ f p = true := by
  induction s with
  | nil => exact nomatch h
  | cons p s ih =>
    revert h
    exact pick_ind (fun b => b = true → _) (fun e _ => ⟨p, hs.1, e⟩) fun _ e => ih hs.2 e
theorem or_true {a b : Bool} (h : pick a true b = true) : a = true ∨ b = true := by cases a; exact .inr h; exact .inl rfl
theorem co_ne (o : InField F M) {c : Co} (h : c.nonzero F = true) : M.co c ≠ 0 := by
  obtain ⟨p, n, d⟩ := c
  rcases or_true h with h | h
  · have e := both_true h
    have e1 : p + n = 1 := (TrBase.Fast.add_eq p n).trans (Nat.eq_of_beq_eq_true e.1)
    cases (Nat.eq_of_beq_eq_true e.2 : d = 1)
    have : p = 1 ∧ n = 0 ∨ p = 0 ∧ n = 1 := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [co_mk, o.laws.ι_one, o.μ]
  · have h := both_true h; have k := both_true h.2
    have c := o.laws.cancel h.1
    have hd : M.ι d ≠ 0 := right_ne_zero_of_mul_eq_one (c d (Nat.ne_of_gt (Nat.le_of_ble_eq_true k.1)))
    have hn : ∀ n : Nat, n ≠ 0 → (n : α) ≠ 0 := fun n l => left_ne_zero_of_mul_eq_one (c n l)
    have l := k.2
    revert l
    refine pick_ind (fun b => b = true → _) (fun e l => ?_) fun e l => ?_
    · cases (Nat.eq_of_beq_eq_true e : n = 0)
      simpa [co_mk, hd] using hn p (Nat.ne_of_gt (Nat.le_of_ble_eq_true l))
    · cases (Nat.eq_of_beq_eq_true l : p = 0)
      simpa [co_mk, hd, o.μ] using hn n (Nat.ne_of_beq_eq_false e)
theorem val_asSum (o : InField F M) (b : Nf) : M.val (asSum b) = M.val b := pick_ind (M.val · = _) (fun _ => rfl) fun _ => val_atom o.laws b
theorem like_ne (o : InField F M) {us : Sums} (hu : us.All (M.val · ≠ 0)) {t : Nf} (h : us.any (like F t) = true) : M.val t ≠ 0 := by
  obtain ⟨p, hp, h⟩ := any_true hu h
  rcases or_true h with h | h
  · exact same_eq h ▸ hp
  have h := both_true h
  have e := congrArg M.val (same_eq h.2)
  rw [val_scale o.laws, val_scale o.laws, val_one, mul_one, mul_one] at e
  exact fun z => mul_ne_zero (co_ne o h.1) hp (by rw [e, z, mul_zero])
theorem knownM_ne (o : InField F M) {f : Nf → Bool} (hf : ∀ b, f b = true → M.val b ≠ 0) {m : Nf} (h : knownM f m = true) : M.val m ≠ 0 := by
  induction m with
  | one => exact one_ne_zero
  | fac b e r _ _ ih =>
    refine mul_ne_zero (pow_ne_zero _ ?_) (ih (both_true h).2)
    have k := (both_true h).1
    cases b with
    | inv s => rw [val_inv, o.inv]; exact inv_ne_zero (hf s k)
    | _ => exact hf _ k
  | _ => exact nomatch h
theorem known_ne (o : InField F M) {us : Sums} (hu : us.All (M.val · ≠ 0)) {t : Nf} (h : known F us t = true) : M.val t ≠ 0 := by
  rcases or_true h with h | h
  · exact like_ne o hu h
  cases t with
  | term c m r =>
    have h := both_true h; have k := both_true h.2
    cases is_zero h.1
    rw [val_term, val_zero, add_zero]
    refine mul_ne_zero (co_ne o k.1) (knownM_ne o (fun b l => ?_) k.2)
    rcases or_true l with l | l
    · exact val_asSum o b ▸ like_ne o hu l
    cases b with
    | term c m r =>
      have l := both_true l; have l' := both_true l.2
      cases is_one l.1; cases is_zero l'.1
      rw [val_term, val_zero, val_one, add_zero, mul_one]; exact co_ne o l'.2
    | _ => exact nomatch l
  | _ => exact nomatch h
theorem val_split (y m : Nf) : M.val m = M.val y ^ nval M.σ (expOf y m) * M.val (without y m) := by
  induction m with
  | fac b e r _ _ ih =>
    show _ = M.val y ^ nval M.σ (pick (same b y) e (expOf y r)) * M.val (pick (same b y) r (fac b e (without y r)))
    cases h : same b y
    · show _ = _ ^ nval M.σ (expOf y r) * M.val (fac b e (without y r))
      rw [val_fac, val_fac, ih, mul_left_comm]
    · cases same_eq h; rfl
  | _ => exact (one_mul _).symm.trans (congrArg (· * _) (pow_zero (M.val y)).symm)
theorem val_lift (o : InField F M) {b y k : Nf} (hb : M.val b * M.val y = 1) {t : Nf} (h : fills y k t = true) :
    M.val (lift F b y k t) = M.val b ^ nval M.σ k * M.val t := by
  induction t with
  | zero => exact (mul_zero _).symm
  | term c m r _ ih =>
    have h := both_true h
    have e := congrArg (nval M.σ) (same_eq h.1)
    rw [nval_add] at e
    refine (val_add o.laws _ (lift F b y k r)).trans ?_
    rw [ih h.2, val_scale o.laws, val_pow o.laws, val_term, mul_add, val_split y m]
    congr 1
    generalize nval M.σ (lacks k (expOf y m)) = d at e ⊢
    rw [← e]
    calc _ = M.co c * M.val (without y m) * M.val b ^ d * (M.val b * M.val y) ^ nval M.σ (expOf y m) := by rw [hb, one_pow, mul_one]
      _ = _ := by ring
  | _ => exact nomatch h
theorem val_clear (o : InField F M) {us : Sums} (hu : us.All (M.val · ≠ 0)) (fuel : Nat) (t : Nf) :
    ∃ w, w ≠ 0 ∧ M.val (clear F us fuel t) = w * M.val t := by
  induction fuel generalizing t with
  | zero => exact ⟨1, one_ne_zero, (one_mul _).symm⟩
  | succ n ih =>
    show ∃ w, w ≠ 0 ∧ M.val (step F (passes F us (clear F us n)) (clear F us n) t (below (passes F us (clear F us n)) t)) = _
    generalize below (passes F us (clear F us n)) t = y
    cases y with
    | inv b =>
      refine pick_ind (fun x => ∃ w, w ≠ 0 ∧ M.val x = w * M.val t) (fun e => ?_) fun _ => ⟨1, one_ne_zero, (one_mul _).symm⟩
      have e := both_true e
      have hb : M.val b ≠ 0 := by
        rcases or_true e.1 with l | l
        · exact val_asSum o b ▸ known_ne o hu l
        · obtain ⟨w, _, k⟩ := ih b
          exact right_ne_zero_of_mul (k ▸ known_ne o hu (both_true l).2)
      obtain ⟨w, hw, k⟩ := ih (lift F (asSum b) (inv b) (most (inv b) t) t)
      rw [val_lift o (by rw [val_asSum o, val_inv, o.inv, mul_inv_cancel₀ hb]) e.2, val_asSum o, ← mul_assoc] at k
      exact ⟨_, mul_ne_zero hw (pow_ne_zero _ hb), k⟩
    | _ => exact ⟨1, one_ne_zero, (one_mul _).symm⟩
theorem multiple_zero (o : InField F M) {t p : Nf} (h : multiple F t p = true) (z : M.val p = 0) : M.val t = 0 := by
  rw [← same_eq h, val_mul o.laws, z, mul_zero]
theorem follows_zero (o : InField F M) {t p : Nf} (h : follows' F t p = true) (z : M.val p = 0) : M.val t = 0 :=
  (or_true h).elim (fun e => same_eq e ▸ z) fun h => (or_true h).elim (fun e => by rw [same_eq e, val_neg o.laws, z, mul_zero]) (multiple_zero o · z)
theorem strip_zero (o : InField F M) {us : Sums} (hu : us.All (M.val · ≠ 0)) {t : Nf} (z : M.val t = 0) : M.val (strip F us t) = 0 := by
  have one : ∀ {p t}, M.val p ≠ 0 → M.val t = 0 → M.val (stripOne F t p) = 0 := fun {p t} hp z =>
    pick_ind (M.val · = 0) (fun e => by
      rw [← same_eq (both_true e).2, val_mul o.laws] at z; exact (mul_eq_zero.1 z).resolve_right hp) fun _ => z
  induction us generalizing t with
  | nil => exact z
  | cons p s ih => exact ih hu.2 (one hu.1 (one hu.1 z))

theorem entails_sound {ι : Nat → α} (o : ∀ ρ σ, Laws F ⟨ρ, σ, -1, ι, (·⁻¹)⟩) (k : Fits F (.field α) (-1) (·⁻¹)) {H G : Prop}
    (h : H) (q : TrBase.Reified (Claim.says (.field α)) H G) (e : entails F q.rhs q.lhs = true) : G := by
  have o : InField F ⟨nth 0 q.env, nth 0 q.exps, -1, ι, (·⁻¹)⟩ := ⟨o _ _, rfl, fun _ => rfl⟩
  generalize hM : Model.mk (nth 0 q.env) (nth 0 q.exps) (-1) ι (·⁻¹) = M at o
  have v : ∀ a b, M.val (diff F a b) = a.run (.field α) q.env q.exps - b.run (.field α) q.env q.exps := fun a b => by
    subst hM; exact val_norm o.laws k rfl rfl (a.sub b)
  have w : ∀ (c : Claim) s, c.says (.field α) q.env q.exps → (s.All (M.val · = 0) → (c.zeros F s).All (M.val · = 0)) ∧
      (s.All (M.val · ≠ 0) → (c.units F s).All (M.val · ≠ 0)) := fun c => by
    induction c with
    | eq a b => exact fun s l => ⟨fun x => ⟨(v a b).trans (sub_eq_zero.2 l), x⟩, id⟩
    | ne a b => exact fun s l => ⟨id, fun x => ⟨fun z => l (sub_eq_zero.1 ((v a b).symm.trans z)), x⟩⟩
    | and p q ih ih' => exact fun s l => ⟨fun x => (ih _ l.1).1 ((ih' s l.2).1 x), fun x => (ih _ l.1).2 ((ih' s l.2).2 x)⟩
    | _ => exact fun s _ => ⟨id, id⟩
  have h := q.lhs_eq.mpr h
  refine q.rhs_eq.mp ?_
  generalize q.rhs = g at e
  generalize q.lhs = c at e h
  induction g generalizing c with
  | eq a b =>
    have hu := (w c .nil h).2 trivial
    obtain ⟨u, hw, l⟩ := val_clear o hu 30 (diff F a b)
    refine sub_eq_zero.1 ((v a b).symm.trans ((mul_eq_zero.1 (l.symm.trans ?_)).resolve_left hw))
    rcases or_true e with e | e
    · refine (or_true e).elim (fun e => by rw [is_zero e]; rfl) (reduces_zero o.laws (reduced_zero o.laws (fun z hz => strip_zero o hu ?_) ((w c .nil h).1 trivial)))
      obtain ⟨u', _, l'⟩ := val_clear o hu 30 z
      rw [l', hz, mul_zero]
    obtain ⟨z, hz, e⟩ := any_true ((w c .nil h).1 trivial) e
    obtain ⟨u', _, l'⟩ := val_clear o hu 30 z
    rw [hz, mul_zero] at l'
    exact (or_true e).elim (follows_zero o · l') (follows_zero o · (strip_zero o hu l'))
  | ne a b =>
    have hu := (w c .nil h).2 trivial
    obtain ⟨u, _, l⟩ := val_clear o hu 30 (diff F a b)
    exact fun z => known_ne o hu e (by rw [l, v, sub_eq_zero.2 z, mul_zero])
  | and p q ih ih' => exact ⟨ih c (both_true e).1 h, ih' c (both_true e).2 h⟩
  | same p q ih ih' => exact propext ⟨fun x => ih' (.and p c) (both_true e).1 ⟨x, h⟩, fun x => ih (.and q c) (both_true e).2 ⟨x, h⟩⟩
  | yes => trivial
end Solver

open Solver TrBase
theorem field_simp₀ {α : Type u} [Field α] [CharZero α] {H G : Prop} (h : H)
    (q : Reified (Claim.says (.field α)) H G) (e : settles ⟨true, true, true⟩ q.lhs q.rhs = true) : G :=
  entails_sound laws_field₀ (fits_field _) h q e
theorem field_simp' {α : Type u} [Field α] {H G : Prop} (h : H)
    (q : Reified (Claim.says (.field α)) H G) (e : settles ⟨true, true, false⟩ q.lhs q.rhs = true) : G :=
  entails_sound laws_field (fits_field _) h q e
theorem ring_using {α : Type u} [CommRing α] {H G : Prop} (h : H)
    (q : Reified (Claim.says (.ring α)) H G) (e : ensues ⟨true, false, false⟩ q.lhs q.rhs = true) : G := by
  have o := laws_ring (α := α) (nth 0 q.env) (nth 0 q.exps)
  have v := fun a b => val_norm o fits_ring rfl rfl (Expr.sub a b)
  generalize Model.mk (nth 0 q.env) (nth 0 q.exps) (-1) (fun _ => 1) (fun x : α => x) = M at o v
  have w : ∀ (c : Claim) s, c.says (.ring α) q.env q.exps → s.All (M.val · = 0) → (c.zeros ⟨true, false, false⟩ s).All (M.val · = 0) := fun c => by
    induction c with
    | eq a b => exact fun s l x => ⟨(v a b).trans (sub_eq_zero.2 l), x⟩
    | and p q ih ih' => exact fun s l x => ih _ l.1 (ih' s l.2 x)
    | _ => exact fun s _ => id
  have z := reduced_zero o (f := fun z => z) (fun _ => id) (w _ .nil (q.lhs_eq.mpr h) trivial)
  refine q.rhs_eq.mp ?_
  generalize q.rhs = g at e
  induction g with
  | eq a b => exact sub_eq_zero.1 ((v a b).symm.trans (reduces_zero o z e))
  | and p q ih ih' => exact ⟨ih (both_true e).1, ih' (both_true e).2⟩
  | yes => trivial
  | _ => exact nomatch e
theorem field_norm {α : Type u} [Field α] [CharZero α] {G : Prop}
    (q : Reified (Claim.says (.field α)) True G) (e : settles ⟨true, true, true⟩ q.lhs q.rhs = true) : G := field_simp₀ trivial q e

set_option allowUnsafeReducibility true in
attribute [reducible] Solver.Claim.says Solver.Sums.any Solver.diff Solver.Claim.zeros Solver.Claim.units Solver.lead Solver.Co.nonzero Solver.asSum Solver.like Solver.knownM Solver.known Solver.expOf Solver.without Solver.signed Solver.positive Solver.lacks Solver.most Solver.fills Solver.lift Solver.belowM Solver.below Solver.step Solver.passes Solver.clear Solver.dividesM Solver.lessM Solver.overM Solver.first Solver.quotient Solver.multiple Solver.stripOne Solver.strip Solver.follows' Solver.remainder Solver.reduce Solver.reduced Solver.reduces Solver.ensues Solver.vanishes Solver.entails Solver.settles
