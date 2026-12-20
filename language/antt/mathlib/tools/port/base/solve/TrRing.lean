-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import TrLogic
import Mathlib.Tactic.Ring
/-! A normalizer for commutative semirings, rings and fields, by reflection. -/
set_option autoImplicit false
universe u v w x

open TrBase

noncomputable section
namespace Solver

/-- Natural numbers: exponents, and what is cast. -/
inductive Exp where
  | nvar (i : Nat) | lit (n : Nat) | succ (a : Exp) | add (a b : Exp) | mul (a b : Exp) | pow (a b : Exp)

inductive Expr where
  | var (i : Nat) | zero | one | nat (e : Exp)
  | add (a b : Expr) | mul (a b : Expr) | sub (a b : Expr) | div (a b : Expr) | neg (a : Expr) | inv (a : Expr)
  | pow (a : Expr) (e : Exp) | nsmul (e : Exp) (a : Expr)

def Exp.run (σ : List Nat) (e : Exp) : Nat :=
  e.rec (fun i => nth 0 σ i) (fun n => n) (fun _ a => a + 1) (fun _ _ a b => a + b) (fun _ _ a b => a * b) (fun _ _ a b => a ^ b)

/-- The same over the native operations. -/
def Exp.fast (_ σ : List Nat) (e : Exp) : Nat :=
  e.rec (fun i => nth 0 σ i) (fun n => n) (fun _ a => a.succ) (fun _ _ a b => Fast.add a b) (fun _ _ a b => Fast.mul a b) (fun _ _ a b => Fast.pow a b)

/-- The operations that a semiring may lack. -/
structure More (α : Type u) where
  sub : α → α → α
  div : α → α → α
  neg : α → α
  inv : α → α

def Expr.run {α : Type u} [CommSemiring α] (X : More α) (ρ : List α) (σ : List Nat) (e : Expr) : α :=
  e.rec (fun i => nth 0 ρ i) 0 1 (fun e => (e.run σ : α))
    (fun _ _ a b => a + b) (fun _ _ a b => a * b) (fun _ _ a b => X.sub a b) (fun _ _ a b => X.div a b)
    (fun _ a => X.neg a) (fun _ a => X.inv a) (fun _ e a => a ^ e.run σ) (fun e _ a => e.run σ • a)

/-- The coefficient (p - n) / d. -/
structure Co where
  p : Nat
  n : Nat
  d : Nat

/-- Normal forms: sums of terms, products of powers, and their bases. -/
inductive Nf where
  | zero | one | var (i : Nat) | cast (i : Nat) | inv (t : Nf) | term (c : Co) (m r : Nf) | fac (b e r : Nf)

structure Flags where
  ring : Bool
  field : Bool
  char0 : Bool

def byOrd {β : Type u} (o : Ordering) (l e g : β) : β := o.rec l e g
def cmpNat (a b : Nat) : Ordering := pick (Fast.beq a b) .eq (pick (Fast.ble a b) .lt .gt)
def cmpTag (a b : Nat) : Ordering := pick (Nat.beq a b) .eq (pick (Nat.ble a b) .lt .gt)
def andThen (o p : Ordering) : Ordering := byOrd o .lt p .gt

def Co.of (n : Nat) : Co := ⟨n, 0, 1⟩
def Co.minus : Co := ⟨0, 1, 1⟩
def Co.mul (a b : Co) : Co :=
  ⟨Fast.add (Fast.mul a.p b.p) (Fast.mul a.n b.n), Fast.add (Fast.mul a.p b.n) (Fast.mul a.n b.p), Fast.mul a.d b.d⟩
def Co.addable (F : Flags) (a b : Co) : Bool :=
  pick (Fast.beq a.d b.d) true (both F.char0 (both (Nat.ble 1 a.d) (Nat.ble 1 b.d)))
def Co.add (a b : Co) : Co :=
  pick (Fast.beq a.d b.d) ⟨Fast.add a.p b.p, Fast.add a.n b.n, a.d⟩
    ⟨Fast.add (Fast.mul a.p b.d) (Fast.mul b.p a.d), Fast.add (Fast.mul a.n b.d) (Fast.mul b.n a.d), Fast.mul a.d b.d⟩
def Co.cancel (F : Flags) (c : Co) : Co := pick F.ring ⟨Fast.sub c.p c.n, Fast.sub c.n c.p, c.d⟩ c
def euclid (fuel : Nat) : Nat → Nat → Nat :=
  fuel.rec (fun _ n => n) fun _ ih m n => pick (Nat.beq m 0) n (ih (Nat.modCore n m) m)
def divides (g n : Nat) : Bool := Nat.beq (Nat.modCore n g) 0
def Co.over (c : Co) (g : Nat) : Co :=
  pick (both (Nat.ble 2 g) (both (divides g c.d) (both (divides g c.p) (divides g c.n)))) ⟨Nat.div c.p g, Nat.div c.n g, Nat.div c.d g⟩ c
def Co.lowest (F : Flags) (c : Co) : Co :=
  pick (both F.char0 (Nat.ble 2 c.d)) (c.over (euclid 400 c.d (Fast.add c.p c.n))) c
def Co.norm (F : Flags) (c : Co) : Co := (c.cancel F).lowest F
def Co.isZero (c : Co) : Bool := both (Nat.beq c.p 0) (Nat.beq c.n 0)
def Co.isOne (c : Co) : Bool := both (Nat.beq c.p 1) (both (Nat.beq c.n 0) (Nat.beq c.d 1))
def Co.isUnit (c : Co) : Bool := both (Nat.beq (Fast.add c.p c.n) 1) (Nat.beq c.d 1)
def Co.cmp (a b : Co) : Ordering := andThen (cmpNat a.p b.p) (andThen (cmpNat a.n b.n) (cmpNat a.d b.d))
def Co.pow (F : Flags) (c : Co) (k : Nat) : Co := k.rec (.of 1) fun _ ih => (ih.mul c).norm F
def Co.invertible (F : Flags) (c : Co) : Bool :=
  pick c.isUnit true (both F.char0 (pick (Nat.beq c.n 0) true (Nat.beq c.p 0)))
def Co.inv (c : Co) : Co := pick (Nat.beq c.n 0) ⟨c.d, 0, c.p⟩ ⟨0, c.d, c.n⟩

namespace Nf
def tag (t : Nf) : Nat :=
  t.rec 0 1 (fun _ => 2) (fun _ => 3) (fun _ _ => 4) (fun _ _ _ _ _ => 5) (fun _ _ _ _ _ _ => 6)
def onVar {β : Type} (t : Nf) (k : Nat → β) (d : β) : β :=
  t.rec d d k (fun _ => d) (fun _ _ => d) (fun _ _ _ _ _ => d) (fun _ _ _ _ _ _ => d)
def onCast {β : Type} (t : Nf) (k : Nat → β) (d : β) : β :=
  t.rec d d (fun _ => d) k (fun _ _ => d) (fun _ _ _ _ _ => d) (fun _ _ _ _ _ _ => d)
def onInv {β : Type} (t : Nf) (k : Nf → β) (d : β) : β :=
  t.rec d d (fun _ => d) (fun _ => d) (fun s _ => k s) (fun _ _ _ _ _ => d) (fun _ _ _ _ _ _ => d)
def onTerm {β : Type} (t : Nf) (k : Co → Nf → Nf → β) (d : β) : β :=
  t.rec d d (fun _ => d) (fun _ => d) (fun _ _ => d) (fun c m r _ _ => k c m r) (fun _ _ _ _ _ _ => d)
def onFac {β : Type} (t : Nf) (k : Nf → Nf → Nf → β) (d : β) : β :=
  t.rec d d (fun _ => d) (fun _ => d) (fun _ _ => d) (fun _ _ _ _ _ => d) (fun b e r _ _ _ => k b e r)
def is (t : Nf) (k : Nat) : Bool := Nat.beq t.tag k

def cmp (a : Nf) : Nf → Ordering :=
  a.rec (fun b => cmpTag 0 b.tag) (fun b => cmpTag 1 b.tag)
    (fun i b => b.onVar (cmpNat i) (cmpTag 2 b.tag)) (fun i b => b.onCast (cmpNat i) (cmpTag 3 b.tag))
    (fun _ s b => b.onInv s (cmpTag 4 b.tag))
    (fun c _ _ m r b => b.onTerm (fun c' m' r' => andThen (m m') (andThen (c.cmp c') (r r'))) (cmpTag 5 b.tag))
    (fun _ _ _ x e r b => b.onFac (fun x' e' r' => andThen (x x') (andThen (e e') (r r'))) (cmpTag 6 b.tag))

def cons (c : Co) (m r : Nf) : Nf := pick c.isZero r (term c m r)
def const (c : Co) : Nf := cons c one zero
def unit : Nf := term (.of 1) one zero
def atom (b : Nf) : Nf := term (.of 1) (fac b unit one) zero

/-- The term c m, with f adding what follows it, merged into t. -/
def merge (F : Flags) (c : Co) (m r : Nf) (f : Nf → Nf) (t : Nf) : Nf :=
  t.rec (term c m r) (term c m (f one)) (fun i => term c m (f (var i))) (fun i => term c m (f (cast i)))
    (fun s _ => term c m (f (inv s)))
    (fun c' m' r' _ ih => byOrd (m.cmp m') (term c' m' ih)
      (pick (c.addable F c') (cons ((c.add c').norm F) m (f r')) (term c m (f (term c' m' r'))))
      (term c m (f (term c' m' r'))))
    (fun b e r' _ _ _ => term c m (f (fac b e r')))
def add (F : Flags) (s : Nf) : Nf → Nf :=
  s.rec (fun t => t) (term (.of 1) one) (fun i => term (.of 1) (var i)) (fun i => term (.of 1) (cast i))
    (fun s _ => term (.of 1) (inv s)) (fun c m r _ ih => merge F c m r ih) (fun b e r _ _ _ => term (.of 1) (fac b e r))

def plain : Flags := ⟨false, false, false⟩
def mergeM (x e r : Nf) (f : Nf → Nf) (t : Nf) : Nf :=
  t.rec (fac x e (f zero)) (fac x e r) (fun i => fac x e (f (var i))) (fun i => fac x e (f (cast i)))
    (fun s _ => fac x e (f (inv s))) (fun c m r' _ _ => fac x e (f (term c m r')))
    (fun y g s _ _ ih => byOrd (x.cmp y) (fac y g ih) (fac x (add plain e g) (f s)) (fac x e (f (fac y g s))))
def mulM (a : Nf) : Nf → Nf :=
  a.rec (fac zero unit) (fun b => b) (fun i => fac (var i) unit) (fun i => fac (cast i) unit)
    (fun s _ => fac (inv s) unit) (fun c m r _ _ => fac (term c m r) unit) (fun x e r _ _ ih => mergeM x e r ih)

def scale (F : Flags) (c : Co) (m t : Nf) : Nf :=
  t.rec zero (term c m zero) (fun i => term c (fac (var i) unit m) zero) (fun i => term c (fac (cast i) unit m) zero)
    (fun s _ => term c (fac (inv s) unit m) zero) (fun c' m' _ _ ih => cons ((c.mul c').norm F) (m.mulM m') ih)
    (fun b e r _ _ _ => term c (m.mulM (fac b e r)) zero)
def mul (F : Flags) (s t : Nf) : Nf :=
  s.rec zero t (fun i => scale F (.of 1) (var i) t) (fun i => scale F (.of 1) (cast i) t) (fun s _ => scale F (.of 1) (inv s) t)
    (fun c m _ _ ih => add F (scale F c m t) ih) (fun b e r _ _ _ => scale F (.of 1) (fac b e r) t)
def neg (F : Flags) (t : Nf) : Nf := scale F .minus one t

def powM (m e : Nf) : Nf :=
  m.rec (fac zero e one) one (fun i => fac (var i) e one) (fun i => fac (cast i) e one) (fun s _ => fac (inv s) e one)
    (fun c m r _ _ => fac (term c m r) e one) (fun b f _ _ _ ih => fac b (mul plain f e) ih)
def times (F : Flags) (s : Nf) (k : Nat) : Nf := k.rec unit fun _ ih => mul F ih s
def powN (F : Flags) (s : Nf) (k : Nat) : Nf :=
  s.onTerm (fun c m r => pick (r.is 0) (cons (c.pow F k) (m.powM (term (.of k) one zero)) zero) (times F s k)) (times F s k)
def powV (s e : Nf) : Nf :=
  s.onTerm (fun c m r => pick (r.is 0)
      (term (.of 1) (pick c.isOne (m.powM e) ((fac (term c one zero) e one).mulM (m.powM e))) zero)
      (term (.of 1) (fac s e one) zero))
    (term (.of 1) (fac s e one) zero)
def pow (F : Flags) (s e : Nf) : Nf :=
  e.rec unit s (fun i => powV s (var i)) (fun i => powV s (cast i)) (fun t _ => powV s (inv t))
    (fun c m _ _ ih => mul F (pick (m.is 1) (powN F s (Nat.add c.p c.n)) (powV s (term c m zero))) ih)
    (fun b f r _ _ _ => powV s (fac b f r))

def invC (F : Flags) (c : Co) : Nf := pick (c.invertible F) (const c.inv) (atom (inv (term c one zero)))
def invB (F : Flags) (b : Nf) : Nf :=
  b.onInv (fun t => pick (t.is 5) t (atom t))
    (b.onTerm (fun c m r => pick (both (m.is 1) (r.is 0)) (invC F c) (atom (inv b))) (atom (inv b)))
def invM (F : Flags) (m : Nf) : Nf :=
  m.rec zero unit (fun i => atom (inv (var i))) (fun i => atom (inv (cast i))) (fun s _ => atom (inv (inv s)))
    (fun c m r _ _ => atom (inv (term c m r))) (fun b e _ _ _ ih => mul F (pow F (invB F b) e) ih)
def inverse (F : Flags) (s : Nf) : Nf :=
  pick (s.is 0) zero (s.onTerm (fun c m r => pick (r.is 0) (mul F (invC F c) (invM F m)) (atom (inv s))) (atom (inv s)))
end Nf

def Exp.norm (e : Exp) : Nf :=
  e.rec (fun i => .atom (.cast i)) (fun n => .const (.of n)) (fun _ a => Nf.add Nf.plain a .unit)
    (fun _ _ a b => Nf.add Nf.plain a b) (fun _ _ a b => Nf.mul Nf.plain a b) (fun _ _ a b => Nf.pow Nf.plain a b)

def Expr.norm (F : Flags) (e : Expr) : Nf :=
  e.rec (fun i => .atom (.var i)) .zero .unit (fun e => e.norm)
    (fun _ _ a b => Nf.add F a b) (fun _ _ a b => Nf.mul F a b) (fun _ _ a b => pick F.ring (Nf.add F a (Nf.neg F b)) a)
    (fun _ _ a b => pick F.field (Nf.mul F a (Nf.inverse F b)) a) (fun _ a => Nf.neg F a) (fun _ a => pick F.field (Nf.inverse F a) a)
    (fun _ e a => Nf.pow F a e.norm) (fun e _ a => Nf.mul F e.norm a)

def same (a b : Nf) : Bool := byOrd (a.cmp b) false true false
def alike (F : Flags) (a b : Expr) : Bool := same (a.norm F) (b.norm F)

def equal (_ : Flags) (a b : Exp) : Bool := same a.norm b.norm

/-! What normal forms mean -/
structure Model (α : Type u) where
  ρ : Nat → α
  σ : Nat → Nat
  μ : α
  ι : Nat → α
  inv : α → α

def nval (σ : Nat → Nat) : Nf → Nat
  | .zero => 0 | .one => 1 | .var i => σ i | .cast i => σ i | .inv t => nval σ t
  | .term c m r => (c.p + c.n) * nval σ m + nval σ r
  | .fac b e r => nval σ b ^ nval σ e * nval σ r

variable {α : Type u} [CommSemiring α]
def Model.co (M : Model α) (c : Co) : α := (c.p + c.n * M.μ) * M.ι c.d
def Model.val (M : Model α) : Nf → α
  | .zero => 0 | .one => 1 | .var i => M.ρ i | .cast i => M.σ i | .inv t => M.inv (M.val t)
  | .term c m r => M.co c * M.val m + M.val r
  | .fac b e r => M.val b ^ nval M.σ e * M.val r

structure Laws (F : Flags) (M : Model α) : Prop where
  sq : M.μ * M.μ = 1
  ring : F.ring = true → 1 + M.μ = 0
  ι_one : M.ι 1 = 1
  ι_mul : ∀ a b, M.ι (a * b) = M.ι a * M.ι b
  cancel : F.char0 = true → ∀ d : Nat, d ≠ 0 → d * M.ι d = 1
  inv_mul : ∀ a b, M.inv (a * b) = M.inv a * M.inv b
  inv_inv : ∀ a, M.inv (M.inv a) = a
  inv_one : M.inv 1 = 1
  inv_zero : M.inv 0 = 0
  inv_μ : M.inv M.μ = M.μ
  inv_nat : F.char0 = true → ∀ n : Nat, M.inv n = M.ι n

def natModel (σ : Nat → Nat) : Model Nat := ⟨σ, σ, 1, fun _ => 1, fun x => x⟩
theorem nat_laws (σ : Nat → Nat) : Laws Nf.plain (natModel σ) := by
  constructor <;> simp [natModel, Nf.plain]
theorem nat_val (σ : Nat → Nat) (t : Nf) : (natModel σ).val t = nval σ t := by
  induction t with
  | term c m r h k => simp only [Model.val, nval, h, k]; simp [Model.co, natModel]
  | fac b e r h _ k => simp only [Model.val, nval, h, k]; rfl
  | inv t h => exact h
  | _ => rfl
theorem Laws.to_plain {F : Flags} {M : Model α} (h : Laws F M) : Laws Nf.plain M :=
  ⟨h.sq, nofun, h.ι_one, h.ι_mul, nofun, h.inv_mul, h.inv_inv, h.inv_one, h.inv_zero, h.inv_μ, nofun⟩

theorem pick_ind {β : Type v} (P : β → Prop) {b : Bool} {x y : β} (hx : b = true → P x) (hy : b = false → P y) : P (pick b x y) := by
  cases b
  · exact hy rfl
  · exact hx rfl
theorem ord_ind {β : Type v} (P : β → Prop) {o : Ordering} {l e g : β} (hl : P l) (he : o = .eq → P e) (hg : P g) : P (byOrd o l e g) := by
  cases o
  · exact hl
  · exact he rfl
  · exact hg
theorem fast_eq {a b : Nat} (h : Fast.beq a b = true) : a = b := Nat.eq_of_beq_eq_true ((Fast.beq_eq a b).trans h)
theorem cmpNat_eq {a b : Nat} (h : cmpNat a b = .eq) : a = b := by
  revert h
  exact pick_ind (fun o => o = Ordering.eq → a = b) (fun e _ => fast_eq e) fun _ =>
    pick_ind (fun o => o = Ordering.eq → a = b) (fun _ => nofun) fun _ => nofun
theorem andThen_eq {o p : Ordering} (h : andThen o p = .eq) : o = .eq ∧ p = .eq := by
  cases o
  · exact nomatch h
  · exact ⟨rfl, h⟩
  · exact nomatch h
theorem Co.cmp_eq {a b : Co} (h : a.cmp b = .eq) : a = b := by
  cases a; cases b
  have h := andThen_eq h; have k := andThen_eq h.2
  cases cmpNat_eq h.1; cases cmpNat_eq k.1; cases cmpNat_eq k.2; rfl
theorem Nf.cmp_eq {a b : Nf} (h : a.cmp b = .eq) : a = b := by
  induction a generalizing b with
  | zero => cases b <;> first | rfl | exact nomatch h
  | one => cases b <;> first | rfl | exact nomatch h
  | var i => cases b <;> first | exact congrArg _ (cmpNat_eq h) | exact nomatch h
  | cast i => cases b <;> first | exact congrArg _ (cmpNat_eq h) | exact nomatch h
  | inv t ih => cases b <;> first | exact congrArg _ (ih h) | exact nomatch h
  | term c m r ih ih' =>
    cases b with
    | term c' m' r' => have h := andThen_eq h; have k := andThen_eq h.2; cases ih h.1; cases Co.cmp_eq k.1; cases ih' k.2; rfl
    | _ => exact nomatch h
  | fac x e r ih ih' ih'' =>
    cases b with
    | fac x' e' r' => have h := andThen_eq h; have k := andThen_eq h.2; cases ih h.1; cases ih' k.1; cases ih'' k.2; rfl
    | _ => exact nomatch h
theorem Nf.is_zero {t : Nf} (h : t.is 0 = true) : t = .zero := by cases t <;> first | rfl | exact nomatch h
theorem Nf.is_one {t : Nf} (h : t.is 1 = true) : t = .one := by cases t <;> first | rfl | exact nomatch h

variable {F : Flags} {M : Model α}
theorem co_mk (p n d : Nat) : M.co ⟨p, n, d⟩ = (p + n * M.μ) * M.ι d := rfl
theorem co_of (h : Laws F M) (n : Nat) : M.co (.of n) = n := by simp [Co.of, co_mk, h.ι_one]
theorem co_one (h : Laws F M) : M.co (.of 1) = 1 := by simp [co_of h]
theorem co_minus (h : Laws F M) : M.co .minus = M.μ := by simp [Co.minus, co_mk, h.ι_one]
theorem co_mul (h : Laws F M) (a b : Co) : M.co (a.mul b) = M.co a * M.co b := by
  have e : (a.p + a.n * M.μ) * (b.p + b.n * M.μ) = a.p * b.p + a.n * b.n * (M.μ * M.μ) + (a.p * b.n + a.n * b.p) * M.μ := by ring
  rw [h.sq] at e
  simp only [Co.mul, Model.co, ← Fast.add_eq, ← Fast.mul_eq, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, h.ι_mul]
  rw [mul_mul_mul_comm, e, mul_one]
theorem co_add (h : Laws F M) {a b : Co} (k : a.addable F b = true) : M.co (a.add b) = M.co a + M.co b := by
  refine pick_ind (fun c => M.co c = M.co a + M.co b) (fun e => ?_) fun e => ?_
  · simp only [Model.co, ← Fast.add_eq, Nat.add_eq, Nat.cast_add, ← fast_eq e]; ring
  · rw [Co.addable, e] at k
    have k := both_true k; have l := both_true k.2
    have ha := h.cancel k.1 a.d (Nat.ne_of_gt (Nat.le_of_ble_eq_true l.1))
    have hb := h.cancel k.1 b.d (Nat.ne_of_gt (Nat.le_of_ble_eq_true l.2))
    simp only [Model.co, ← Fast.add_eq, ← Fast.mul_eq, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, h.ι_mul]
    calc _ = (a.p + a.n * M.μ) * M.ι a.d * (b.d * M.ι b.d) + (b.p + b.n * M.μ) * M.ι b.d * (a.d * M.ι a.d) := by ring
      _ = _ := by rw [ha, hb, mul_one, mul_one]
theorem co_cancel (h : Laws F M) (c : Co) : M.co (c.cancel F) = M.co c := by
  refine pick_ind (fun x => M.co x = M.co c) (fun e => ?_) fun _ => rfl
  have key : ∀ k p n : Nat, ((p + k : Nat) + (n + k : Nat) * M.μ : α) = p + n * M.μ := fun k p n => by
    calc _ = p + n * M.μ + k * (1 + M.μ) := by simp only [Nat.cast_add]; ring
      _ = _ := by rw [h.ring e, mul_zero, add_zero]
  simp only [Model.co, ← Fast.sub_eq, Nat.sub_eq]
  rcases Nat.le_total c.p c.n with l | l
  · rw [← key c.p, Nat.sub_add_cancel l, Nat.sub_eq_zero_of_le l, Nat.zero_add]
  · rw [← key c.n, Nat.sub_add_cancel l, Nat.sub_eq_zero_of_le l, Nat.zero_add]
theorem co_lowest (h : Laws F M) (c : Co) : M.co (c.lowest F) = M.co c := by
  refine pick_ind (fun x => M.co x = M.co c) (fun e => ?_) fun _ => rfl
  refine pick_ind (fun x => M.co x = M.co c) (fun l => ?_) fun _ => rfl
  generalize euclid 400 c.d (Fast.add c.p c.n) = g at *
  have dv : ∀ {n}, divides g n = true → g ∣ n := fun {n} k =>
    Nat.dvd_of_mod_eq_zero ((Nat.modCore_eq_mod n g).symm.trans (Nat.eq_of_beq_eq_true k))
  have l := both_true l; have l2 := both_true l.2; have l3 := both_true l2.2
  have hd := dv l2.1; have hp := dv l3.1; have hn := dv l3.2
  have hg : 0 < g := Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_of_ble_eq_true l.1)
  obtain ⟨p, n, d⟩ := c
  obtain ⟨p, rfl⟩ : g ∣ p := hp
  obtain ⟨n, rfl⟩ : g ∣ n := hn
  obtain ⟨d, rfl⟩ : g ∣ d := hd
  show M.co ⟨g * p / g, g * n / g, g * d / g⟩ = _
  simp only [Nat.mul_div_cancel_left _ hg, co_mk, Nat.cast_mul, h.ι_mul]
  calc _ = (p + n * M.μ) * M.ι d * (g * M.ι g) := by rw [h.cancel (both_true e).1 g hg.ne', mul_one]
    _ = _ := by ring
theorem co_norm (h : Laws F M) (c : Co) : M.co (c.norm F) = M.co c := (co_lowest h _).trans (co_cancel h c)
theorem co_zero {c : Co} (k : c.isZero = true) : M.co c = 0 := by
  have k := both_true k
  simp [Model.co, Nat.eq_of_beq_eq_true k.1, Nat.eq_of_beq_eq_true k.2]
theorem co_isOne (h : Laws F M) {c : Co} (k : c.isOne = true) : M.co c = 1 := by
  have k := both_true k; have l := both_true k.2
  simp [Model.co, Nat.eq_of_beq_eq_true k.1, Nat.eq_of_beq_eq_true l.1, Nat.eq_of_beq_eq_true l.2, h.ι_one]
theorem co_pow (h : Laws F M) (c : Co) (k : Nat) : M.co (c.pow F k) = M.co c ^ k := by
  induction k with
  | zero => exact (co_one h).trans (pow_zero _).symm
  | succ k ih => exact (co_norm h _).trans (by rw [co_mul h, pow_succ]; exact congrArg (· * _) ih)
theorem inv_pow' (h : Laws F M) (a : α) (k : Nat) : M.inv (a ^ k) = M.inv a ^ k := by
  induction k with
  | zero => simp [h.inv_one]
  | succ k ih => rw [pow_succ, h.inv_mul, ih, pow_succ]
theorem co_inv (h : Laws F M) {c : Co} (k : c.invertible F = true) : M.co c.inv = M.inv (M.co c) := by
  obtain ⟨p, n, d⟩ := c
  revert k
  refine pick_ind (fun b => b = true → _) (fun e _ => ?_) fun _ k => ?_
  · have e := both_true e
    have e1 : p + n = 1 := (Fast.add_eq p n).trans (Nat.eq_of_beq_eq_true e.1)
    cases (Nat.eq_of_beq_eq_true e.2 : d = 1)
    cases n with
    | zero => cases (e1 : p = 1); show M.co ⟨1, 0, 1⟩ = _; simp [co_mk, h.ι_one, h.inv_one]
    | succ n =>
      have : n = 0 ∧ p = 0 := by omega
      cases this.1; cases this.2; show M.co ⟨0, 1, 1⟩ = _; simp [co_mk, h.ι_one, h.inv_μ]
  · have k := both_true k
    have hι : ∀ d : Nat, M.inv (M.ι d) = d := fun d => by rw [← h.inv_nat k.1, h.inv_inv]
    refine pick_ind (fun x => M.co x = _) (fun e => ?_) fun e => ?_
    · cases (Nat.eq_of_beq_eq_true e : n = 0)
      simp [co_mk, h.inv_mul, hι, h.inv_nat k.1, mul_comm]
    · have l := k.2
      rw [show Nat.beq (Co.mk p n d).n 0 = false from e] at l
      cases (Nat.eq_of_beq_eq_true l : p = 0)
      simp only [co_mk, Nat.cast_zero, zero_add, h.inv_mul, hι, h.inv_nat k.1, h.inv_μ]; ring

open Nf
theorem val_term (c : Co) (m r : Nf) : M.val (term c m r) = M.co c * M.val m + M.val r := rfl
theorem val_fac (b e r : Nf) : M.val (fac b e r) = M.val b ^ nval M.σ e * M.val r := rfl
theorem val_zero : M.val zero = 0 := rfl
theorem val_one : M.val one = 1 := rfl
theorem val_inv (t : Nf) : M.val (Nf.inv t) = M.inv (M.val t) := rfl
theorem nval_unit (σ : Nat → Nat) : nval σ unit = 1 := rfl
theorem val_cons (c : Co) (m r : Nf) : M.val (cons c m r) = M.co c * M.val m + M.val r :=
  pick_ind (fun x => M.val x = _) (fun e => by rw [co_zero e, zero_mul, zero_add]) fun _ => rfl
theorem val_const (c : Co) : M.val (const c) = M.co c := by rw [const, val_cons, val_one, val_zero, mul_one, add_zero]
theorem val_unit (h : Laws F M) : M.val unit = 1 := by rw [unit, val_term, co_one h, val_one, val_zero, mul_one, add_zero]
theorem val_lone (h : Laws F M) (m r : Nf) : M.val (term (.of 1) m r) = M.val m + M.val r := by rw [val_term, co_one h, one_mul]
theorem val_first (b r : Nf) : M.val (fac b unit r) = M.val b * M.val r := by rw [val_fac, nval_unit, pow_one]
theorem val_atom (h : Laws F M) (b : Nf) : M.val (atom b) = M.val b := by
  rw [atom, val_lone h, val_first, val_one, val_zero, mul_one, add_zero]
theorem val_merge (h : Laws F M) (c : Co) (m r : Nf) (f : Nf → Nf) (hf : ∀ t, M.val (f t) = M.val r + M.val t) (t : Nf) :
    M.val (merge F c m r f t) = M.val (term c m r) + M.val t := by
  have k : ∀ t, M.val (term c m (f t)) = M.val (term c m r) + M.val t := fun t => by rw [val_term, val_term, hf, add_assoc]
  induction t with
  | zero => exact (add_zero _).symm
  | term c' m' r' _ ih =>
    refine ord_ind (fun x => M.val x = _) ?_ (fun e => ?_) (k _)
    · exact (congrArg (_ + ·) ih).trans (add_left_comm _ _ _)
    · refine pick_ind (fun x => M.val x = _) (fun a => ?_) fun _ => k _
      rw [val_cons, co_norm h, co_add h a, hf, val_term, val_term, ← cmp_eq e]; ring
  | _ => exact k _
theorem val_add (h : Laws F M) (s t : Nf) : M.val (add F s t) = M.val s + M.val t := by
  induction s generalizing t with
  | zero => exact (zero_add _).symm
  | term c m r _ ih => exact val_merge h c m r _ ih t
  | _ => exact val_lone h _ t
theorem nval_add (σ : Nat → Nat) (s t : Nf) : nval σ (add plain s t) = nval σ s + nval σ t := by
  simp only [← nat_val]; exact val_add (nat_laws σ) s t
theorem val_mergeM (x e r : Nf) (f : Nf → Nf) (hf : ∀ t, M.val (f t) = M.val r * M.val t) (t : Nf) :
    M.val (mergeM x e r f t) = M.val (fac x e r) * M.val t := by
  have k : ∀ t, M.val (fac x e (f t)) = M.val (fac x e r) * M.val t := fun t => by rw [val_fac, val_fac, hf, mul_assoc]
  induction t with
  | one => exact (mul_one _).symm
  | fac y g s _ _ ih =>
    refine ord_ind (fun x => M.val x = _) ?_ (fun a => ?_) (k _)
    · exact (congrArg (_ * ·) ih).trans (mul_left_comm _ _ _)
    · rw [val_fac, val_fac, val_fac, nval_add, hf, ← cmp_eq a, pow_add, mul_mul_mul_comm]
  | _ => exact k _
theorem val_mulM (a b : Nf) : M.val (mulM a b) = M.val a * M.val b := by
  induction a generalizing b with
  | one => exact (one_mul _).symm
  | fac x e r _ _ ih => exact val_mergeM x e r _ ih b
  | _ => exact val_first _ b
theorem val_scale (h : Laws F M) (c : Co) (m t : Nf) : M.val (scale F c m t) = M.co c * M.val m * M.val t := by
  have k : ∀ t, M.val (term c (fac t unit m) zero) = M.co c * M.val m * M.val t := fun t => by
    rw [val_term, val_first, val_zero, add_zero, mul_comm (M.val t), mul_assoc]
  induction t with
  | zero => exact (mul_zero _).symm
  | one => exact (add_zero _).trans (mul_one _).symm
  | term c' m' r _ ih =>
    refine (val_cons _ _ _).trans ?_
    rw [co_norm h, co_mul h, val_mulM, val_term, mul_add, ← ih, mul_mul_mul_comm]; rfl
  | fac b e r => exact (add_zero _).trans (by rw [val_mulM, mul_assoc])
  | _ => exact k _
theorem val_mul (h : Laws F M) (s t : Nf) : M.val (mul F s t) = M.val s * M.val t := by
  have k : ∀ s, M.val (scale F (.of 1) s t) = M.val s * M.val t := fun s => by rw [val_scale h, co_one h, one_mul]
  induction s with
  | zero => exact (zero_mul _).symm
  | one => exact (one_mul _).symm
  | term c m r _ ih => exact (val_add h _ _).trans (by rw [val_scale h, val_term, add_mul, ← ih]; rfl)
  | _ => exact k _
theorem nval_mul (σ : Nat → Nat) (s t : Nf) : nval σ (mul plain s t) = nval σ s * nval σ t := by
  simp only [← nat_val]; exact val_mul (nat_laws σ) s t
theorem val_neg (h : Laws F M) (t : Nf) : M.val (neg F t) = M.μ * M.val t := by
  rw [neg, val_scale h, co_minus h, val_one, mul_one]
theorem val_power (b e : Nf) : M.val (fac b e one) = M.val b ^ nval M.σ e := mul_one _
theorem val_powM (m e : Nf) : M.val (powM m e) = M.val m ^ nval M.σ e := by
  induction m with
  | one => exact (one_pow _).symm
  | fac b f r _ _ ih => exact (val_fac _ _ _).trans (by rw [nval_mul, val_fac, mul_pow, pow_mul, ← ih]; rfl)
  | _ => exact val_power _ e
theorem val_times (h : Laws F M) (s : Nf) (k : Nat) : M.val (times F s k) = M.val s ^ k := by
  induction k with
  | zero => exact (val_unit h).trans (pow_zero _).symm
  | succ k ih => exact (val_mul h _ _).trans (by rw [pow_succ, ← ih]; rfl)
theorem val_powN (h : Laws F M) (s : Nf) (k : Nat) : M.val (powN F s k) = M.val s ^ k := by
  cases s with
  | term c m r =>
    refine pick_ind (fun x => M.val x = _) (fun e => ?_) fun _ => val_times h _ k
    cases is_zero e
    have : nval M.σ (term (.of k) one zero) = k := by simp [nval, Co.of]
    rw [val_cons, co_pow h, val_powM, this, val_term, val_zero, add_zero, add_zero, mul_pow]
  | _ => exact val_times h _ k
theorem val_powV (h : Laws F M) (s e : Nf) : M.val (powV s e) = M.val s ^ nval M.σ e := by
  have k : ∀ s, M.val (term (.of 1) (fac s e one) zero) = M.val s ^ nval M.σ e := fun s => by
    rw [val_lone h, val_power, val_zero, add_zero]
  cases s with
  | term c m r =>
    refine pick_ind (fun x => M.val x = _) (fun a => ?_) fun _ => k _
    cases is_zero a
    rw [val_lone h, val_zero, add_zero]
    refine pick_ind (fun x => M.val x = _) (fun b => ?_) fun _ => ?_
    · rw [val_powM, val_term, co_isOne h b, one_mul, val_zero, add_zero]
    · rw [val_mulM, val_power, val_powM, val_term, val_term, val_one, val_zero, mul_one, add_zero, add_zero, mul_pow]
  | _ => exact k _
theorem val_pow (h : Laws F M) (s e : Nf) : M.val (pow F s e) = M.val s ^ nval M.σ e := by
  induction e with
  | zero => exact (val_unit h).trans (pow_zero _).symm
  | one => exact (pow_one _).symm
  | term c m r _ ih =>
    refine (val_mul h _ _).trans ?_
    rw [nval, pow_add, ← ih]
    refine congrArg (· * _) (pick_ind (fun x => M.val x = _) (fun a => ?_) fun _ => val_powV h _ _)
    cases is_one a
    rw [val_powN h, nval, mul_one]; rfl
  | _ => exact val_powV h _ _
theorem val_invC (h : Laws F M) (c : Co) : M.val (invC F c) = M.inv (M.co c) :=
  pick_ind (fun x => M.val x = _) (fun e => (val_const _).trans (co_inv h e)) fun _ => by
    rw [val_atom h, val_inv, val_term, val_one, val_zero, mul_one, add_zero]
theorem val_invB (h : Laws F M) (b : Nf) : M.val (invB F b) = M.inv (M.val b) := by
  cases b with
  | inv t => exact (pick_ind (fun x => M.val x = M.val t) (fun _ => rfl) fun _ => val_atom h t).trans (h.inv_inv _).symm
  | term c m r =>
    refine pick_ind (fun x => M.val x = _) (fun e => ?_) fun _ => val_atom h _
    cases is_one (both_true e).1; cases is_zero (both_true e).2
    rw [val_invC h, val_term, val_one, val_zero, mul_one, add_zero]
  | _ => exact val_atom h _
theorem val_invM (h : Laws F M) (m : Nf) : M.val (invM F m) = M.inv (M.val m) := by
  induction m with
  | zero => exact h.inv_zero.symm
  | one => exact (val_unit h).trans h.inv_one.symm
  | fac b e r _ _ ih => exact (val_mul h _ _).trans (by rw [val_pow h, val_invB h, val_fac, h.inv_mul, inv_pow' h, ← ih]; rfl)
  | _ => exact val_atom h _
theorem val_inverse (h : Laws F M) (s : Nf) : M.val (inverse F s) = M.inv (M.val s) := by
  refine pick_ind (fun x => M.val x = _) (fun e => ?_) fun _ => ?_
  · cases is_zero e; exact h.inv_zero.symm
  · cases s with
    | term c m r =>
      refine pick_ind (fun x => M.val x = _) (fun e => ?_) fun _ => val_atom h _
      cases is_zero e
      rw [val_mul h, val_invC h, val_invM h, val_term, val_zero, add_zero, h.inv_mul]
    | _ => exact val_atom h _

theorem val_exp (σ : List Nat) (e : Exp) : ∀ {α : Type u} [CommSemiring α] {M : Model α}, Laws plain M → M.σ = nth 0 σ →
    M.val e.norm = (e.run σ : α) ∧ nval (nth 0 σ) e.norm = e.run σ := by
  intro α _ M h hσ
  have hn := nat_laws (nth 0 σ)
  simp only [← nat_val]
  induction e with
  | nvar i => exact ⟨(val_atom h _).trans (congrArg (fun f : Nat → Nat => (f i : α)) hσ), val_atom hn _⟩
  | lit n => exact ⟨(val_const _).trans (co_of h n), (val_const _).trans (co_of hn n)⟩
  | succ a ih =>
    exact ⟨(val_add h a.norm unit).trans (by rw [val_unit h, ih.1]; exact (Nat.cast_succ _).symm),
      (val_add hn a.norm unit).trans (by rw [val_unit hn, ih.2]; rfl)⟩
  | add a b ih ih' =>
    exact ⟨(val_add h a.norm b.norm).trans (by rw [ih.1, ih'.1]; exact (Nat.cast_add _ _).symm), (val_add hn a.norm b.norm).trans (by rw [ih.2, ih'.2]; rfl)⟩
  | mul a b ih ih' =>
    exact ⟨(val_mul h a.norm b.norm).trans (by rw [ih.1, ih'.1]; exact (Nat.cast_mul _ _).symm), (val_mul hn a.norm b.norm).trans (by rw [ih.2, ih'.2]; rfl)⟩
  | pow a b ih ih' =>
    have k : nval (nth 0 σ) b.norm = b.run σ := (nat_val _ _).symm.trans ih'.2
    exact ⟨(val_pow h a.norm b.norm).trans (by rw [ih.1, hσ, k]; exact (Nat.cast_pow _ _).symm),
      (val_pow hn a.norm b.norm).trans (by rw [ih.2]; exact congrArg (_ ^ ·) k)⟩

/-- The operations of X are those of the model, and those that the flags deny give their first argument back. -/
structure Fits (F : Flags) (X : More α) (μ : α) (f : α → α) : Prop where
  neg : ∀ a, X.neg a = μ * a
  sub : ∀ a b, X.sub a b = pick F.ring (a + μ * b) a
  inv : ∀ a, X.inv a = pick F.field (f a) a
  div : ∀ a b, X.div a b = pick F.field (a * f b) a

theorem val_pick (b : Bool) (s t : Nf) : M.val (pick b s t) = pick b (M.val s) (M.val t) := by cases b <;> rfl
theorem val_norm (h : Laws F M) {X : More α} (k : Fits F X M.μ M.inv) {ρ : List α} {σ : List Nat} (hρ : M.ρ = nth 0 ρ) (hσ : M.σ = nth 0 σ)
    (e : Expr) : M.val (e.norm F) = e.run X ρ σ := by
  have he := fun e => val_exp σ e h.to_plain hσ
  induction e with
  | var i => exact (val_atom h _).trans (congrFun hρ i)
  | zero => rfl
  | one => exact val_unit h
  | nat e => exact (he e).1
  | add a b ih ih' => exact (val_add h _ _).trans (congrArg₂ _ ih ih')
  | mul a b ih ih' => exact (val_mul h _ _).trans (congrArg₂ _ ih ih')
  | sub a b ih ih' =>
    exact (val_pick _ (add F (a.norm F) (neg F (b.norm F))) (a.norm F)).trans (by rw [val_add h, val_neg h, ih, ih']; exact (k.sub _ _).symm)
  | div a b ih ih' =>
    exact (val_pick _ (mul F (a.norm F) (inverse F (b.norm F))) (a.norm F)).trans (by rw [val_mul h, val_inverse h, ih, ih']; exact (k.div _ _).symm)
  | neg a ih => exact (val_neg h (a.norm F)).trans (by rw [ih]; exact (k.neg _).symm)
  | inv a ih => exact (val_pick _ (inverse F (a.norm F)) (a.norm F)).trans (by rw [val_inverse h, ih]; exact (k.inv _).symm)
  | pow a e ih => exact (val_pow h (a.norm F) e.norm).trans (by rw [hσ, (he e).2, ih]; rfl)
  | nsmul e a ih => exact (val_mul h e.norm (a.norm F)).trans (by rw [(he e).1, ih]; exact (nsmul_eq_mul _ _).symm)
theorem same_eq {a b : Nf} (h : same a b = true) : a = b := by
  revert h; exact ord_ind (fun x => x = true → a = b) nofun (fun e _ => cmp_eq e) nofun

theorem alike_eq {X : More α} {μ : α} {ι : Nat → α} {inv : α → α} (h : ∀ ρ σ, Laws F ⟨ρ, σ, μ, ι, inv⟩) (k : Fits F X μ inv) {s t : α}
    (q : TrBase.Reified (Expr.run X) s t) (e : alike F q.lhs q.rhs = true) : s = t := by
  have v := val_norm (h (nth 0 q.env) (nth 0 q.exps)) k rfl rfl
  exact q.lhs_eq.symm.trans (((v _).symm.trans ((congrArg _ (same_eq e)).trans (v _))).trans q.rhs_eq)

def More.semiring (α : Type u) [CommSemiring α] : More α := ⟨fun a _ => a, fun a _ => a, fun a => a, fun a => a⟩
def More.ring (α : Type u) [CommRing α] : More α := ⟨(· - ·), fun a _ => a, (- ·), fun a => a⟩
def More.semifield (α : Type u) [Semifield α] : More α := ⟨fun a _ => a, (· / ·), fun a => a, (·⁻¹)⟩
def More.field (α : Type u) [Field α] : More α := ⟨(· - ·), (· / ·), (- ·), (·⁻¹)⟩

theorem laws_semiring (ρ σ) : Laws plain (⟨ρ, σ, 1, fun _ => 1, fun x => x⟩ : Model α) := by constructor <;> simp [plain]
theorem fits_semiring : Fits plain (.semiring α) 1 fun x => x := by constructor <;> simp [plain, More.semiring, pick]
theorem laws_ring {α : Type u} [CommRing α] (ρ σ) : Laws ⟨true, false, false⟩ (⟨ρ, σ, -1, fun _ => 1, fun x => x⟩ : Model α) := by
  constructor <;> simp
theorem fits_ring {α : Type u} [CommRing α] : Fits ⟨true, false, false⟩ (.ring α) (-1) fun x => x := by
  constructor <;> simp [More.ring, pick, sub_eq_add_neg]
theorem laws_semifield {α : Type u} [Semifield α] (ρ σ) : Laws ⟨false, true, false⟩ (⟨ρ, σ, 1, fun _ => 1, (·⁻¹)⟩ : Model α) := by
  constructor <;> simp [mul_comm]
theorem laws_semifield₀ {α : Type u} [Semifield α] [CharZero α] (ρ σ) :
    Laws ⟨false, true, true⟩ (⟨ρ, σ, 1, fun d => (d : α)⁻¹, (·⁻¹)⟩ : Model α) := by
  constructor <;> simp +contextual [mul_comm]
theorem fits_semifield {α : Type u} [Semifield α] (c : Bool) : Fits ⟨false, true, c⟩ (.semifield α) 1 (·⁻¹) := by
  constructor <;> simp [More.semifield, pick, div_eq_mul_inv]
theorem laws_field {α : Type u} [Field α] (ρ σ) : Laws ⟨true, true, false⟩ (⟨ρ, σ, -1, fun _ => 1, (·⁻¹)⟩ : Model α) := by
  constructor <;> simp [mul_comm, inv_neg]
theorem laws_field₀ {α : Type u} [Field α] [CharZero α] (ρ σ) :
    Laws ⟨true, true, true⟩ (⟨ρ, σ, -1, fun d => (d : α)⁻¹, (·⁻¹)⟩ : Model α) := by
  constructor <;> simp +contextual [mul_comm, inv_neg]
theorem fits_field {α : Type u} [Field α] (c : Bool) : Fits ⟨true, true, c⟩ (.field α) (-1) (·⁻¹) := by
  constructor <;> simp [More.field, pick, sub_eq_add_neg, div_eq_mul_inv]
end Solver

open Solver TrBase
theorem by_nat {s t : Nat} (q : Reified Exp.fast s t) (e : equal Nf.plain q.lhs q.rhs = true) : s = t := by
  have v : ∀ e : Exp, nval (nth 0 q.exps) e.norm = e.fast q.env q.exps := fun e => by
    refine (val_exp q.exps e (nat_laws _) rfl).2.trans ?_
    induction e with
    | nvar => rfl
    | lit => rfl
    | succ a h => exact congrArg Nat.succ h
    | add a b h k => exact (congrArg₂ Nat.add h k).trans (Fast.add_eq _ _)
    | mul a b h k => exact (congrArg₂ Nat.mul h k).trans (Fast.mul_eq _ _)
    | pow a b h k => exact (congrArg₂ Nat.pow h k).trans (Fast.pow_eq _ _)
  exact q.lhs_eq.symm.trans (((v _).symm.trans ((congrArg _ (same_eq e)).trans (v _))).trans q.rhs_eq)
theorem by_semiring {α : Type u} [CommSemiring α] {s t : α} (q : Reified (Expr.run (.semiring α)) s t)
    (e : alike Nf.plain q.lhs q.rhs = true) : s = t := alike_eq laws_semiring fits_semiring q e
theorem by_ring {α : Type u} [CommRing α] {s t : α} (q : Reified (Expr.run (.ring α)) s t)
    (e : alike ⟨true, false, false⟩ q.lhs q.rhs = true) : s = t := alike_eq laws_ring fits_ring q e
theorem by_semifield' {α : Type u} [Semifield α] {s t : α} (q : Reified (Expr.run (.semifield α)) s t)
    (e : alike ⟨false, true, false⟩ q.lhs q.rhs = true) : s = t := alike_eq laws_semifield (fits_semifield _) q e
theorem by_semifield {α : Type u} [Semifield α] [CharZero α] {s t : α} (q : Reified (Expr.run (.semifield α)) s t)
    (e : alike ⟨false, true, true⟩ q.lhs q.rhs = true) : s = t := alike_eq laws_semifield₀ (fits_semifield _) q e
theorem by_field' {α : Type u} [Field α] {s t : α} (q : Reified (Expr.run (.field α)) s t)
    (e : alike ⟨true, true, false⟩ q.lhs q.rhs = true) : s = t := alike_eq laws_field (fits_field _) q e
theorem by_field {α : Type u} [Field α] [CharZero α] {s t : α} (q : Reified (Expr.run (.field α)) s t)
    (e : alike ⟨true, true, true⟩ q.lhs q.rhs = true) : s = t := alike_eq laws_field₀ (fits_field _) q e

set_option allowUnsafeReducibility true in
attribute [reducible] Solver.Exp.run Solver.Exp.fast Solver.equal Solver.Expr.run Solver.byOrd Solver.cmpNat Solver.cmpTag Solver.andThen Solver.Co.of Solver.Co.minus Solver.Co.mul Solver.Co.addable Solver.Co.add Solver.Co.cancel Solver.euclid Solver.divides Solver.Co.over Solver.Co.lowest Solver.Co.norm Solver.Co.isZero Solver.Co.isOne Solver.Co.isUnit Solver.Co.cmp Solver.Co.pow Solver.Co.invertible Solver.Co.inv Solver.Nf.tag Solver.Nf.onVar Solver.Nf.onCast Solver.Nf.onInv Solver.Nf.onTerm Solver.Nf.onFac Solver.Nf.is Solver.Nf.cmp Solver.Nf.cons Solver.Nf.const Solver.Nf.unit Solver.Nf.atom Solver.Nf.merge Solver.Nf.add Solver.Nf.plain Solver.Nf.mergeM Solver.Nf.mulM Solver.Nf.scale Solver.Nf.mul Solver.Nf.neg Solver.Nf.powM Solver.Nf.times Solver.Nf.powN Solver.Nf.powV Solver.Nf.pow Solver.Nf.invC Solver.Nf.invB Solver.Nf.invM Solver.Nf.inverse Solver.Exp.norm Solver.Expr.norm Solver.same Solver.alike Solver.More.semiring Solver.More.ring Solver.More.semifield Solver.More.field
