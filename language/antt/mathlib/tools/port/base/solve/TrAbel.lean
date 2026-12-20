-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import TrRing
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Group.TypeTags.Basic
/-! Equations in commutative groups and in modules: a normal form is a list of atoms with their coefficients. -/
set_option autoImplicit false
universe u v
noncomputable section
namespace Solver
open Nf

inductive Vec where
  | vec (i : Nat) | zero | add (a b : Vec) | neg (a : Vec) | sub (a b : Vec)
  | smul (c : Expr) (a : Vec) | nsmul (e : Exp) (a : Vec)

structure Acts (R : Type u) (V : Type v) where
  neg : V → V
  sub : V → V → V
  smul : R → V → V

def Vec.run {R : Type u} {V : Type v} [CommSemiring R] [AddCommMonoid V] (X : More R) (Y : Acts R V) (τ : List V) (ρσ : List R × List Nat) (e : Vec) : V :=
  e.rec (fun i => nth 0 τ i) 0 (fun _ _ a b => a + b) (fun _ a => Y.neg a) (fun _ _ a b => Y.sub a b)
    (fun c _ a => Y.smul (c.run X ρσ.1 ρσ.2) a) (fun e _ a => e.run ρσ.2 • a)

inductive Lin where
  | nil | cons (i : Nat) (c : Nf) (rest : Lin)
def Lin.keep (i : Nat) (c : Nf) (r : Lin) : Lin := pick (c.is 0) r (.cons i c r)
def Lin.merge (F : Flags) (i : Nat) (c : Nf) (r : Lin) (f : Lin → Lin) (t : Lin) : Lin :=
  t.rec (.cons i c r) fun j d s ih => byOrd (cmpNat i j) (.cons i c (f (.cons j d s))) (.keep i (Nf.add F c d) (f s)) (.cons j d ih)
def Lin.add (F : Flags) (s : Lin) : Lin → Lin := s.rec (fun t => t) fun i c r ih => Lin.merge F i c r ih
def Lin.scale (F : Flags) (k : Nf) (s : Lin) : Lin := s.rec .nil fun i c _ ih => .keep i (Nf.mul F k c) ih
def Lin.same (s : Lin) : Lin → Bool :=
  s.rec (fun t => t.rec true fun _ _ _ _ => false) fun i c _ ih t => t.rec false fun j d r _ => both (Nat.beq i j) (both (Solver.same c d) (ih r))
/-- whole: the scalars are the natural numbers. -/
def Vec.norm (F : Flags) (group whole : Bool) (e : Vec) : Lin :=
  e.rec (fun i => .cons i unit .nil) .nil (fun _ _ a b => Lin.add F a b) (fun _ a => pick group (Lin.scale F (const .minus) a) a)
    (fun _ _ a b => pick group (Lin.add F a (Lin.scale F (const .minus) b)) a) (fun c _ a => pick whole a (Lin.scale F (c.norm F) a))
    fun e _ a => Lin.scale F e.norm a
def matching (F : Flags) (group whole : Bool) (a b : Vec) : Bool := (a.norm F group whole).same (b.norm F group whole)
structure Kind where
  flags : Flags
  group : Bool
  whole : Bool
def agree (k : Kind) (a b : Vec) : Bool := matching k.flags k.group k.whole a b

variable {R : Type u} {V : Type v} [CommSemiring R] [AddCommMonoid V] [Module R V] {F : Flags} {M : Model R} {τ : Nat → V}
def Lin.val (M : Model R) (τ : Nat → V) : Lin → V
  | .nil => 0
  | .cons i c r => M.val c • τ i + r.val M τ
theorem lin_keep (i : Nat) (c : Nf) (r : Lin) : (Lin.keep i c r).val M τ = M.val c • τ i + r.val M τ :=
  pick_ind (Lin.val M τ · = _) (fun e => by rw [is_zero e, val_zero, zero_smul, zero_add]) fun _ => rfl
theorem lin_add (h : Laws F M) (s t : Lin) : (Lin.add F s t).val M τ = s.val M τ + t.val M τ := by
  induction s generalizing t with
  | nil => exact (zero_add _).symm
  | cons i c r ih =>
    induction t with
    | nil => exact (add_zero _).symm
    | cons j d s ih' =>
      refine ord_ind (Lin.val M τ · = _) ?_ (fun e => ?_) ?_
      · exact (congrArg (_ + ·) (ih _)).trans (add_assoc _ _ _).symm
      · cases cmpNat_eq e
        exact (lin_keep i _ (Lin.add F r s)).trans (by rw [val_add h, add_smul, ih, add_add_add_comm]; rfl)
      · exact (congrArg (_ + ·) ih').trans (add_left_comm _ _ _)
theorem lin_scale (h : Laws F M) (k : Nf) (s : Lin) : (Lin.scale F k s).val M τ = M.val k • s.val M τ := by
  induction s with
  | nil => exact (smul_zero _).symm
  | cons i c r ih => exact (lin_keep _ _ _).trans (by rw [val_mul h, mul_smul, Lin.val, smul_add, ← ih]; rfl)
theorem lin_same {s t : Lin} (h : s.same t = true) : s = t := by
  induction s generalizing t with
  | nil => cases t with
    | nil => rfl
    | cons => exact nomatch h
  | cons i c r ih => cases t with
    | nil => exact nomatch h
    | cons j d s => have h := both_true h; have k := both_true h.2; cases Nat.eq_of_beq_eq_true h.1; cases same_eq k.1; cases ih k.2; rfl
structure Suits (group whole : Bool) (Y : Acts R V) (μ : R) : Prop where
  neg : ∀ a, Y.neg a = pick group (μ • a) a
  sub : ∀ a b, Y.sub a b = pick group (a + μ • b) a
  smul : ∀ c a, Y.smul c a = pick whole a (c • a)
theorem lin_pick (b : Bool) (s t : Lin) : (pick b s t).val M τ = pick b (s.val M τ) (t.val M τ) := by cases b <;> rfl
theorem agree_run {k : Kind} {X : More R} {Y : Acts R V} {μ : R} {ι : Nat → R} {inv : R → R} (h : ∀ ρ σ, Laws k.flags ⟨ρ, σ, μ, ι, inv⟩)
    (f : Fits k.flags X μ inv) (g : Suits k.group k.whole Y μ) (τ : List V) (ρσ : List R × List Nat) {l r : Vec} (e : agree k l r = true) :
    l.run X Y τ ρσ = r.run X Y τ ρσ := by
  have h := h (nth 0 ρσ.1) (nth 0 ρσ.2)
  have hc := val_norm h f rfl rfl
  have he := fun e => (val_exp ρσ.2 e h.to_plain rfl).1
  have hm : Model.val ⟨nth 0 ρσ.1, nth 0 ρσ.2, μ, ι, inv⟩ (const .minus) = μ := (val_const _).trans (co_minus h)
  generalize Model.mk (nth 0 ρσ.1) (nth 0 ρσ.2) μ ι inv = M at h hc he hm
  have v : ∀ e : Vec, (e.norm k.flags k.group k.whole).val M (nth 0 τ) = e.run X Y τ ρσ := fun e => by
    induction e with
    | vec i => exact (add_zero _).trans (by rw [val_unit h, one_smul]; rfl)
    | zero => rfl
    | add a b ih ih' => exact (lin_add h _ _).trans (congrArg₂ _ ih ih')
    | neg a ih => exact (lin_pick _ (Lin.scale _ _ (a.norm _ _ _)) (a.norm _ _ _)).trans (by rw [lin_scale h, hm, ih]; exact (g.neg _).symm)
    | sub a b ih ih' =>
      exact (lin_pick _ (Lin.add _ (a.norm _ _ _) (Lin.scale _ _ (b.norm _ _ _))) (a.norm _ _ _)).trans
        (by rw [lin_add h, lin_scale h, hm, ih, ih']; exact (g.sub _ _).symm)
    | smul c a ih => exact (lin_pick _ (a.norm _ _ _) (Lin.scale _ _ (a.norm _ _ _))).trans (by rw [lin_scale h, hc, ih]; exact (g.smul _ _).symm)
    | nsmul n a ih => exact (lin_scale h _ (a.norm _ _ _)).trans (by rw [he, ih]; exact Nat.cast_smul_eq_nsmul _ _ _)
  exact (v _).symm.trans ((congrArg _ (lin_same e)).trans (v _))
theorem agree_eq {k : Kind} {X : More R} {Y : Acts R V} {μ : R} {ι : Nat → R} {inv : R → R} (h : ∀ ρ σ, Laws k.flags ⟨ρ, σ, μ, ι, inv⟩)
    (f : Fits k.flags X μ inv) (g : Suits k.group k.whole Y μ) {s t : V} (q : TrBase.Reified (Vec.run X Y) s t) (e : agree k q.lhs q.rhs = true) : s = t :=
  q.lhs_eq.symm.trans ((agree_run h f g _ _ e).trans q.rhs_eq)

def Acts.monoid (V : Type v) : Acts Nat V := ⟨fun a => a, fun a _ => a, fun _ a => a⟩
def Acts.group (V : Type v) [AddCommGroup V] : Acts Int V := ⟨(- ·), (· - ·), (· • ·)⟩
def Acts.semimodule (R : Type u) (V : Type v) [Semiring R] [AddCommMonoid V] [Module R V] : Acts R V :=
  ⟨fun a => a, fun a _ => a, (· • ·)⟩
def Acts.module (R : Type u) (V : Type v) [Semiring R] [AddCommGroup V] [Module R V] : Acts R V := ⟨(- ·), (· - ·), (· • ·)⟩
theorem suits_monoid {V : Type v} [AddCommMonoid V] : Suits false true (.monoid V) 1 := by constructor <;> simp [Acts.monoid, pick]
theorem suits_group {V : Type v} [AddCommGroup V] : Suits true false (.group V) (-1) := by constructor <;> simp [Acts.group, pick, sub_eq_add_neg]
/-- The same expressions, read with products for sums. -/
def Vec.prod {R : Type u} {V : Type v} [CommSemiring R] [CommMonoid V] (X : More R) (Y : Acts R V) (τ : List V) (ρσ : List R × List Nat) (e : Vec) : V :=
  e.rec (fun i => nth 1 τ i) 1 (fun _ _ a b => a * b) (fun _ a => Y.neg a) (fun _ _ a b => Y.sub a b)
    (fun c _ a => Y.smul (c.run X ρσ.1 ρσ.2) a) fun e _ a => a ^ e.run ρσ.2
def Acts.mulGroup (V : Type v) [CommGroup V] : Acts Int V := ⟨(·⁻¹), (· / ·), fun z a => a ^ z⟩
theorem suits_module {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V] : Suits true false (.module R V) (-1) := by
  constructor <;> simp [Acts.module, pick, sub_eq_add_neg]
end Solver

open Solver TrBase
theorem by_abel_monoid {V : Type v} [AddCommMonoid V] {s t : V} (q : Reified (Vec.run (.semiring Nat) (.monoid V)) s t)
    (e : agree ⟨Nf.plain, false, true⟩ q.lhs q.rhs = true) : s = t :=
  agree_eq (k := ⟨_, _, _⟩) laws_semiring fits_semiring suits_monoid q e
theorem by_abel {V : Type v} [AddCommGroup V] {s t : V} (q : Reified (Vec.run (.ring Int) (.group V)) s t)
    (e : agree ⟨⟨true, false, false⟩, true, false⟩ q.lhs q.rhs = true) : s = t :=
  agree_eq (k := ⟨_, _, _⟩) laws_ring fits_ring suits_group q e
theorem by_comm_monoid {V : Type v} [CommMonoid V] {s t : V} (q : Reified (Vec.prod (.semiring Nat) (.monoid V)) s t)
    (e : agree ⟨Nf.plain, false, true⟩ q.lhs q.rhs = true) : s = t :=
  q.lhs_eq.symm.trans ((agree_run (V := Additive V) (k := ⟨_, _, _⟩) laws_semiring fits_semiring suits_monoid q.env q.exps e :).trans q.rhs_eq)
theorem by_comm_group {V : Type v} [CommGroup V] {s t : V} (q : Reified (Vec.prod (.ring Int) (.mulGroup V)) s t)
    (e : agree ⟨⟨true, false, false⟩, true, false⟩ q.lhs q.rhs = true) : s = t :=
  q.lhs_eq.symm.trans ((agree_run (V := Additive V) (k := ⟨_, _, _⟩) laws_ring fits_ring suits_group q.env q.exps e :).trans q.rhs_eq)
theorem by_semimodule (R : Type u) {V : Type v} [CommSemiring R] [AddCommMonoid V] [Module R V] {s t : V}
    (q : Reified (Vec.run (.semiring R) (.semimodule R V)) s t) (e : agree ⟨Nf.plain, false, false⟩ q.lhs q.rhs = true) : s = t :=
  agree_eq (k := ⟨_, _, _⟩) laws_semiring fits_semiring (by constructor <;> simp [Acts.semimodule, pick]) q e
theorem by_module (R : Type u) {V : Type v} [CommRing R] [AddCommGroup V] [Module R V] {s t : V}
    (q : Reified (Vec.run (.ring R) (.module R V)) s t) (e : agree ⟨⟨true, false, false⟩, true, false⟩ q.lhs q.rhs = true) : s = t :=
  agree_eq (k := ⟨_, _, _⟩) laws_ring fits_ring suits_module q e
theorem by_vectors (R : Type u) {V : Type v} [Field R] [CharZero R] [AddCommGroup V] [Module R V] {s t : V}
    (q : Reified (Vec.run (.field R) (.module R V)) s t) (e : agree ⟨⟨true, true, true⟩, true, false⟩ q.lhs q.rhs = true) : s = t :=
  agree_eq (k := ⟨_, _, _⟩) laws_field₀ (fits_field _) suits_module q e

set_option allowUnsafeReducibility true in
attribute [reducible] Solver.Vec.run Solver.Lin.keep Solver.Lin.merge Solver.Lin.add Solver.Lin.scale Solver.Lin.same Solver.Vec.norm Solver.matching Solver.agree Solver.Vec.prod Solver.Acts.mulGroup Solver.Acts.monoid Solver.Acts.group Solver.Acts.semimodule Solver.Acts.module
