-- Copyright (c) 2018 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro, Floris van Doorn
-- Copyright (c) 2018 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro, Robert Y. Lewis
-- Copyright (c) 2019 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro
-- Copyright (c) 2018 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro
-- Copyright (c) 2019 Johan Commelin. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johan Commelin, Floris van Doorn, Yaël Dillies
-- Copyright (c) 2021 Yury Kudryashov. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Yury Kudryashov
-- Modified by Anthropic, 2026-12-13
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
/-! Mathlib's `Real` as the Dedekind reals of antt's library `reals`. The axioms aren't assumed: NAMES.tsv maps each to what the library's Base.Real.Cut
defines or proves. `TrOv.X` replaces `X`. `Real.ofCauchy` and `Real.cauchy` are definitions here, and each is inverse to the other. Statements and instances follow Mathlib/Basic/Real/Basic.lean and Algebra/Order/Archimedean/Real/Basic.lean, changed. -/
set_option autoImplicit false
noncomputable section

axiom TrOv.Real : Type
local notation "ℝ" => TrOv.Real

namespace TrBase.Real
axiom rat (q : ℚ) : ℝ
axiom zero : ℝ
axiom one : ℝ
axiom add (x y : ℝ) : ℝ
axiom mul (x y : ℝ) : ℝ
axiom max (x y : ℝ) : ℝ
axiom min (x y : ℝ) : ℝ
axiom neg (x : ℝ) : ℝ
axiom inv (x : ℝ) : ℝ
axiom lt (x y : ℝ) : Prop
axiom le (x y : ℝ) : Prop
axiom sup (S : ℝ → Prop) (some : ∃ x, S x) (bound : ∃ c, ∀ x, S x → le x c) : ℝ
axiom add_assoc (x y z : ℝ) : add (add x y) z = add x (add y z)
axiom add_comm (x y : ℝ) : add x y = add y x
axiom add_zero (x : ℝ) : add x zero = x
axiom add_neg (x : ℝ) : add x (neg x) = zero
axiom mul_assoc (x y z : ℝ) : mul (mul x y) z = mul x (mul y z)
axiom mul_comm (x y : ℝ) : mul x y = mul y x
axiom mul_one (x : ℝ) : mul x one = x
axiom mul_add (x y z : ℝ) : mul x (add y z) = add (mul x y) (mul x z)
axiom mul_inv (x : ℝ) (h : ¬ x = zero) : mul x (inv x) = one
axiom inv_zero : inv zero = zero
axiom rat_zero : rat 0 = zero
axiom rat_one : rat 1 = one
axiom rat_add (p q : ℚ) : rat (p + q) = add (rat p) (rat q)
axiom rat_mul (p q : ℚ) : rat (p * q) = mul (rat p) (rat q)
axiom rat_neg (q : ℚ) : rat (-q) = neg (rat q)
axiom lt_irrefl (x : ℝ) : ¬ lt x x
axiom lt_trans (x y z : ℝ) (h : lt x y) (k : lt y z) : lt x z
axiom lt_total (x y : ℝ) : lt x y ∨ x = y ∨ lt y x
axiom le_iff (x y : ℝ) : le x y ↔ ¬ lt y x
axiom zero_lt_one : lt zero one
axiom add_lt_add (x y z : ℝ) (h : lt x y) : lt (add x z) (add y z)
axiom mul_pos (x y : ℝ) (h : lt zero x) (k : lt zero y) : lt zero (mul x y)
axiom max_le (x y z : ℝ) : le (max x y) z ↔ le x z ∧ le y z
axiom le_min (x y z : ℝ) : le z (min x y) ↔ le z x ∧ le z y
axiom below_whole (x : ℝ) : ∃ n : Nat, lt x (rat n)
axiom le_sup (S : ℝ → Prop) (some : ∃ x, S x) (bound : ∃ c, ∀ x, S x → le x c) (x : ℝ) (h : S x) : le x (sup S some bound)
axiom sup_le (S : ℝ → Prop) (some : ∃ x, S x) (bound : ∃ c, ∀ x, S x → le x c) (c : ℝ) (h : ∀ x, S x → le x c) :
  le (sup S some bound) c
end TrBase.Real

open TrBase.Real (rat)

namespace Real end Real
namespace TrOv.Real
open CauSeq CauSeq.Completion _root_.Real

/-! Mathlib's private operations, which some proofs name where an instance was unfolded -/
abbrev zero : ℝ := TrBase.Real.zero
abbrev one : ℝ := TrBase.Real.one
abbrev add : ℝ → ℝ → ℝ := TrBase.Real.add
abbrev neg : ℝ → ℝ := TrBase.Real.neg
abbrev mul : ℝ → ℝ → ℝ := TrBase.Real.mul
abbrev inv' : ℝ → ℝ := TrBase.Real.inv
abbrev sup : ℝ → ℝ → ℝ := TrBase.Real.max
abbrev inf : ℝ → ℝ → ℝ := TrBase.Real.min
abbrev lt : ℝ → ℝ → Prop := TrBase.Real.lt
abbrev le (x y : ℝ) : Prop := TrBase.Real.le x y

instance instZero : Zero ℝ := ⟨TrBase.Real.zero⟩
instance instOne : One ℝ := ⟨TrBase.Real.one⟩
instance instAdd : Add ℝ := ⟨TrBase.Real.add⟩
instance instNeg : Neg ℝ := ⟨TrBase.Real.neg⟩
instance instMul : Mul ℝ := ⟨TrBase.Real.mul⟩
instance instSub : Sub ℝ := ⟨fun a b => a + -b⟩
instance instInv : Inv ℝ := ⟨TrBase.Real.inv⟩

instance instNatCast : NatCast ℝ where natCast n := rat n
instance instIntCast : IntCast ℝ where intCast z := rat z
instance instNNRatCast : NNRatCast ℝ where nnratCast q := rat q
instance instRatCast : RatCast ℝ where ratCast q := rat q

theorem _root_.Real.Cut.zero_add (a : ℝ) : 0 + a = a := (TrBase.Real.add_comm _ a).trans (TrBase.Real.add_zero a)
theorem _root_.Real.Cut.neg_add_cancel (a : ℝ) : -a + a = 0 := (TrBase.Real.add_comm _ a).trans (TrBase.Real.add_neg a)
theorem _root_.Real.Cut.one_mul (a : ℝ) : 1 * a = a := (TrBase.Real.mul_comm _ a).trans (TrBase.Real.mul_one a)
theorem _root_.Real.Cut.add_mul (a b c : ℝ) : (a + b) * c = a * c + b * c :=
  (TrBase.Real.mul_comm _ c).trans ((TrBase.Real.mul_add c a b).trans
    (congrArg₂ TrBase.Real.add (TrBase.Real.mul_comm c a) (TrBase.Real.mul_comm c b)))
theorem _root_.Real.Cut.mul_zero (a : ℝ) : a * 0 = 0 :=
  calc a * 0 = a * 0 + (a * 0 + -(a * 0)) :=
        ((congrArg (TrBase.Real.add _) (TrBase.Real.add_neg _)).trans (TrBase.Real.add_zero _)).symm
    _ = a * 0 + a * 0 + -(a * 0) := (TrBase.Real.add_assoc _ _ _).symm
    _ = a * (0 + 0) + -(a * 0) := congrArg (· + -(a * 0)) (TrBase.Real.mul_add a _ _).symm
    _ = a * 0 + -(a * 0) := congrArg (fun z => a * z + -(a * 0)) (TrBase.Real.add_zero _)
    _ = 0 := TrBase.Real.add_neg _
theorem _root_.Real.Cut.zero_mul (a : ℝ) : 0 * a = 0 := (TrBase.Real.mul_comm _ a).trans (Cut.mul_zero a)

instance commRing : CommRing ℝ where
  natCast n := rat n
  intCast z := rat z
  npow := @npowRec ℝ ⟨1⟩ ⟨(· * ·)⟩
  nsmul := @nsmulRec ℝ ⟨0⟩ ⟨(· + ·)⟩
  zsmul := @zsmulRec ℝ ⟨0⟩ ⟨(· + ·)⟩ ⟨@Neg.neg ℝ _⟩ (@nsmulRec ℝ ⟨0⟩ ⟨(· + ·)⟩)
  add_zero := TrBase.Real.add_zero
  zero_add := Cut.zero_add
  add_comm := TrBase.Real.add_comm
  add_assoc := TrBase.Real.add_assoc
  mul_zero := Cut.mul_zero
  zero_mul := Cut.zero_mul
  mul_one := TrBase.Real.mul_one
  one_mul := Cut.one_mul
  mul_comm := TrBase.Real.mul_comm
  mul_assoc := TrBase.Real.mul_assoc
  left_distrib := TrBase.Real.mul_add
  right_distrib := Cut.add_mul
  neg_add_cancel := Cut.neg_add_cancel
  natCast_zero := TrBase.Real.rat_zero
  natCast_succ n := (congrArg rat (Nat.cast_succ n)).trans
    ((TrBase.Real.rat_add n 1).trans (congrArg (TrBase.Real.add _) TrBase.Real.rat_one))
  intCast_negSucc n := (congrArg rat (Int.cast_negSucc n)).trans (TrBase.Real.rat_neg _)

instance instRing : Ring ℝ := by infer_instance
instance instCommSemiring : CommSemiring ℝ := by infer_instance
instance semiring : Semiring ℝ := by infer_instance
instance instCommMonoidWithZero : CommMonoidWithZero ℝ := by infer_instance
instance instMonoidWithZero : MonoidWithZero ℝ := by infer_instance
instance instAddCommGroup : AddCommGroup ℝ := by infer_instance
instance instAddGroup : AddGroup ℝ := by infer_instance
instance instAddCommMonoid : AddCommMonoid ℝ := by infer_instance
instance instAddMonoid : AddMonoid ℝ := by infer_instance
instance instAddLeftCancelSemigroup : AddLeftCancelSemigroup ℝ := by infer_instance
instance instAddRightCancelSemigroup : AddRightCancelSemigroup ℝ := by infer_instance
instance instAddCommSemigroup : AddCommSemigroup ℝ := by infer_instance
instance instAddSemigroup : AddSemigroup ℝ := by infer_instance
instance instCommMonoid : CommMonoid ℝ := by infer_instance
instance instMonoid : Monoid ℝ := by infer_instance
instance instCommSemigroup : CommSemigroup ℝ := by infer_instance
instance instSemigroup : Semigroup ℝ := by infer_instance

instance instLT : LT ℝ := ⟨TrBase.Real.lt⟩
instance instLE : LE ℝ := ⟨TrBase.Real.le⟩

theorem _root_.Real.Cut.le_iff_lt_or_eq {x y : ℝ} : x ≤ y ↔ x < y ∨ x = y :=
  (TrBase.Real.le_iff x y).trans
    ⟨fun h => (TrBase.Real.lt_total x y).elim Or.inl fun k => Or.inr (k.resolve_right h),
      fun h k => h.elim (fun h => TrBase.Real.lt_irrefl x (TrBase.Real.lt_trans x y x h k))
        fun e => TrBase.Real.lt_irrefl y (e ▸ k)⟩

theorem le_def' {x y : ℝ} : x ≤ y ↔ x < y ∨ x = y := Cut.le_iff_lt_or_eq

theorem _root_.Real.Cut.lt_iff_le_not_ge (a b : ℝ) : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun h => ⟨Cut.le_iff_lt_or_eq.2 (Or.inl h), fun k => (TrBase.Real.le_iff b a).1 k h⟩,
    fun h => Classical.byContradiction fun n => h.2 ((TrBase.Real.le_iff b a).2 n)⟩
theorem _root_.Real.Cut.le_refl (a : ℝ) : a ≤ a := Cut.le_iff_lt_or_eq.2 (Or.inr rfl)
theorem _root_.Real.Cut.le_trans (a b c : ℝ) (h : a ≤ b) (k : b ≤ c) : a ≤ c :=
  (Cut.le_iff_lt_or_eq.1 h).elim
    (fun h => (TrBase.Real.le_iff a c).2 fun l => (TrBase.Real.le_iff b c).1 k (TrBase.Real.lt_trans c a b l h))
    fun e => e ▸ k
theorem _root_.Real.Cut.le_antisymm (a b : ℝ) (h : a ≤ b) (k : b ≤ a) : a = b :=
  (Cut.le_iff_lt_or_eq.1 h).resolve_left ((TrBase.Real.le_iff b a).1 k)

instance partialOrder : PartialOrder ℝ where
  lt_iff_le_not_ge := Cut.lt_iff_le_not_ge
  le_refl := Cut.le_refl
  le_trans := Cut.le_trans
  le_antisymm := Cut.le_antisymm

instance instPreorder : Preorder ℝ := by infer_instance

protected theorem zero_lt_one : (0 : ℝ) < 1 := TrBase.Real.zero_lt_one

instance instNontrivial : Nontrivial ℝ where
  exists_pair_ne := ⟨0, 1, TrOv.Real.zero_lt_one.ne⟩

instance instZeroLEOneClass : ZeroLEOneClass ℝ where
  zero_le_one := le_of_lt TrOv.Real.zero_lt_one

instance instIsOrderedAddMonoid : IsOrderedAddMonoid ℝ where
  add_le_add_left a b h c :=
    h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => le_of_lt (TrBase.Real.add_lt_add a b c l)

instance instIsStrictOrderedRing : IsStrictOrderedRing ℝ := .of_mul_pos TrBase.Real.mul_pos

instance instIsOrderedRing : IsOrderedRing ℝ := inferInstance
instance instIsOrderedCancelAddMonoid : IsOrderedCancelAddMonoid ℝ := inferInstance

instance instMax : Max ℝ := ⟨TrBase.Real.max⟩
instance instMin : Min ℝ := ⟨TrBase.Real.min⟩

theorem _root_.Real.Cut.le_total (a b : ℝ) : a ≤ b ∨ b ≤ a :=
  (TrBase.Real.lt_total a b).elim (fun h => Or.inl (le_of_lt h)) fun h =>
    h.elim (fun e => Or.inl e.le) fun h => Or.inr (le_of_lt h)
theorem _root_.Real.Cut.le_sup_left (a b : ℝ) : a ≤ a ⊔ b := ((TrBase.Real.max_le a b _).1 (Cut.le_refl _)).1
theorem _root_.Real.Cut.le_sup_right (a b : ℝ) : b ≤ a ⊔ b := ((TrBase.Real.max_le a b _).1 (Cut.le_refl _)).2
theorem _root_.Real.Cut.sup_le (a b c : ℝ) (h : a ≤ c) (k : b ≤ c) : a ⊔ b ≤ c := (TrBase.Real.max_le a b c).2 ⟨h, k⟩
theorem _root_.Real.Cut.inf_le_left (a b : ℝ) : a ⊓ b ≤ a := ((TrBase.Real.le_min a b _).1 (Cut.le_refl _)).1
theorem _root_.Real.Cut.inf_le_right (a b : ℝ) : a ⊓ b ≤ b := ((TrBase.Real.le_min a b _).1 (Cut.le_refl _)).2
theorem _root_.Real.Cut.le_inf (a b c : ℝ) (h : a ≤ b) (k : a ≤ c) : a ≤ b ⊓ c := (TrBase.Real.le_min b c a).2 ⟨h, k⟩

open scoped Classical in
/-- The order comes first, so that the lattice is the one that the order gives. -/
@[reducible] def _root_.Real.Cut.linearOrder : LinearOrder ℝ :=
  @Lattice.toLinearOrder ℝ
    { sup := (· ⊔ ·)
      le_sup_left := Cut.le_sup_left
      le_sup_right := Cut.le_sup_right
      sup_le := Cut.sup_le
      inf := (· ⊓ ·)
      inf_le_left := Cut.inf_le_left
      inf_le_right := Cut.inf_le_right
      le_inf := Cut.le_inf } _ _ _ ⟨Cut.le_total⟩

instance instDistribLattice : DistribLattice ℝ := @instDistribLatticeOfLinearOrder ℝ Cut.linearOrder

instance lattice : Lattice ℝ := inferInstance
instance instSemilatticeInf : SemilatticeInf ℝ := inferInstance
instance instSemilatticeSup : SemilatticeSup ℝ := inferInstance

instance leTotal_R : @Std.Total ℝ (· ≤ ·) := ⟨Cut.le_total⟩

instance linearOrder : LinearOrder ℝ := Cut.linearOrder

instance instIsDomain : IsDomain ℝ := IsStrictOrderedRing.isDomain

instance instDivInvMonoid : DivInvMonoid ℝ where

theorem _root_.Real.Cut.ratCast_def (q : ℚ) : (q : ℝ) = q.num / q.den := by
  have e : (q : ℝ) * q.den = q.num := (TrBase.Real.rat_mul q q.den).symm.trans (congrArg rat q.mul_den_eq_num)
  have i : (q.den : ℝ) * (q.den : ℝ)⁻¹ = 1 := TrBase.Real.mul_inv _ (Nat.cast_ne_zero.2 q.den_nz)
  rw [div_eq_mul_inv, ← e, mul_assoc, i, mul_one]

theorem _root_.Real.Cut.nnratCast_def (q : ℚ≥0) : (q : ℝ) = q.num / q.den := by
  show ((q : ℚ) : ℝ) = _
  rw [Cut.ratCast_def, NNRat.num_coe, NNRat.den_coe, Int.cast_natCast]

instance instField : Field ℝ where
  mul_inv_cancel := TrBase.Real.mul_inv
  inv_zero := TrBase.Real.inv_zero
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl
  nnratCast_def := Cut.nnratCast_def
  ratCast_def := Cut.ratCast_def

instance instDivisionRing : DivisionRing ℝ := by infer_instance

theorem ratCast_lt {x y : ℚ} : (x : ℝ) < (y : ℝ) ↔ x < y := Rat.cast_lt

/-! Cauchy sequences of rationals -/

theorem _root_.Real.Cut.exists_rat_pos_lt {ε : ℝ} (h : 0 < ε) : ∃ δ : ℚ, 0 < δ ∧ (δ : ℝ) < ε := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ε⁻¹ < n := TrBase.Real.below_whole _
  have n0 : (0 : ℝ) < n := (inv_pos.2 h).trans hn
  exact ⟨(n : ℚ)⁻¹, inv_pos.2 (Nat.cast_pos.2 (Nat.cast_pos.1 n0)), by
    rw [Rat.cast_inv, Rat.cast_natCast]; exact inv_lt_of_inv_lt₀ h hn⟩

theorem _root_.Real.Cut.exists_floor (x : ℝ) : ∃ z : ℤ, (z : ℝ) ≤ x ∧ x < z + 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, -x < m := TrBase.Real.below_whole _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x + m < n := TrBase.Real.below_whole _
  induction n with
  | zero => exact absurd (hn.trans_eq Nat.cast_zero) (neg_lt_iff_pos_add'.1 hm).not_gt
  | succ n ih =>
    rcases lt_or_ge (x + m) n with h | h
    · exact ih h
    · refine ⟨n - m, ?_, ?_⟩ <;> rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      · exact sub_le_iff_le_add.2 h
      · rw [sub_add_eq_add_sub, lt_sub_iff_add_lt, ← Nat.cast_succ]; exact hn

/-- a Cauchy sequence of rationals, as one of reals -/
def _root_.Real.Cut.lift (f : CauSeq ℚ abs) : CauSeq ℝ abs :=
  ⟨fun i => f i, fun _ ε0 =>
    let ⟨δ, δ0, δε⟩ := Cut.exists_rat_pos_lt ε0
    (f.2 δ δ0).imp fun i hi j ij => lt_trans (by
      rw [← Rat.cast_sub, ← Rat.cast_abs]; exact Rat.cast_lt.2 (hi j ij)) δε⟩

theorem _root_.Real.Cut.lift_add (f g : CauSeq ℚ abs) : Cut.lift (f + g) = Cut.lift f + Cut.lift g :=
  CauSeq.ext fun _ => Rat.cast_add _ _
theorem _root_.Real.Cut.lift_mul (f g : CauSeq ℚ abs) : Cut.lift (f * g) = Cut.lift f * Cut.lift g :=
  CauSeq.ext fun _ => Rat.cast_mul _ _
theorem _root_.Real.Cut.lift_neg (f : CauSeq ℚ abs) : Cut.lift (-f) = -Cut.lift f :=
  CauSeq.ext fun _ => Rat.cast_neg _
theorem _root_.Real.Cut.lift_sub (f g : CauSeq ℚ abs) : Cut.lift (f - g) = Cut.lift f - Cut.lift g :=
  CauSeq.ext fun _ => Rat.cast_sub _ _
theorem _root_.Real.Cut.lift_sup (f g : CauSeq ℚ abs) : Cut.lift (f ⊔ g) = Cut.lift f ⊔ Cut.lift g :=
  CauSeq.ext fun _ => Rat.cast_max _ _
theorem _root_.Real.Cut.lift_inf (f g : CauSeq ℚ abs) : Cut.lift (f ⊓ g) = Cut.lift f ⊓ Cut.lift g :=
  CauSeq.ext fun _ => Rat.cast_min _ _

theorem _root_.Real.Cut.lift_equiv {f g : CauSeq ℚ abs} : Cut.lift f ≈ Cut.lift g ↔ f ≈ g := by
  have cast (j : ℕ) : |(Cut.lift f - Cut.lift g : CauSeq ℝ abs) j| = (|(f - g : CauSeq ℚ abs) j| : ℚ) := by
    rw [← Cut.lift_sub, Rat.cast_abs]; rfl
  refine ⟨fun h ε ε0 => (h ε (Rat.cast_pos.2 ε0)).imp fun i hi j ij => ?_, fun h ε ε0 => ?_⟩
  · exact Rat.cast_lt.1 ((cast j).symm.trans_lt (hi j ij))
  · obtain ⟨δ, δ0, δε⟩ := Cut.exists_rat_pos_lt ε0
    exact (h δ δ0).imp fun i hi j ij => ((cast j).trans_lt (Rat.cast_lt.2 (hi j ij))).trans δε

theorem _root_.Real.Cut.lift_lt {f g : CauSeq ℚ abs} : Cut.lift f < Cut.lift g ↔ f < g := by
  show CauSeq.Pos _ ↔ CauSeq.Pos _
  rw [← Cut.lift_sub]
  refine ⟨fun ⟨K, K0, h⟩ => ?_, fun ⟨K, K0, h⟩ => ⟨K, Rat.cast_pos.2 K0, h.imp fun i hi j ij => Rat.cast_le.2 (hi j ij)⟩⟩
  obtain ⟨δ, δ0, δK⟩ := Cut.exists_rat_pos_lt K0
  exact ⟨δ, δ0, h.imp fun i hi j ij => Rat.cast_le.1 (δK.le.trans (hi j ij))⟩

theorem _root_.Real.Cut.some_below (f : CauSeq ℝ abs) : ∃ x, ∃ i, ∀ j ≥ i, x ≤ f j :=
  let ⟨r, h⟩ := f.bounded
  ⟨-r, 0, fun j _ => (abs_lt.1 (h j)).1.le⟩

theorem _root_.Real.Cut.some_above (f : CauSeq ℝ abs) : ∃ c, ∀ x, (∃ i, ∀ j ≥ i, x ≤ f j) → x ≤ c :=
  let ⟨r, h⟩ := f.bounded
  ⟨r, fun _ ⟨i, hi⟩ => (hi i le_rfl).trans (abs_lt.1 (h i)).2.le⟩

/-- the limit: the supremum of what the sequence stays above from some place on -/
def _root_.Real.Cut.lim (f : CauSeq ℝ abs) : ℝ :=
  TrBase.Real.sup (fun x => ∃ i, ∀ j ≥ i, x ≤ f j) (Cut.some_below f) (Cut.some_above f)

theorem _root_.Real.Cut.equiv_lim (f : CauSeq ℝ abs) : f ≈ const abs (Cut.lim f) := by
  intro ε ε0
  obtain ⟨i, h⟩ := f.cauchy₃ (half_pos ε0)
  refine ⟨i, fun j ij => ?_⟩
  have lo : f j - ε / 2 ≤ Cut.lim f :=
    TrBase.Real.le_sup _ _ _ _ ⟨j, fun k jk => sub_le_comm.1 (abs_sub_lt_iff.1 (h j ij k jk)).2.le⟩
  have hi : Cut.lim f ≤ f j + ε / 2 :=
    TrBase.Real.sup_le _ _ _ _ fun x ⟨k, hk⟩ => (hk _ (le_max_left k j)).trans
      (sub_le_iff_le_add'.1 (abs_sub_lt_iff.1 (h j ij _ (le_max_right k j))).1.le)
  exact (abs_sub_le_iff.2 ⟨sub_le_comm.1 lo, sub_le_iff_le_add'.2 hi⟩).trans_lt (half_lt_self ε0)

theorem _root_.Real.Cut.lim_eq {f : CauSeq ℝ abs} {x : ℝ} (h : f ≈ const abs x) : Cut.lim f = x :=
  const_equiv.1 (Setoid.trans (Setoid.symm (Cut.equiv_lim f)) h)

theorem _root_.Real.Cut.lim_lift_eq {f g : CauSeq ℚ abs} : Cut.lim (Cut.lift f) = Cut.lim (Cut.lift g) ↔ f ≈ g :=
  ⟨fun e => Cut.lift_equiv.1 (Setoid.trans (e ▸ Cut.equiv_lim _) (Setoid.symm (Cut.equiv_lim _))),
    fun h => Cut.lim_eq (Setoid.trans (Cut.lift_equiv.2 h) (Cut.equiv_lim _))⟩

def ofCauchy (cauchy : Cauchy (abs : ℚ → ℚ)) : ℝ :=
  Quotient.lift (fun f => Cut.lim (Cut.lift f)) (fun _ _ => Cut.lim_lift_eq.2) cauchy

theorem ofCauchy.inj {cauchy cauchy_1 : Cauchy (abs : ℚ → ℚ)} : ofCauchy cauchy = ofCauchy cauchy_1 → cauchy = cauchy_1 :=
  Quotient.inductionOn₂ cauchy cauchy_1 fun _ _ e => Quotient.sound (Cut.lim_lift_eq.1 e)

theorem ofCauchy.injEq (cauchy cauchy_1 : Cauchy (abs : ℚ → ℚ)) : (ofCauchy cauchy = ofCauchy cauchy_1) = (cauchy = cauchy_1) :=
  propext ⟨ofCauchy.inj, congrArg ofCauchy⟩

theorem _root_.Real.Cut.exists_rat_near (x : ℝ) (n : ℕ) : ∃ q : ℚ, |(q : ℝ) - x| < ((n + 1 : ℕ) : ℝ)⁻¹ := by
  have n0 : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.2 n.succ_pos
  obtain ⟨z, lo, hi⟩ := Cut.exists_floor (x * (n + 1 : ℕ))
  refine ⟨z / (n + 1 : ℕ), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ((div_le_iff₀ n0).2 lo)),
    sub_lt_iff_lt_add', ← one_div, ← add_div]
  exact (lt_div_iff₀ n0).2 hi

theorem _root_.Real.Cut.ofCauchy_surjective (x : ℝ) : ∃ c, ofCauchy c = x := by
  choose f hf using Cut.exists_rat_near x
  have near : ∀ ε > (0 : ℝ), ∃ i, ∀ j ≥ i, |(f j : ℝ) - x| < ε := fun ε ε0 => by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ε⁻¹ < n := TrBase.Real.below_whole _
    exact ⟨n, fun j nj => (hf j).trans (inv_lt_of_inv_lt₀ ε0 (hn.trans_le (Nat.cast_le.2 (nj.trans j.le_succ))))⟩
  have cau : IsCauSeq abs f := fun ε ε0 =>
    (CauSeq.of_near _ (const abs x) near ε (Rat.cast_pos.2 ε0)).imp fun i hi j ij =>
      (Rat.cast_lt (K := ℝ)).1 (by rw [Rat.cast_abs, Rat.cast_sub]; exact hi j ij)
  exact ⟨CauSeq.Completion.mk ⟨f, cau⟩, Cut.lim_eq near⟩

def cauchy (self : ℝ) : Cauchy (abs : ℚ → ℚ) := Classical.choose (Cut.ofCauchy_surjective self)

theorem _root_.Real.ofCauchy_cauchy (x : ℝ) : ofCauchy x.cauchy = x := Classical.choose_spec (Cut.ofCauchy_surjective x)
theorem _root_.Real.cauchy_ofCauchy (c : Cauchy (abs : ℚ → ℚ)) : (ofCauchy c).cauchy = c := ofCauchy.inj (ofCauchy_cauchy _)

universe u
def «rec» {motive : ℝ → Sort u} (ofCauchy : ∀ cauchy, motive (TrOv.Real.ofCauchy cauchy)) (t : ℝ) : motive t :=
  ofCauchy_cauchy t ▸ ofCauchy t.cauchy
def casesOn {motive : ℝ → Sort u} (t : ℝ) (ofCauchy : ∀ cauchy, motive (TrOv.Real.ofCauchy cauchy)) : motive t :=
  TrOv.Real.rec ofCauchy t
def recOn {motive : ℝ → Sort u} (t : ℝ) (ofCauchy : ∀ cauchy, motive (TrOv.Real.ofCauchy cauchy)) : motive t :=
  TrOv.Real.rec ofCauchy t

theorem ext_cauchy_iff : ∀ {x y : ℝ}, x = y ↔ x.cauchy = y.cauchy :=
  ⟨congrArg cauchy, fun e => (ofCauchy_cauchy _).symm.trans ((congrArg ofCauchy e).trans (ofCauchy_cauchy _))⟩

def equivCauchy : ℝ ≃ CauSeq.Completion.Cauchy (abs : ℚ → ℚ) :=
  ⟨cauchy, ofCauchy, ofCauchy_cauchy, cauchy_ofCauchy⟩

theorem ofCauchy_ratCast (q : ℚ) : ofCauchy q = q := Cut.lim_eq (Setoid.refl _)
theorem ofCauchy_nnratCast (q : ℚ≥0) : ofCauchy q = q := ofCauchy_ratCast q
theorem ofCauchy_intCast (z : ℤ) : ofCauchy z = z := ofCauchy_ratCast z
theorem ofCauchy_natCast (n : ℕ) : ofCauchy n = n := ofCauchy_ratCast n
theorem ofCauchy_zero : ofCauchy 0 = 0 := (ofCauchy_ratCast 0).trans TrBase.Real.rat_zero
theorem ofCauchy_one : ofCauchy 1 = 1 := (ofCauchy_ratCast 1).trans TrBase.Real.rat_one

theorem ofCauchy_add (a b) : ofCauchy (a + b) = ofCauchy a + ofCauchy b :=
  Quotient.inductionOn₂ a b fun f g => Cut.lim_eq <| by
    rw [Cut.lift_add, const_add]; exact add_equiv_add (Cut.equiv_lim _) (Cut.equiv_lim _)
theorem ofCauchy_neg (a) : ofCauchy (-a) = -ofCauchy a :=
  Quotient.inductionOn a fun f => Cut.lim_eq <| by
    rw [Cut.lift_neg, const_neg]; exact neg_equiv_neg (Cut.equiv_lim _)
theorem ofCauchy_mul (a b) : ofCauchy (a * b) = ofCauchy a * ofCauchy b :=
  Quotient.inductionOn₂ a b fun f g => Cut.lim_eq <| by
    rw [Cut.lift_mul, const_mul]; exact mul_equiv_mul (Cut.equiv_lim _) (Cut.equiv_lim _)
theorem ofCauchy_inv {f} : ofCauchy f⁻¹ = (ofCauchy f)⁻¹ := by
  by_cases h : f = 0
  · rw [h, CauSeq.Completion.inv_zero, ofCauchy_zero, _root_.inv_zero]
  · exact eq_inv_of_mul_eq_one_left (by rw [← ofCauchy_mul, CauSeq.Completion.inv_mul_cancel h, ofCauchy_one])
theorem ofCauchy_sup (a b) : ofCauchy ⟦a ⊔ b⟧ = ofCauchy ⟦a⟧ ⊔ ofCauchy ⟦b⟧ :=
  Cut.lim_eq <| by rw [Cut.lift_sup]; exact sup_equiv_sup (Cut.equiv_lim _) (Cut.equiv_lim _)
theorem ofCauchy_inf (a b) : ofCauchy ⟦a ⊓ b⟧ = ofCauchy ⟦a⟧ ⊓ ofCauchy ⟦b⟧ :=
  Cut.lim_eq <| by rw [Cut.lift_inf]; exact inf_equiv_inf (Cut.equiv_lim _) (Cut.equiv_lim _)

theorem cauchy_zero : (0 : ℝ).cauchy = 0 := ofCauchy_zero ▸ cauchy_ofCauchy _
theorem cauchy_one : (1 : ℝ).cauchy = 1 := ofCauchy_one ▸ cauchy_ofCauchy _
theorem cauchy_add : ∀ a b, (a + b : ℝ).cauchy = a.cauchy + b.cauchy := fun a b =>
  ofCauchy.inj (by rw [ofCauchy_add, ofCauchy_cauchy, ofCauchy_cauchy, ofCauchy_cauchy])
theorem cauchy_neg : ∀ a, (-a : ℝ).cauchy = -a.cauchy := fun a =>
  ofCauchy.inj (by rw [ofCauchy_neg, ofCauchy_cauchy, ofCauchy_cauchy])
theorem cauchy_mul : ∀ a b, (a * b : ℝ).cauchy = a.cauchy * b.cauchy := fun a b =>
  ofCauchy.inj (by rw [ofCauchy_mul, ofCauchy_cauchy, ofCauchy_cauchy, ofCauchy_cauchy])
theorem cauchy_sub : ∀ a b, (a - b : ℝ).cauchy = a.cauchy - b.cauchy := fun a b => by
  rw [sub_eq_add_neg, cauchy_add, cauchy_neg, sub_eq_add_neg]
theorem cauchy_inv : ∀ f, (f⁻¹ : ℝ).cauchy = f.cauchy⁻¹ := fun f =>
  ofCauchy.inj (by rw [ofCauchy_inv, ofCauchy_cauchy, ofCauchy_cauchy])
theorem cauchy_natCast (n : ℕ) : (n : ℝ).cauchy = n := ofCauchy_natCast n ▸ cauchy_ofCauchy _
theorem cauchy_intCast (z : ℤ) : (z : ℝ).cauchy = z := ofCauchy_intCast z ▸ cauchy_ofCauchy _
theorem cauchy_nnratCast (q : ℚ≥0) : (q : ℝ).cauchy = q := ofCauchy_nnratCast q ▸ cauchy_ofCauchy _
theorem cauchy_ratCast (q : ℚ) : (q : ℝ).cauchy = q := ofCauchy_ratCast q ▸ cauchy_ofCauchy _

def ringEquivCauchy : ℝ ≃+* CauSeq.Completion.Cauchy (abs : ℚ → ℚ) :=
  { equivCauchy with
    toFun := cauchy
    invFun := ofCauchy
    map_add' := cauchy_add
    map_mul' := cauchy_mul }

theorem ringEquivCauchy_symm_apply_cauchy (cauchy : Cauchy (abs : ℚ → ℚ)) : (ringEquivCauchy.symm cauchy).cauchy = cauchy :=
  cauchy_ofCauchy cauchy

def mk (x : CauSeq ℚ abs) : ℝ := ofCauchy (CauSeq.Completion.mk x)

theorem mk_eq {f g : CauSeq ℚ abs} : mk f = mk g ↔ f ≈ g := Cut.lim_lift_eq

theorem lt_cauchy {f g} : ofCauchy ⟦f⟧ < ofCauchy ⟦g⟧ ↔ f < g :=
  const_lt.symm.trans <| Iff.trans
    ⟨fun h => lt_of_eq_of_lt (Cut.equiv_lim _) (lt_of_lt_of_eq h (Setoid.symm (Cut.equiv_lim _))),
      fun h => lt_of_eq_of_lt (Setoid.symm (Cut.equiv_lim _)) (lt_of_lt_of_eq h (Cut.equiv_lim _))⟩ Cut.lift_lt

theorem mk_const {x : ℚ} : mk (const abs x) = x := ofCauchy_ratCast x

/-! The Archimedean law, and suprema -/

instance instArchimedean : Archimedean ℝ := archimedean_iff_nat_lt.2 TrBase.Real.below_whole

theorem _root_.Real.Cut.isLUB_sup {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddAbove s) :
    IsLUB s (TrBase.Real.sup (· ∈ s) hne hbdd) :=
  ⟨TrBase.Real.le_sup _ hne hbdd, TrBase.Real.sup_le _ hne hbdd⟩

theorem exists_isLUB {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddAbove s) : ∃ x, IsLUB s x := ⟨_, Cut.isLUB_sup hne hbdd⟩

open scoped Classical in
instance instSupSet : SupSet ℝ :=
  ⟨fun s => if h : s.Nonempty ∧ BddAbove s then TrBase.Real.sup (· ∈ s) h.1 h.2 else 0⟩

open scoped Classical in
theorem sSup_def (s : Set ℝ) :
    sSup s = if h : s.Nonempty ∧ BddAbove s then Classical.choose (exists_isLUB h.1 h.2) else 0 :=
  dite_congr rfl (fun h => (Cut.isLUB_sup h.1 h.2).unique (Classical.choose_spec (exists_isLUB h.1 h.2))) fun _ => rfl

protected theorem isLUB_sSup {s : Set ℝ} (h₁ : s.Nonempty) (h₂ : BddAbove s) : IsLUB s (sSup s) :=
  have e : sSup s = TrBase.Real.sup (· ∈ s) h₁ h₂ := dite_eq_left (And.intro h₁ h₂)
  e ▸ Cut.isLUB_sup h₁ h₂

theorem sSup_empty : sSup (∅ : Set ℝ) = 0 := dite_eq_right fun h => Set.not_nonempty_empty h.1
theorem sSup_of_not_bddAbove {s : Set ℝ} (hs : ¬BddAbove s) : sSup s = 0 := dite_eq_right fun h => hs h.2

open scoped Pointwise

instance instInfSet : InfSet ℝ := ⟨fun s => -sSup (-s)⟩

protected theorem isGLB_sInf {s : Set ℝ} (h₁ : s.Nonempty) (h₂ : BddBelow s) : IsGLB s (sInf s) :=
  isLUB_neg'.1 ((neg_neg (sSup (-s))).symm ▸ TrOv.Real.isLUB_sSup h₁.neg h₂.neg)

theorem _root_.Real.Cut.csSup_of_not_bddAbove (s : Set ℝ) (hs : ¬BddAbove s) : sSup s = sSup ∅ :=
  (sSup_of_not_bddAbove hs).trans sSup_empty.symm

theorem _root_.Real.Cut.csInf_of_not_bddBelow (s : Set ℝ) (hs : ¬BddBelow s) : sInf s = sInf ∅ :=
  congrArg Neg.neg ((Cut.csSup_of_not_bddAbove _ (mt bddAbove_neg.1 hs)).trans (congrArg sSup Set.neg_empty.symm))

instance instConditionallyCompleteLinearOrder : ConditionallyCompleteLinearOrder ℝ where
  __ := TrOv.Real.linearOrder
  __ := TrOv.Real.lattice
  isLUB_csSup _ := TrOv.Real.isLUB_sSup
  isGLB_csInf _ := TrOv.Real.isGLB_sInf
  csSup_of_not_bddAbove := Cut.csSup_of_not_bddAbove
  csInf_of_not_bddBelow := Cut.csInf_of_not_bddBelow

end TrOv.Real
