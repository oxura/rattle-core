-- Copyright (c) 2020 Microsoft Corporation. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Leonardo de Moura, Mario Carneiro
-- Copyright (c) 2016 Microsoft Corporation. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Leonardo de Moura
-- Copyright (c) 2019 Microsoft Corporation. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Leonardo de Moura
-- Modified by Anthropic, 2026-12-13
import Init
/-! Overrides: `TrOv.X` proves what `X` states, and the translator takes its proof for X's. The `TrBase.*` axioms aren't assumed:
NAMES.tsv maps each to a lemma that is proved in the library's Base. `TrNat.*` are helpers. -/
set_option autoImplicit false
universe u v

axiom TrBase.div_steps (x y : Nat) : Nat.div x y =
  @Bool.rec (fun _ => Nat) 0 (Nat.add (Nat.div (Nat.sub x y) y) 1) (and (Nat.ble 1 y) (Nat.ble y x))
axiom TrBase.mod_steps (x y : Nat) : Nat.modCore x y =
  @Bool.rec (fun _ => Nat) x (Nat.modCore (Nat.sub x y) y) (and (Nat.ble 1 y) (Nat.ble y x))
axiom TrBase.mod_below (x y : Nat) (h : Nat.ble 1 y = true) : Nat.ble (Nat.succ (Nat.modCore x y)) y = true
axiom TrBase.drop_proof {α : Type u} (M : Bool → Prop) (e t : α) (b : Bool) (h : M b) :
  @Bool.rec (fun _ => α) e t b = @Bool.rec (fun x => M x → α) (fun _ => e) (fun _ => t) b h

theorem TrOv.Nat.modCore_lt {x y : Nat} (hy : 0 < y) : Nat.modCore x y < y :=
  Nat.le_of_ble_eq_true (TrBase.mod_below x y (Nat.ble_eq_true_of_le hy))

theorem TrOv.Nat.div_eq_ite (x y : Nat) : x / y = if 0 < y ∧ y ≤ x then (x - y) / y + 1 else 0 :=
  (TrBase.div_steps x y).trans
    (TrBase.drop_proof (fun b => b.Reflects (0 < y ∧ y ≤ x)) _ _ _ (Decidable.reflects_decide _))

theorem TrOv.Nat.modCore_eq (x y : Nat) :
    Nat.modCore x y = if 0 < y ∧ y ≤ x then Nat.modCore (x - y) y else x :=
  (TrBase.mod_steps x y).trans
    (TrBase.drop_proof (fun b => b.Reflects (0 < y ∧ y ≤ x)) _ _ _ (Decidable.reflects_decide _))

theorem TrNat.modCore_go (y : Nat) (hy : 0 < y) (fuel x : Nat) (h : x < fuel) :
    Nat.modCore.go y hy fuel x h = Nat.modCore x y := by
  induction fuel generalizing x with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    rw [Nat.modCore.go, Nat.modCore_eq x y]
    by_cases hle : y ≤ x
    · rw [dite_eq_left hle, ite_eq_left ⟨hy, hle⟩, ih]
    · rw [dite_eq_right hle, ite_eq_right (fun h => hle h.2)]

theorem TrOv.Nat.modCore.eq_1 (x y : Nat) : Nat.modCore x y =
    if hy : 0 < y then Nat.modCore.go y hy x.succ x (Nat.lt_succ_self _) else x := by
  by_cases hy : 0 < y
  · rw [dite_eq_left hy, TrNat.modCore_go]
  · rw [dite_eq_right hy, Nat.modCore_eq, ite_eq_right (fun h => hy h.1)]

theorem TrOv.Nat.beq.eq_def : type_of% @Nat.beq.eq_def := fun x y => by cases x <;> cases y <;> rfl
theorem TrOv.Nat.ble.eq_def : type_of% @Nat.ble.eq_def := fun x y => by cases x <;> cases y <;> rfl
theorem TrOv.Nat.add.eq_def : type_of% @Nat.add.eq_def := fun _ y => by cases y <;> rfl
theorem TrOv.Nat.mul.eq_def : type_of% @Nat.mul.eq_def := fun _ y => by cases y <;> rfl
theorem TrOv.Nat.sub.eq_def : type_of% @Nat.sub.eq_def := fun _ y => by cases y <;> rfl
theorem TrOv.Nat.pow.eq_def : type_of% @Nat.pow.eq_def := fun _ y => by cases y <;> rfl
theorem TrOv.Nat.shiftLeft.eq_def : type_of% @Nat.shiftLeft.eq_def := fun _ y => by cases y <;> rfl
theorem TrOv.Nat.shiftRight.eq_def : type_of% @Nat.shiftRight.eq_def := fun _ y => by cases y <;> rfl

theorem TrNat.div_go (y : Nat) (hy : 0 < y) (fuel x : Nat) (h : x < fuel) :
    Nat.div.go y hy fuel x h = x / y := by
  induction fuel generalizing x with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    rw [Nat.div.go, Nat.div_eq_ite x y]
    by_cases hle : y ≤ x
    · rw [dite_eq_left hle, ite_eq_left ⟨hy, hle⟩, ih]
    · rw [dite_eq_right hle, ite_eq_right (fun h => hle h.2)]

theorem TrOv.Nat.div.eq_1 (x y : Nat) : Nat.div x y =
    if hy : 0 < y then Nat.div.go y hy x.succ x (Nat.lt_succ_self _) else 0 := by
  show x / y = _
  by_cases hy : 0 < y
  · rw [dite_eq_left hy, TrNat.div_go]
  · rw [dite_eq_right hy, Nat.div_eq_ite, ite_eq_right (fun h => hy h.1)]

theorem TrOv.Nat.div.eq_def : type_of% @TrOv.Nat.div.eq_1 := fun x y => by
  show x / y = _
  by_cases hy : 0 < y
  · rw [dite_eq_left hy, TrNat.div_go]
  · rw [dite_eq_right hy, Nat.div_eq_ite, ite_eq_right (fun h => hy h.1)]

theorem TrOv.Nat.modCore.eq_def : type_of% @TrOv.Nat.modCore.eq_1 := fun x y => by
  by_cases hy : 0 < y
  · rw [dite_eq_left hy, TrNat.modCore_go]
  · rw [dite_eq_right hy, Nat.modCore_eq, ite_eq_right (fun h => hy h.1)]

axiom TrBase.byLem {α : Sort u} (p : Prop) (t : p → α) (e : ¬p → α) : α

/-- By excluded middle alone. An irreducible override shuts what it replaces. -/
@[irreducible] noncomputable def TrOv.Classical.propDecidable (a : Prop) : Decidable a := TrBase.byLem a isTrue isFalse

/-- As `BitVec` writes them, so that `Fin UInt32.size` converts with no power computed. -/
abbrev TrOv.UInt8.size : Nat := 2 ^ 8
abbrev TrOv.UInt16.size : Nat := 2 ^ 16
abbrev TrOv.UInt32.size : Nat := 2 ^ 32
abbrev TrOv.UInt64.size : Nat := 2 ^ 64
