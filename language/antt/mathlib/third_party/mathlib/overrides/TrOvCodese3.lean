-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro, Kyle Miller
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro, Kevin Buzzard, Yury Kudryashov
-- Copyright (c) 2018 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Kenny Lau, Johan Commelin, Mario Carneiro, Kevin Buzzard,
-- Amelia Livingston, Yury Kudryashov
-- Copyright (c) 2020 Anne Baanen. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Nathaniel Thomas, Jeremy Avigad, Johannes Hölzl, Mario Carneiro, Anne Baanen,
--   Frédéric Dupuis, Heather Macbeth
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro, Jeremy Avigad
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Jeremy Avigad, Yury Kudryashov
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro
-- Copyright (c) 2018 Kenny Lau. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kenny Lau, Yury Kudryashov
-- Modified by Anthropic, 2026-12-13
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Order
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Algebra.Defs
/-! Finite sets, topologies and submodules, with no code of the type beneath. The axioms aren't assumed: NAMES.tsv maps each to what the library's Base has. -/
set_option autoImplicit false
set_option linter.auxLemma false
set_option linter.unusedVariables false
universe u v w u1 u2 u3 u4 u5 u6

@[elab_as_elim] axiom TrBase.subst {α : Sort u} {p : α → Prop} {a b : α} (h : a = b) (m : p a) : p b
axiom TrBase.symLaw {α : Sort u} {a b : α} (h : a = b) : b = a
axiom TrBase.transLaw {α : Sort u} {a b c : α} (h : a = b) (k : b = c) : a = c
axiom TrBase.apLaw {α : Sort u} {β : Sort v} (f : α → β) {a b : α} (h : a = b) : f a = f b
open TrBase

axiom TrBase.IsSet (β : Type u) : Prop
axiom TrBase.IsSet.ofEquiv {β : Type u} {γ : Type} (e : β ≃ γ) : IsSet β
axiom TrBase.IsSet.sub {α : Type u} {p q : α → Prop} (h : ∀ a, q a → p a) (s : IsSet (Subtype p)) : IsSet (Subtype q)
axiom TrBase.IsSet.union {α : Type u} {p q : α → Prop} (s : IsSet (Subtype p)) (t : IsSet (Subtype q)) :
    IsSet (Subtype fun a => p a ∨ q a)
axiom TrBase.IsSet.empty (α : Type u) : IsSet (Subtype fun _ : α => False)
axiom TrBase.withCode {β : Type u} {r : Prop} (s : IsSet β) (k : ∀ γ : Type u, (γ ≃ β) → r) : r
axiom TrBase.along {γ β : Type u} {δ : Type} (e : γ ≃ β) (f : γ ≃ δ) : β ≃ δ

local macro "cancel(" e:term ", " h:term ")" : term =>
  `(transLaw (symLaw (Equiv.left_inv $e _)) (transLaw (apLaw (Equiv.invFun $e) $h) (Equiv.left_inv $e _)))
local macro "back(" e:term ", " h:term ")" : term =>
  `(Finite.rec (motive := fun _ => Finite _) (fun f => Finite.intro (along $e f)) $h)

theorem TrOv.Set.Finite.subset : type_of% @Set.Finite.subset.{u1} :=
  fun {_ s} hs t ht => Finite.rec (motive := fun _ => Finite t) (fun {n} e =>
    withCode (IsSet.sub (p := (· ∈ s)) (q := (· ∈ t)) ht (IsSet.ofEquiv e)) fun γ i =>
      back(i, Finite.of_injective (β := Fin n) (fun x : γ => e.toFun ⟨(i.toFun x).1, ht (i.toFun x).2⟩) fun x y h =>
        cancel(i, subst (p := fun a => ∀ m, i.toFun x = ⟨a, m⟩) (apLaw Subtype.val cancel(e, h)) (fun _ => rfl) (i.toFun y).2))) hs

theorem TrOv.Set.finite_empty : type_of% @Set.finite_empty.{u1} :=
  fun {α} => withCode (β := (∅ : Set α))
    (IsSet.sub (p := fun _ : α => False) (fun _ => id) (IsSet.empty α)) fun γ i =>
      back(i, Finite.of_injective (β := Fin 0) (fun x : γ => (i.toFun x).2.elim) fun x => (i.toFun x).2.elim)

theorem TrOv.Set.Finite.union : type_of% @Set.Finite.union.{u1} :=
  fun {_ s t} hs ht => Finite.rec (motive := fun _ => Finite ↥(s ∪ t)) (fun {n} e => Finite.rec (motive := fun _ => Finite ↥(s ∪ t)) (fun {m} f =>
    withCode (IsSet.union (p := (· ∈ s)) (q := (· ∈ t)) (IsSet.ofEquiv e) (IsSet.ofEquiv f)) fun γ i =>
      have hs : Finite {x : γ | (i.toFun x).1 ∈ s} :=
        Finite.of_injective (β := Fin n) (fun x => e.toFun ⟨(i.toFun x.1).1, x.2⟩) fun x y h => Subtype.ext
          cancel(i, subst (p := fun a => ∀ m, i.toFun x.1 = ⟨a, m⟩) (apLaw Subtype.val cancel(e, h)) (fun _ => rfl) (i.toFun y.1).2)
      have ht : Finite {x : γ | (i.toFun x).1 ∈ t} :=
        Finite.of_injective (β := Fin m) (fun x => f.toFun ⟨(i.toFun x.1).1, x.2⟩) fun x y h => Subtype.ext
          cancel(i, subst (p := fun a => ∀ m, i.toFun x.1 = ⟨a, m⟩) (apLaw Subtype.val cancel(f, h)) (fun _ => rfl) (i.toFun y.1).2)
      back(i, @Finite.of_injective γ _ (Finite.Set.finite_union {x : γ | (i.toFun x).1 ∈ s} {x : γ | (i.toFun x).1 ∈ t})
        (fun x => ⟨x, (i.toFun x).2⟩) fun _ _ h => congrArg Subtype.val h)) ht) hs

theorem TrOv.Submodule.«instInfSet._proof_2» : type_of% @Submodule.instInfSet._proof_2.{u1, u2} :=
  fun _ _ _ h k _ m => m.elim fun s e => subst (p := fun t : Set _ => _ ∈ t) e fun _ l => l.elim fun n d =>
    subst (p := fun t : Set _ => _ ∈ t) d (s.add_mem' (h _ ⟨s, rfl⟩ _ ⟨n, rfl⟩) (k _ ⟨s, rfl⟩ _ ⟨n, rfl⟩))

theorem TrOv.Submodule.«instInfSet._proof_3» : type_of% @Submodule.instInfSet._proof_3.{u1, u2} :=
  fun _ _ m => m.elim fun s e => subst (p := fun t : Set _ => _ ∈ t) e fun _ l => l.elim fun _ d =>
    subst (p := fun t : Set _ => _ ∈ t) d s.zero_mem'

theorem TrOv.Submodule.«instInfSet._proof_5» : type_of% @Submodule.instInfSet._proof_5.{u1, u2} :=
  fun _ c _ h _ m => m.elim fun s e => subst (p := fun t : Set _ => _ ∈ t) e fun _ l => l.elim fun n d =>
    subst (p := fun t : Set _ => _ ∈ t) d (s.smul_mem' c (h _ ⟨s, rfl⟩ _ ⟨n, rfl⟩))

theorem TrOv.Submodule.«instTop._proof_1» : type_of% @Submodule.instTop._proof_1.{u1} :=
  fun _ _ => trivial

theorem TrOv.Submodule.«instTop._proof_2» : type_of% @Submodule.instTop._proof_2.{u1} :=
  trivial

theorem TrOv.AddSubmonoid.«instTop._proof_1» : type_of% @AddSubmonoid.instTop._proof_1.{u1} :=
  fun _ _ => trivial

theorem TrOv.AddSubmonoid.«instTop._proof_2» : type_of% @AddSubmonoid.instTop._proof_2.{u1} :=
  trivial

theorem TrOv.LinearEquiv.«instEquivLike._proof_1» : type_of% @LinearEquiv.instEquivLike._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨⟨⟨f, f1⟩, f2⟩, f', f3, f4⟩ ⟨⟨⟨g, g1⟩, g2⟩, g', g3, g4⟩ (h : f = g) (k : f' = g'); revert g1 g2 g3 g4
  refine subst (a := f) (b := g) h ?_; refine subst (a := f') (b := g') k ?_; intros; rfl

theorem TrOv.TopologicalSpace.«coinduced._proof_2» : type_of% @TopologicalSpace.coinduced._proof_2.{u1, u2} :=
  fun _ t _ _ => t.isOpen_inter _ _

theorem TrOv.TopologicalSpace.«coinduced._proof_1» : type_of% @TopologicalSpace.coinduced._proof_1.{u1, u2} :=
  fun f t s h => Eq.subst (motive := t.IsOpen)
    (funext fun x => propext ⟨fun m => m.elim fun _ k => k.1.elim fun v l => ⟨v, l.1, subst (p := fun w : Set _ => x ∈ w) (symLaw l.2) k.2⟩,
      fun m => m.elim fun v k => ⟨f ⁻¹' v, ⟨v, k.1, rfl⟩, k.2⟩⟩ : ⋃₀ {w | ∃ v ∈ s, f ⁻¹' v = w} = f ⁻¹' ⋃₀ s)
    (t.isOpen_sUnion _ fun _ m => m.elim fun v k => subst (p := t.IsOpen) k.2 (h v k.1))

theorem TrOv.TopologicalSpace.«induced._proof_3» : type_of% @TopologicalSpace.induced._proof_3.{u1, u2} :=
  fun _ t => ⟨Set.univ, t.isOpen_univ, rfl⟩

theorem TrOv.TopologicalSpace.«induced._proof_1» : type_of% @TopologicalSpace.induced._proof_1.{u1, u2} :=
  fun f t s _ h k => h.elim fun a h => k.elim fun b k =>
    ⟨a ∩ b, t.isOpen_inter _ _ h.1 k.1, transLaw (apLaw (· ∩ f ⁻¹' b) h.2) (apLaw (s ∩ ·) k.2)⟩

theorem TrOv.TopologicalSpace.«induced._proof_2» : type_of% @TopologicalSpace.induced._proof_2.{u1, u2} :=
  fun f t S h => ⟨⋃₀ {v | t.IsOpen v ∧ f ⁻¹' v ∈ S}, t.isOpen_sUnion _ fun _ m => m.1, funext fun x => propext
    ⟨fun m => m.elim fun v k => ⟨f ⁻¹' v, k.1.2, k.2⟩, fun m => m.elim fun w k => (h w k.1).elim fun v l =>
      ⟨v, ⟨l.1, subst (p := (· ∈ S)) (symLaw l.2) k.1⟩, subst (p := fun w : Set _ => x ∈ w) (symLaw l.2) k.2⟩⟩⟩
