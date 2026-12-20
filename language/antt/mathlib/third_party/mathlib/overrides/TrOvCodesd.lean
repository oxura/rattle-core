-- Copyright (c) 2018 Patrick Massot. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Patrick Massot, Kevin Buzzard, Kim Morrison, Johan Commelin, Chris Hughes,
--   Johannes Hölzl, Yury Kudryashov
-- Copyright (c) 2020 Patrick Massot. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Eric Wieser
-- Copyright (c) 2019 Amelia Livingston. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Amelia Livingston, Jireh Loreaux
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Mario Carneiro
-- Copyright (c) 2017 Mario Carneiro. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Mario Carneiro
-- Copyright (c) 2020 Johan Commelin. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johan Commelin
-- Copyright (c) 2018 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Kenny Lau, Johan Commelin, Mario Carneiro, Kevin Buzzard,
-- Amelia Livingston, Yury Kudryashov, Yakov Pechersky
-- Copyright (c) 2018 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Kenny Lau, Johan Commelin, Mario Carneiro, Kevin Buzzard,
-- Amelia Livingston, Yury Kudryashov
-- Copyright (c) 2020 Kexing Ying. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kexing Ying
-- Copyright (c) 2020 Kenny Lau. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kenny Lau, Antoine Chambert-Loir
-- Copyright (c) 2020 Anne Baanen. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Nathaniel Thomas, Jeremy Avigad, Johannes Hölzl, Mario Carneiro, Anne Baanen,
--   Frédéric Dupuis, Heather Macbeth
-- Copyright (c) 2020 Eric Wieser. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Eric Wieser
-- Copyright (c) 2015 Nathaniel Thomas. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Nathaniel Thomas, Jeremy Avigad, Johannes Hölzl, Mario Carneiro
-- Copyright (c) 2020 Yury Kudryashov. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Yury Kudryashov
-- Copyright (c) 2020 Ashvni Narayanan. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Ashvni Narayanan
-- Copyright (c) 2018 Kenny Lau. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kenny Lau, Yury Kudryashov
-- Copyright (c) 2021 Oliver Nash. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Oliver Nash
-- Copyright (c) 2022 Jireh Loreaux. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jireh Loreaux
-- Copyright (c) 2020 Anne Baanen. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Anne Baanen
-- Copyright (c) 2020 Nicolò Cavalleri. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Nicolò Cavalleri, Yury Kudryashov
-- Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jan-David Salchow, Sébastien Gouëzel, Jean Lo, Yury Kudryashov, Frédéric Dupuis,
--   Heather Macbeth
-- Copyright (c) 2019 Oliver Nash. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Oliver Nash
-- Copyright (c) 2017 Johannes Hölzl. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Johannes Hölzl, Kim Morrison
-- Modified by Anthropic, 2026-12-13
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Finsupp.Defs
/-! A bundled map or subobject is told by its function or its set, whether or not the types have codes. The axiom isn't assumed: NAMES.tsv maps it to a lemma of the library's Base. -/
set_option autoImplicit false
set_option linter.auxLemma false
universe u1 u2 u3 u4 u5

@[elab_as_elim] axiom TrBase.subst {α : Sort u1} {p : α → Prop} {a b : α} (h : a = b) (m : p a) : p b

theorem TrOv.ZeroHom.«funLike._proof_1» : type_of% @ZeroHom.funLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.AddMonoidHom.«instFunLike._proof_1» : type_of% @AddMonoidHom.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨⟨f, f1⟩, f2⟩ ⟨⟨g, g1⟩, g2⟩ (h : f = g); revert g1 g2
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.AddHom.«funLike._proof_1» : type_of% @AddHom.funLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.OneHom.«funLike._proof_1» : type_of% @OneHom.funLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.MonoidHom.«instFunLike._proof_1» : type_of% @MonoidHom.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨⟨f, f1⟩, f2⟩ ⟨⟨g, g1⟩, g2⟩ (h : f = g); revert g1 g2
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.MulHom.«funLike._proof_1» : type_of% @MulHom.funLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.MonoidWithZeroHom.«funLike._proof_1» : type_of% @MonoidWithZeroHom.funLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨⟨f, f1⟩, f2, f3⟩ ⟨⟨g, g1⟩, g2, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.NonUnitalRingHom.«instFunLike._proof_1» : type_of% @NonUnitalRingHom.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨⟨f, f1⟩, f2, f3⟩ ⟨⟨g, g1⟩, g2, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.RingHom.«instFunLike._proof_1» : type_of% @RingHom.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩ ⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩ (h : f = g); revert g1 g2 g3 g4
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.Function.«instFunLikeEmbedding._proof_1» : type_of% @Function.instFunLikeEmbedding._proof_1.{u1, u2} := by
  rintro _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.RelEmbedding.«instFunLike._proof_1» : type_of% @RelEmbedding.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨⟨f, f1⟩, f2⟩ ⟨⟨g, g1⟩, g2⟩ (h : f = g); revert g1 g2
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.RelHom.«instFunLike._proof_1» : type_of% @RelHom.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.OrderHom.«instFunLike._proof_1» : type_of% @OrderHom.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.AddSubsemigroup.«instSetLike._proof_1» : type_of% @AddSubsemigroup.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.Subsemigroup.«instSetLike._proof_1» : type_of% @Subsemigroup.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.Submonoid.«instSetLike._proof_1» : type_of% @Submonoid.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨⟨f, f1⟩, f2⟩ ⟨⟨g, g1⟩, g2⟩ (h : f = g); revert g1 g2
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.AddSubmonoid.«instSetLike._proof_1» : type_of% @AddSubmonoid.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨⟨f, f1⟩, f2⟩ ⟨⟨g, g1⟩, g2⟩ (h : f = g); revert g1 g2
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.AddSubgroup.«instSetLike._proof_1» : type_of% @AddSubgroup.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨⟨⟨f, f1⟩, f2⟩, f3⟩ ⟨⟨⟨g, g1⟩, g2⟩, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.Subgroup.«instSetLike._proof_1» : type_of% @Subgroup.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨⟨⟨f, f1⟩, f2⟩, f3⟩ ⟨⟨⟨g, g1⟩, g2⟩, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.«instFunLikeMulActionHom._proof_1» : type_of% @instFunLikeMulActionHom._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.«instFunLikeAddActionHom._proof_1» : type_of% @instFunLikeAddActionHom._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.MulDistribMulActionHom.«instFunLike._proof_1» : type_of% @MulDistribMulActionHom.instFunLike._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ _ _ _ _ ⟨⟨f, f1⟩, f2, f3⟩ ⟨⟨g, g1⟩, g2, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.MulSemiringActionHom.«instFunLike._proof_1» : type_of% @MulSemiringActionHom.instFunLike._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ _ _ _ _ ⟨⟨⟨f, f1⟩, f2, f3⟩, f4, f5⟩ ⟨⟨⟨g, g1⟩, g2, g3⟩, g4, g5⟩ (h : f = g); revert g1 g2 g3 g4 g5
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.DistribMulActionHom.«instFunLike._proof_1» : type_of% @DistribMulActionHom.instFunLike._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ _ _ _ _ ⟨⟨f, f1⟩, f2, f3⟩ ⟨⟨g, g1⟩, g2, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.LinearMap.«instFunLike._proof_1» : type_of% @LinearMap.instFunLike._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ _ _ _ _ ⟨⟨f, f1⟩, f2⟩ ⟨⟨g, g1⟩, g2⟩ (h : f = g); revert g1 g2
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.SubMulAction.«instSetLike._proof_1» : type_of% @SubMulAction.instSetLike._proof_1.{u1, u2} := by
  rintro _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.Submodule.«setLike._proof_1» : type_of% @Submodule.setLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ _ ⟨⟨⟨f, f1⟩, f2⟩, f3⟩ ⟨⟨⟨g, g1⟩, g2⟩, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.Subsemiring.«instSetLike._proof_1» : type_of% @Subsemiring.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩ ⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩ (h : f = g); revert g1 g2 g3 g4
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.Subring.«instSetLike._proof_1» : type_of% @Subring.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩, f5⟩ ⟨⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩, g5⟩ (h : f = g); revert g1 g2 g3 g4 g5
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.AlgHom.«funLike._proof_1» : type_of% @AlgHom.funLike._proof_1.{u1, u2, u3} := by
  rintro _ _ _ _ _ _ _ _ ⟨⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩, f5⟩ ⟨⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩, g5⟩ (h : f = g); revert g1 g2 g3 g4 g5
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.NonUnitalAlgHom.«instFunLike._proof_1» : type_of% @NonUnitalAlgHom.instFunLike._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ _ _ _ _ ⟨⟨⟨f, f1⟩, f2, f3⟩, f4⟩ ⟨⟨⟨g, g1⟩, g2, g3⟩, g4⟩ (h : f = g); revert g1 g2 g3 g4
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.Subalgebra.«instSetLike._proof_1» : type_of% @Subalgebra.instSetLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ _ ⟨⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩, f5⟩ ⟨⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩, g5⟩ (h : f = g); revert g1 g2 g3 g4 g5
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.StarAlgHom.«instFunLike._proof_1» : type_of% @StarAlgHom.instFunLike._proof_1.{u1, u2, u3} := by
  rintro _ _ _ _ _ _ _ _ _ _ ⟨⟨⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩, f5⟩, f6⟩ ⟨⟨⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩, g5⟩, g6⟩ (h : f = g); revert g1 g2 g3 g4 g5 g6
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.Subfield.«instSetLike._proof_1» : type_of% @Subfield.instSetLike._proof_1.{u1} := by
  rintro _ _ ⟨⟨⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩, f5⟩, f6⟩ ⟨⟨⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩, g5⟩, g6⟩ (h : f = g); revert g1 g2 g3 g4 g5 g6
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.ContinuousMap.«instFunLike._proof_1» : type_of% @ContinuousMap.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ _ ⟨f, f1⟩ ⟨g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.ContinuousLinearMap.«funLike._proof_1» : type_of% @ContinuousLinearMap.funLike._proof_1.{u1, u2, u3, u4} := by
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨⟨⟨f, f1⟩, f2⟩, f3⟩ ⟨⟨⟨g, g1⟩, g2⟩, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.IntermediateField.«instSetLike._proof_2» : type_of% @IntermediateField.instSetLike._proof_2.{u1, u2} := by
  rintro _ _ _ _ _ ⟨⟨⟨⟨⟨f, f1⟩, f2⟩, f3, f4⟩, f5⟩, f6⟩ ⟨⟨⟨⟨⟨g, g1⟩, g2⟩, g3, g4⟩, g5⟩, g6⟩ (h : f = g); revert g1 g2 g3 g4 g5 g6
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.LieHom.«instFunLike._proof_2» : type_of% @LieHom.instFunLike._proof_2.{u1, u2, u3} := by
  rintro _ _ _ _ _ _ _ _ ⟨⟨⟨f, f1⟩, f2⟩, f3⟩ ⟨⟨⟨g, g1⟩, g2⟩, g3⟩ (h : f = g); revert g1 g2 g3
  refine TrBase.subst (a := f) (b := g) h ?_; intros; rfl

theorem TrOv.Finsupp.«instFunLike._proof_1» : type_of% @Finsupp.instFunLike._proof_1.{u1, u2} := by
  rintro _ _ _ ⟨s, f, f1⟩ ⟨t, g, g1⟩ (h : f = g); revert g1
  refine TrBase.subst (a := f) (b := g) h ?_; intro g1; revert g1
  refine fun g1 => TrBase.subst (p := fun t => ∀ g1, Finsupp.mk s f f1 = Finsupp.mk t f g1)
    (Finset.instSetLike.coe_injective (funext fun a => propext ((f1 a).trans (g1 a).symm))) (fun _ => rfl) g1
