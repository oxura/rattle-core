-- Copyright (c) 2024 Jack McKoen. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jack McKoen
-- Copyright (c) 2020 Bhavik Mehta. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Bhavik Mehta
-- Copyright (c) 2019 Kim Morrison. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kim Morrison, Markus Himmel
-- Copyright (c) 2020 Kim Morrison. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kim Morrison, Bhavik Mehta
-- Copyright (c) 2026 Jonas van der Schaaf. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jonas van der Schaaf, Dagur Asgeirsson
-- Modified by Anthropic, 2026-12-13
import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.CategoryTheory.Monad.Comonadicity
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.Condensed.Light.Sequence
import Batteries.Tactic.OpenPrivate
/-! What repeats the old bodies of `Fork.ofι` and `Cofork.ofπ`, by cases. -/
open CategoryTheory Limits
set_option linter.auxLemma false
universe a b c

theorem TrOv.CategoryTheory.Comonad.ComonadicityInternal.unitFork_π_app : type_of% @_root_.CategoryTheory.Comonad.ComonadicityInternal.unitFork_π_app.{a, b, c} := by
  intro C D _ _ F G adj B j
  cases j
  · rfl
  · exact (Comonad.ComonadicityInternal.unitFork adj B).condition

theorem TrOv.CategoryTheory.Monad.MonadicityInternal.counitCofork_ι_app : type_of% @_root_.CategoryTheory.Monad.MonadicityInternal.counitCofork_ι_app.{a, b, c} := by
  intro C D _ _ G F adj B j
  cases j
  · exact (Monad.MonadicityInternal.counitCofork adj B).condition
  · rfl

theorem TrOv.CategoryTheory.Comonad.beckCoalgebraFork_π_app : type_of% @_root_.CategoryTheory.Comonad.beckCoalgebraFork_π_app.{a, b} := by
  intro C _ T X j
  cases j <;> rfl

theorem TrOv.CategoryTheory.Monad.beckAlgebraCofork_ι_app : type_of% @_root_.CategoryTheory.Monad.beckAlgebraCofork_ι_app.{a, b} := by
  intro C _ T X j
  cases j <;> rfl

theorem TrOv.CategoryTheory.Limits.«ofιCongr._proof_2» : type_of% @ofιCongr._proof_2.{a, b} := by
  intro C _ _ X Y f P ι ι' w h j
  subst h
  exact (Category.id_comp _).symm

theorem TrOv.CategoryTheory.Limits.«isoOfι._proof_2» : type_of% @isoOfι._proof_2.{a, b} := by
  intro C _ _ X Y f s j
  cases j
  · exact (Category.id_comp _).symm
  · exact s.app_one_eq_ι_comp_left.trans (Category.id_comp _).symm

theorem TrOv.CategoryTheory.«regularOfIsPullbackSndOfRegular._proof_8» : type_of% @regularOfIsPullbackSndOfRegular._proof_8.{a, b} := by
  intro C _ P Q R S f g h k hr comm s p _ (m : s.pt ⟶ P) (z : m ≫ g = (p : s.pt ⟶ P) ≫ g)
  exact (Category.assoc m f h).trans <| (congrArg (m ≫ ·) comm).trans <| (Category.assoc m g k).symm.trans <| (congrArg (· ≫ k) z).trans <|
    (Category.assoc _ g k).trans <| (congrArg (p ≫ ·) comm.symm).trans (Category.assoc _ f h).symm

open private InternalProjectivityProof.cocone InternalProjectivityProof.cocone_ι_app from Mathlib.Condensed.Light.Sequence in
theorem TrOv.InternalProjectivityProof.cocone_ι_app : type_of% @InternalProjectivityProof.cocone_ι_app := by
  intros
  rename WalkingParallelPair => j
  cases j <;> (simp only [InternalProjectivityProof.cocone, Cocone.ofCofork, Cofork.ofπ_ι_app]; simp)
