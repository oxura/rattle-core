-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- What `Bridge.model` (Bridge.lean) asks of a field, proved of ℝ.
use Prim.Native.Nat as Nat
from Prim.Native.Nat use ℕ
from mathlib.Base.Codes use of_inj, of_onto, Π_coded, Σ_coded, Ω_coded, ℕ_coded
from mathlib.Base.Prop use El, iff_of_eq, prf, Ω, ⟪◌⟫
from mathlib.Base.Sets.Iter use Coded, by_paths, lift⁰, lift⁰_inj
from native.Rat.Frac use ext
from reals.Analysis.Series use
    divided, divided-suc, divided-zero, partial, partial-suc, partial-zero
from reals.Analysis.Trig use sin, sin_remainder, wave, wave-one, wave-zero
from reals.Dedekind use Above, Above-prop, Below, Below-prop, ℝ, ℝ_ext
from reals.Dedekind.Real use ℝ_archimedean, ℝ_complete, ℝ_field
from reals.Field.CompleteField use Converges, neg, whole, ½, 𝟘, 𝟙, ◌*◌, ◌+◌, ◌-◌, ◌<◌, ◌≤±◌, ◌≤◌
from reals.Field.FieldLaws use <_irrefl, mul-one, not-≤_of_<, one-mul, zero-add, zero-mul, ≤_prop
from reals.Field.Sequence use Converges-within
from reals.Field.Solve use algebra, alike, fold-rat, follows, lin, of_≡, over, reify, ring, to_≡
from reals.Field.Strict use zero-lt-one
from reals.Rational.Frac use Frac
from reals.Rational.Rat use ℚ, ℚ_set
from reals_classical.Classical use <_of_not-≤, mul-⁻¹, ≤_total, ◌⁻¹
from reals_classical.LeastUpperBound use sup
from std.Logic use ∥∥₁_map, ⊎_map, ◌↔◌, ◌∨₁◌
from std.Path use ap, subst, subst₂, sym, ◌∙◌, ◌≡◌
from std.Quot use exists_rep, mk
mod Coded where
  pub from mathlib.Base.Sets.Iter.Coded use to_path
mod Prf where
  pub from mathlib.Base.Prop.Prf use out

-- ── ℝ is coded: a real is its two halves, as functions from ℚ to Ω
instance Frac-coded : Coded Frac
Frac-coded =
    of_inj {β = ℕ × (ℕ × ℕ)} (λ f. (f.plus, (f.minus, f.den)))
      λ f g e. ext f g (λ i. (e i).0) (λ i. (e i).1.0) λ i. (e i).1.1

instance ℚ_coded : Coded ℚ
unfolding ℚ
ℚ_coded = of_onto ℚ_set mk exists_rep

halves : ℝ → (ℚ → Ω) × (ℚ → Ω)
halves x = (λ q. ⟪ Below x q ⟫, λ q. ⟪ Above x q ⟫)

iff_of_truth : {A B : Type 0} → IsProp A → IsProp B → ⟪ A ⟫ ≡ ⟪ B ⟫ → A ↔ B
iff_of_truth hA hB e =
    (λ a. Prf.out hB ((iff_of_eq e).0 (prf a)), λ b. Prf.out hA ((iff_of_eq e).1 (prf b)))

halves-inj : (x y : ℝ) → halves x ≡ halves y → x ≡ y
unfolding halves
halves-inj x y e =
    ℝ_ext x y (λ q. iff_of_truth (Below-prop x q) (Below-prop y q) λ i. (e i).0 q)
      λ q. iff_of_truth (Above-prop x q) (Above-prop y q) λ i. (e i).1 q

pub ℝ_coded : Coded ℝ
ℝ_coded =
    let c : Coded ((ℚ → Ω) × (ℚ → Ω)) = Σ_coded in
    by_paths (λ x. lift⁰ {0, 1} (c.code (halves x)))
      λ x y p. halves-inj x y (Coded.to_path c _ _ (lift⁰_inj {0, 1} _ _ p))

-- ── the order, as a truth value
abbrev pub le : ℝ → ℝ → Ω
le x y = ⟪ x ≤ y ⟫

pub out : {x y : ℝ} → El (le x y) → x ≤ y
out {x} {y} = Prf.out (≤_prop x y)

pub not-le : {x y : ℝ} → x < y → ¬ El (le y x)
not-le {x} {y} h k = not-≤_of_< x y h (out k)

pub zero≢one : ¬ (𝟘 {R = ℝ} ≡ 𝟙)
zero≢one e = <_irrefl 𝟙 (subst (λ w. w < 𝟙) e (zero-lt-one ℝ))

pub inverse : (x : ℝ) → ¬ (x ≡ 𝟘) → ∥ ((y : ℝ) × (x * y ≡ 𝟙)) ∥₁
inverse x n = ∣ (x ⁻¹, mul-⁻¹ x n) ∣₁

pub total : (x y : ℝ) → El (le x y) ∨₁ El (le y x)
total x y = ∣ ⊎_map prf prf (≤_total x y) ∣₁

pub least_upper_bound : (S : ℝ → Ω)
    → ∥ ((x : ℝ) × El (S x)) ∥₁
    → ∥ ((c : ℝ) × ((x : ℝ) → El (S x) → El (le x c))) ∥₁
    → ∥ (
        (m : ℝ) × (((x : ℝ) → El (S x) → El (le x m))
          × ((c : ℝ) → ((x : ℝ) → El (S x) → El (le x c)) → El (le m c)))) ∥₁
least_upper_bound S some bounded =
    let (m, (above, least)) =
      sup (λ x. El (S x)) some (∥∥₁_map bounded λ (c, h). (c, λ x s. out (h x s))) in
    ∣ (m, (λ x s. prf (above x s), λ c h. prf (least c λ x s. out (h x s)))) ∣₁

-- ── sin x is within m · m of x, from the remainder after two terms of its series
divided-one : (x : ℝ) → divided 1 x ≡ x
divided-one x = sym (one-mul _) ∙ divided-suc 0 x ∙ ap (λ w. x * w) (divided-zero x) ∙ mul-one x

two_terms : (x : ℝ) → partial wave 2 x ≡ x
two_terms x = rw (partial-suc wave 1 x, partial-suc wave 0 x, partial-zero wave x, wave-zero,
    wave-one, divided-one x, zero-mul, one-mul, zero-add, zero-add)

past : (m : ℝ) → m + m ≤ 𝟙 → whole 2 * m ≤ whole 3
past = over (algebra ℝ) 1 _ λ ρ. simp (reify, fold-rat ρ) λ h. lin h unfold follows in tt

pub sin_near : (x m : ℝ)
    → El (le (neg m) x)
    → El (le x m)
    → El (le (m + m) 𝟙)
    → El (le (neg (m * m)) (sin x - x)) × El (le (sin x - x) (m * m))
sin_near x m h k l =
    let near : sin x - x ≤± m * m =
      subst₂ (λ u v. sin x - u ≤± v) (two_terms x)
        (divided-suc 1 m ∙ ap (λ w. m * w) (divided-one m))
        (sin_remainder 2 x m (out h, out k) (past m (out l))) in
    (prf near.0, prf near.1)

-- ── convergence to 0, with a real ε
sub-zero : (x : ℝ) → x - 𝟘 ≡ x
sub-zero = over (algebra ℝ) 1 _ λ ρ. simp (reify, fold-rat ρ) (ring _ _ _ _ unfold alike in tt)

pub within : (s : ℕ → ℝ)
    → Converges s 𝟘
    → (e : ℝ) → ¬ El (le e 𝟘)
    → ∥ ((M : ℕ) × ((n : ℕ) → El (le (neg e) (s (Nat.◌+◌ M n))) × El (le (s (Nat.◌+◌ M n)) e))) ∥₁
within s c e n = ∥∥₁_map (Converges-within s 𝟘 c e (<_of_not-≤ 𝟘 e λ h. n (prf h))) λ (M, h). (M,
    λ k.
      let near : s (Nat.◌+◌ M k) ≤± e = subst (λ u. u ≤± e) (sub-zero _) (h (Nat.◌+◌ M k) omega) in
      (prf near.0, prf near.1))

pub half_of_double : (σ : ℝ) → σ + σ ≡ 𝟙 → σ ≡ ½
half_of_double =
    over (algebra ℝ) 1 _ λ ρ. simp (reify, fold-rat ρ) λ e. to_≡ (lin (of_≡ e) unfold follows in tt)
