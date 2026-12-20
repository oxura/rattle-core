# Notation

Each operator and symbol of the library, with its code if it is a statement, how tightly it binds, the term of Lean's for which it stands, and its module.
On a header's line an operator has `◌` for each argument: `◌≤◌`, `⟦◌⟧`. Brackets that take a list go on to six entries, and each number of entries is a name of its own: `｛◌，◌｝ᶠ`, `｛◌，◌，◌｝ᶠ`. The wide comma only separates the entries of a bracket.

Some texts that AnTT accepts mean another thing than in Lean: `closure s ᶜ`, `ℝ# (1 / 2)`, `M →ₗ⟨ R ⟩ N → P`. [`GUIDE.md`](GUIDE.md) says what to write, under "How to read a statement".

## The language, and names that are symbols

| Write | Binds | Lean |
|---|---|---|
| `A → B` | loosest, right | `A → B`; `(x : A) → B x` is `∀ x, B x` |
| `A × B` | tighter than `∨₁`, looser than `¬` | `A ∧ B`, `A × B`; `(x : A) × B x` is a pair with its proof or value |
| `¬ A` | 3 | `¬ A` |
| `∃ λ x. P x` |  | `∃ x, P x` |
| `∥ A ∥₁` |  | `Nonempty A`, with `∣ a ∣₁` for its proof |
| `Ω` |  | `Prop` |
| `ℕ` |  | `Nat`; `ℕ# 2` tells a numeral its type |
| `ℤ` |  | `Int` |
| `⇑ x` |  | into a type synonym or an arrow |
| `⇓ x` |  | out of it |

## Base

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `#' n` |  |  | `OfNat.ofNat n` | `Base.Notation` |
| `- a` |  | 75 right | `Neg.neg a` | `Base.Notation` |
| `Acc r x` | `Accᵖ r x` |  | `Acc r x` | `Base.Primitives` |
| `Nonempty α` | `Nonemptyᵖ α` |  | `Nonempty α` | `Base.Logic` |
| `insert a s` |  |  | `Insert.insert a s` | `Base.Notation` |
| `int_cast a` |  |  | `IntCast.intCast a` | `Base.Notation` |
| `max a b` |  |  | `Max.max a b` | `Base.Notation` |
| `min a b` |  |  | `Min.min a b` | `Base.Notation` |
| `nat_cast a` |  |  | `NatCast.natCast a` | `Base.Notation` |
| `¬ᵖ p` |  | 40 | `Not p` | `Base.Logic` |
| `↥₁ a` |  | 1000 right | here: `↥₁◌ ⦃d⦄ s = d.sort s` | `Base.Notation` |
| `↥ a` |  | 1000 right | `↥a` | `Base.Notation` |
| `∀ᵖ p` |  |  | `∀ x, p x` | `Base.Logic` |
| `∃ᵖ p` |  |  | `Exists p` | `Base.Logic` |
| `∅` |  |  | `EmptyCollection.emptyCollection` | `Base.Notation` |
| `⊤ᵖ` |  |  | `True` | `Base.Logic` |
| `⊥ᵖ` |  |  | `False` | `Base.Logic` |
| `a % b` |  | 70 left | `HMod.hMod a b` | `Base.Notation` |
| `hp & hq` |  | 35 right | here: `hp & hq = El-and.1 (hp, hq)` | `Base.Solve` |
| `a * b` |  | 70 left | `HMul.hMul a b` | `Base.Notation` |
| `a *⟬ i ⟭ b` |  | 70 left | here: `a *⟬ i ⟭ b = ◌*◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a ++ b` |  | 65 left | `HAppend.hAppend a b` | `Base.Notation` |
| `a +ᵥ b` |  | 65 right | `HVAdd.hVAdd a b` | `Base.Notation` |
| `a +ᵥ⟬ i ⟭ b` |  | 65 right | here: `a +ᵥ⟬ i ⟭ b = ◌+ᵥ◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a + b` |  | 65 left | `HAdd.hAdd a b` | `Base.Notation` |
| `a +⟬ i ⟭ b` |  | 65 left | here: `a +⟬ i ⟭ b = ◌+◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a - b` |  | 65 left | `HSub.hSub a b` | `Base.Notation` |
| `a -⟬ i ⟭ b` |  | 65 left | here: `a -⟬ i ⟭ b = ◌-◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a / b` |  | 70 left | `HDiv.hDiv a b` | `Base.Notation` |
| `a /⟬ i ⟭ b` |  | 70 left | here: `a /⟬ i ⟭ b = ◌/◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a <∎⟨ p ⟩` |  | 3 | here: `a <∎⟨ p ⟩ = p` | `Base.Lemmas` |
| `a <≡⟨ p ⟩ q` |  | 2 right | here: `a <≡⟨ p ⟩ q = lt_of_lt_of_eq p q` | `Base.Lemmas` |
| `a < b` | `a <ᵖ b` | 50 | `a < b` | `Base.Notation` |
| `a <⟬ i ⟭ b` | `a <ᵖ⟬ i ⟭ b` | 50 | here: `a <⟬ i ⟭ b = ◌<◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a > b` | `a >ᵖ b` | 50 | `a > b` | `Base.Notation` |
| `x ^ₙ n` |  | 80 right | `HPow.hPow x n` at `Nat` | `Base.Notation` |
| `x ^ n` |  | 80 right | `HPow.hPow x n` | `Base.Notation` |
| `a ^⟬ i ⟭ b` |  | 80 right | here: `a ^⟬ i ⟭ b = ◌^◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a • b` |  | 73 right | `HSMul.hSMul a b` | `Base.Notation` |
| `a •⟬ i ⟭ b` |  | 73 right | here: `a •⟬ i ⟭ b = ◌•◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a ⁻¹` |  | 1024 left | `Inv.inv a` | `Base.Notation` |
| `p →ᵖ q` |  | 25 right | `p → q` | `Base.Logic` |
| `a ∈ s` | `a ∈ᵖ s` | 50 | `Membership.mem s a` | `Base.Notation` |
| `a ∈⟬ i ⟭ b` | `a ∈ᵖ⟬ i ⟭ b` | 50 | here: `a ∈⟬ i ⟭ b = ◌∈◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a ∉ s` | `a ∉ᵖ s` | 50 | `¬ Membership.mem s a` | `Base.Notation` |
| `a ∖ b` |  | 70 | `SDiff.sdiff a b` | `Base.Notation` |
| `a ∣ b` | `a ∣ᵖ b` | 50 | `a ∣ b` | `Base.Notation` |
| `a ∣⟬ i ⟭ b` | `a ∣ᵖ⟬ i ⟭ b` | 50 | here: `a ∣⟬ i ⟭ b = ◌∣◌ ⦃i = i⦄ a b` | `Base.Given` |
| `p ∧ᵖ q` |  | 35 right | `And p q` | `Base.Logic` |
| `p ∨ᵖ q` |  | 30 right | `Or p q` | `Base.Logic` |
| `a ∩ b` |  | 70 left | `Inter.inter a b` | `Base.Notation` |
| `a ∩⟬ i ⟭ b` |  | 70 left | here: `a ∩⟬ i ⟭ b = ◌∩◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a ∪ b` |  | 65 left | `Union.union a b` | `Base.Notation` |
| `a ∪⟬ i ⟭ b` |  | 65 left | here: `a ∪⟬ i ⟭ b = ◌∪◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a ≐ b` |  | 4 | here: `a ≐ b = El (a ≡ᵖ b)` | `Base.Logic` |
| `a ≡<⟨ p ⟩ q` |  | 2 right | here: `a ≡<⟨ p ⟩ q = lt_of_eq_of_lt p q` | `Base.Lemmas` |
| `a ≡≤⟨ p ⟩ q` |  | 2 right | here: `a ≡≤⟨ p ⟩ q = le_of_eq_of_le p q` | `Base.Lemmas` |
| `a ≢ b` | `a ≢ᵖ b` | 4; the code 50 | `Ne a b` | `Base.Notation` |
| `a ≤∎⟨ p ⟩` |  | 3 | here: `a ≤∎⟨ p ⟩ = p` | `Base.Lemmas` |
| `a ≤≡⟨ p ⟩ q` |  | 2 right | here: `a ≤≡⟨ p ⟩ q = le_of_le_of_eq p q` | `Base.Lemmas` |
| `a ≤ b` | `a ≤ᵖ b` | 50 | `a ≤ b` | `Base.Notation` |
| `a ≤⟬ i ⟭ b` | `a ≤ᵖ⟬ i ⟭ b` | 50 | here: `a ≤⟬ i ⟭ b = ◌≤◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a ≥ b` | `a ≥ᵖ b` | 50 | `a ≥ b` | `Base.Notation` |
| `a ≭ b` |  | 4 | here: `a ≭ b = El (¬ᵖ (a ≡ᵖ b))` | `Base.Logic` |
| `a ⊂ₗ b` | `a ⊂ₗᵖ b` | 50 | `SSubset a b` | `Base.Notation` |
| `a ⊆ₗ b` | `a ⊆ₗᵖ b` | 50 | `Subset a b` | `Base.Notation` |
| `a ⊓ b` |  | 69 left | `Min.min a b` | `Base.Notation` |
| `a ⊓⟬ i ⟭ b` |  | 69 left | here: `a ⊓⟬ i ⟭ b = ◌⊓◌ ⦃i = i⦄ a b` | `Base.Given` |
| `a ⊔ b` |  | 68 left | `Max.max a b` | `Base.Notation` |
| `a ⊔⟬ i ⟭ b` |  | 68 left | here: `a ⊔⟬ i ⟭ b = ◌⊔◌ ⦃i = i⦄ a b` | `Base.Given` |
| `p ⟺ q` |  | 0 | here: `p ⟺ q = El (p ↔ᵖ q)` | `Base.Logic` |
| `h ⬝₀` |  | 200 left | here: `h ⬝₀ = (El-and.0 h).0` | `Base.Steps` |
| `h ⬝₁` |  | 200 left | here: `h ⬝₁ = (El-and.0 h).1` | `Base.Steps` |
| `h ⬝ x` |  | 200 left | here: `h ⬝ x = El-all.0 h x` | `Base.Steps` |
| `⟦ a ⟧` |  |  | `⇑a` | `Base.Notation` |
| `⟨ a ⟩` |  |  | here: `⟨◌⟩ α ⦃c⦄ = record { carrier = α; coded = c }` | `Base.Codes` |
| `⟪ A ⟫` |  |  | here: `⟪ A ⟫ = truth (lem ∥ A ∥₁ squash₁)` | `Base.Prop` |
| `｛ a ｝` |  |  | `Singleton.singleton a` | `Base.Notation` |
| `𝟘` |  |  | `OfNat.ofNat 0` | `Base.Notation` |
| `𝟙` |  |  | `OfNat.ofNat 1` | `Base.Notation` |

## AnTT's std

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `p ↔ q` | `p ↔ᵖ q` | 0; the code 20 | `Iff p q` | `std.Logic` |
| `x ∎` |  | 3 | here: `x ∎ = refl` | `std.Path` |
| `a ∙ b` |  | 30 right | `Eq.trans a b` | `std.Path` |
| `a ∨₁ b` |  | 1 right | `A ∨ B` | `std.Logic` |
| `a ∷ b` |  | 67 right | `List.cons a b` | `std.List` |
| `a ≃ b` |  | 0 | `Equiv a b` | `std.Equiv` |
| `a ≡ b` | `a ≡ᵖ b` | 4; the code 50 | `Eq a b` | `std.Path` |
| `x ≡⟨ p ⟩ q` |  | 2 right | here: `x ≡⟨ p ⟩ q = p ∙ q` | `std.Path` |
| `a ⊎ b` |  | 1 right | `Sum a b` | `std.Logic` |

## Core

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `classical` |  |  | `Classical.propDecidable` | `Core.Classical` |
| `classical_eq` |  |  | `Classical.decEq` | `Core.Classical` |
| `classical_pred` |  |  | `Classical.decPred` | `Core.Classical` |
| `classical_rel` |  |  | `Classical.decRel` | `Core.Classical` |
| `diteᶜ c t e` |  |  | `dite c (Classical.propDecidable c) t e` | `Core.Classical` |
| `ifᶜ c then t else e` |  | 0 right | `ite c (Classical.propDecidable c) t e` | `Core.Classical` |
| `if c then t else e` |  | 0 right | `ite c t e` | `Core.Prelude` |
| `pure⟨ i ⟩ a` |  |  | `Pure.pure i a` | `Core.Prelude` |
| `a != b` |  | 50 | `bne a b` | `Core.Core` |
| `a &&& b` |  | 60 left | `HAnd.hAnd a b` | `Core.Prelude` |
| `a *⟨ i ⟩ b` |  | 70 left | `HMul.hMul a b` | `Core.Prelude` |
| `a +⟨ i ⟩ b` |  | 65 left | `HAdd.hAdd a b` | `Core.Prelude` |
| `f <$> x` |  | 100 right | `Functor.map f x` | `Core.Prelude` |
| `f <$>⟨ i ⟩ x` |  | 100 right | `Functor.map f x` | `Core.Prelude` |
| `l₁ <+: l₂` | `l₁ <+:ᵖ l₂` | 50 | `List.IsPrefix l₁ l₂` | `Core.Data.List.Basic` |
| `l₁ <+ l₂` | `l₁ <+ᵖ l₂` | 50 | `List.Sublist l₁ l₂` | `Core.Data.List.Basic` |
| `l₁ <:+: l₂` | `l₁ <:+:ᵖ l₂` | 50 | `List.IsInfix l₁ l₂` | `Core.Data.List.Basic` |
| `l₁ <:+ l₂` | `l₁ <:+ᵖ l₂` | 50 | `List.IsSuffix l₁ l₂` | `Core.Data.List.Basic` |
| `a <<< b` |  | 75 left | `HShiftLeft.hShiftLeft a b` | `Core.Prelude` |
| `a == b` |  | 50 | `BEq.beq a b` | `Core.Prelude` |
| `x >>= f` |  | 55 left | `Bind.bind x f` | `Core.Prelude` |
| `x >>=⟨ i ⟩ f` |  | 55 left | `Bind.bind i x f` | `Core.Prelude` |
| `a >>> b` |  | 75 left | `HShiftRight.hShiftRight a b` | `Core.Prelude` |
| `a ^^^ b` |  | 58 left | `HXor.hXor a b` | `Core.Prelude` |
| `a ^^ b` |  | 33 left | `Bool.xor a b` | `Core.Data.Bool` |
| `a \|\|\| b` |  | 55 left | `HOr.hOr a b` | `Core.Prelude` |
| `l₁ ~ l₂` | `l₁ ~ᵖ l₂` | 50 | `List.Perm l₁ l₂` | `Core.Data.List.Basic` |
| `m ×10⁻ e` |  | 90 | `OfScientific.ofScientific m true e` | `Core.Data.OfScientific.Basic` |
| `a •⟨ i ⟩ b` |  | 73 right | `HSMul.hSMul a b` | `Core.Prelude` |
| `f ∘ g` |  | 90 right | `Function.comp f g` | `Core.Prelude` |
| `a ≈ b` | `a ≈ᵖ b` | 50 | `HasEquiv.Equiv a b` | `Core.Core` |
| `a ≍ b` | `a ≍ᵖ b` | 4; the code 50 | `HEq a b` | `Core.Prelude` |
| `s ⊂ t` | `s ⊂ᵖ t` | 50 | `s ⊂ t`: `s < t` on sets, `s ⊂ₗ t` on multisets | `Core.Prelude` |
| `s ⊃ t` | `s ⊃ᵖ t` | 50 | `s ⊃ t`, which is `t ⊂ s` | `Core.Prelude` |
| `s ⊆ t` | `s ⊆ᵖ t` | 50 | `s ⊆ t`: `s ≤ t` on sets, `s ⊆ₗ t` on lists and multisets | `Core.Prelude` |
| `s ⊇ t` | `s ⊇ᵖ t` | 50 | `s ⊇ t`, which is `t ⊆ s` | `Core.Prelude` |
| `l ⟬ i ⟭' h` |  | 1024 left | `GetElem.getElem l i h` | `Core.GetElem` |
| `l ⟬ i ⟭?` |  | 1024 left | `GetElem?.getElem? l i` | `Core.GetElem` |
| `a ⟬ i ⟭ᵃ' h` |  | 1024 left | `GetElem.getElem a i h` | `Core.GetElem` |
| `a ⟬ i ⟭ᵃ?` |  | 1024 left | `GetElem?.getElem? a i` | `Core.GetElem` |
| `⟮ a ∶ p ， h ⟯` |  |  | `Subtype.mk p a h` | `Core.Prelude` |
| `⟮ a ， h ⟯` |  |  | `Subtype.mk a h` | `Core.Prelude` |
| `（ a ， b ）` |  |  | `Prod.mk a b`; `（ a ， b ， c ）` is `Prod.mk a (Prod.mk b c)` | `Core.Prelude` |
| `｛ a ｝⟨ β ⟩` |  |  | `Singleton.singleton β a` | `Core.Core` |

## Algebra

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `# n` |  | 1000 | `Nat.cast n`, for a numeral | `Algebra.Arithmetic.NatCast` |
| `#⟨ R ⟩ n` |  |  | `Nat.cast R n`, for a numeral | `Algebra.Arithmetic.NatCast` |
| `-# n` |  | 80 right | `Neg.neg (Nat.cast n)`, for a numeral | `Algebra.Arithmetic.NatCast` |
| `-⟨ n +1⟩` |  |  | `Int.negSucc n` | `Algebra.Arithmetic.Int` |
| `Additive.of_mul· a` |  |  | `DFunLike.coe Additive.ofMul a` | `Algebra.Group.TypeTags.Basic.Additive` |
| `Additive.to_mul· a` |  |  | `DFunLike.coe Additive.toMul a` | `Algebra.Group.TypeTags.Basic.Additive` |
| `ChainComplexᶜ 𝒱 α` |  |  | the category on `ChainComplex V α` | `Algebra.Homology.HomologicalComplex` |
| `CochainComplex.Plusᶜ 𝒞` |  |  | the category on `CochainComplex.Plus C` | `Algebra.Homology.CochainComplexPlus.CochainComplex` |
| `CochainComplex.shift 𝒞` |  |  | `CochainComplex.instHasShiftInt 𝒞` | `Algebra.Homology.HomotopyCategory.Shift.CochainComplex` |
| `CochainComplexᶜ 𝒱 α` |  |  | the category on `CochainComplex V α` | `Algebra.Homology.HomologicalComplex` |
| `DerivedCategoryᶜ 𝒞` |  |  | `instCategoryDerivedCategory 𝒞` | `Algebra.Homology.DerivedCategory.Basic` |
| `FgModuleCatᶜ R` |  |  | the category on `FGModuleCat R` | `Algebra.Category.FgModuleCat.Basic` |
| `FreeAddMonoid.to_list· a` |  |  | `DFunLike.coe FreeAddMonoid.toList a` | `Algebra.FreeMonoid.Basic.FreeAddMonoid` |
| `FreeMonoid.to_list· a` |  |  | `DFunLike.coe FreeMonoid.toList a` | `Algebra.FreeMonoid.Basic.FreeMonoid` |
| `HomologicalComplexᶜ 𝒱 c` |  |  | `HomologicalComplex.instCategory 𝒱 c` | `Algebra.Homology.HomologicalComplex` |
| `HomotopyCategory.Plusᶜ 𝒞` |  |  | the category on `HomotopyCategory.Plus C` | `Algebra.Homology.HomotopyCategory.Plus.HomotopyCategory` |
| `HomotopyCategoryᶜ 𝒱 c` |  |  | `instCategoryHomotopyCategory 𝒱 c` | `Algebra.Homology.HomotopyCategory` |
| `Multiplicative.of_add· a` |  |  | `DFunLike.coe Multiplicative.ofAdd a` | `Algebra.Group.TypeTags.Basic.Multiplicative` |
| `Multiplicative.to_add· a` |  |  | `DFunLike.coe Multiplicative.toAdd a` | `Algebra.Group.TypeTags.Basic.Multiplicative` |
| `MvPolynomial.C· a` |  |  | `DFunLike.coe MvPolynomial.C a` | `Algebra.MvPolynomial.Basic.MvPolynomial` |
| `MvPolynomial.aeval· f p` |  |  | `DFunLike.coe (MvPolynomial.aeval f) p` | `Algebra.MvPolynomial.Eval.MvPolynomial` |
| `MvPolynomial.map· f p` |  |  | `DFunLike.coe (MvPolynomial.map f) p` | `Algebra.MvPolynomial.Eval.MvPolynomial` |
| `MvPolynomial.monomial· s a` |  |  | `DFunLike.coe (MvPolynomial.monomial s) a` | `Algebra.MvPolynomial.Basic.MvPolynomial` |
| `MvPolynomial.pderiv· i p` |  |  | `DFunLike.coe (MvPolynomial.pderiv i) p` | `Algebra.MvPolynomial.PDeriv.MvPolynomial` |
| `MvPolynomial.rename· f p` |  |  | `DFunLike.coe (MvPolynomial.rename f) p` | `Algebra.MvPolynomial.Rename.MvPolynomial` |
| `Pi.single₁ i x` |  |  | `Pi.single i x` | `Algebra.Notation.Pi.Basic.Pi` |
| `Polynomial.aeval· x p` |  |  | `DFunLike.coe (Polynomial.aeval x) p` | `Algebra.Polynomial.AlgebraMap.Polynomial` |
| `Polynomial.derivative· p` |  |  | `DFunLike.coe Polynomial.derivative p` | `Algebra.Polynomial.Derivative.Polynomial` |
| `Polynomial.monomial· n a` |  |  | `DFunLike.coe (Polynomial.monomial n) a` | `Algebra.Polynomial.Basic.Polynomial` |
| `PresheafOfModulesᶜ R` |  |  | `PresheafOfModules.instCategory R` | `Algebra.Category.ModuleCat.Presheaf` |
| `SheafOfModulesᶜ R` |  |  | `SheafOfModules.instCategory R` | `Algebra.Category.ModuleCat.Sheaf` |
| `ShortComplexᶜ 𝒞` |  |  | `ShortComplex.instCategory 𝒞` | `Algebra.Homology.ShortComplex.Basic` |
| `SnakeInputᶜ 𝒞` |  |  | `CategoryTheory.ShortComplex.SnakeInput.instCategory 𝒞` | `Algebra.Homology.ShortComplex.SnakeLemma` |
| `SpectralSequenceᶜ 𝒞 c r₀` |  |  | `CategoryTheory.SpectralSequence.instCategory 𝒞 c r₀` | `Algebra.Homology.SpectralSequence.Basic` |
| `conj R` |  |  | `starRingEnd R` | `Algebra.Star.Basic` |
| `⁅ a ， b ⁆` |  |  | `Bracket.bracket a b` | `Algebra.Notation.Bracket` |
| `ℍ⟨ R ⟩` |  |  | `Quaternion R` | `Algebra.Quaternion` |
| `ℕ↑ n` |  |  | `Nat.cast n` | `Algebra.Arithmetic.NatCast` |
| `ℚ` |  |  | `Rat` | `Algebra.Arithmetic.Rat` |
| `ℚ# n` |  |  | `Nat.cast n` at `Rat`, for a numeral | `Algebra.Arithmetic.Rat` |
| `ℤ# n` |  |  | `Nat.cast n` at `Int`, for a numeral | `Algebra.Arithmetic.Int` |
| `ℤ↑ a` |  |  | `Int.cast a` | `Algebra.Arithmetic.Int` |
| `⅟ a` |  | 1000 right | `Invertible.invOf a` | `Algebra.Group.Invertible.Defs` |
| `↑ℤ n` |  | 1000 right | `Nat.cast n` at `Int` | `Algebra.Arithmetic.Int` |
| `↟ f` |  | 1000 right | `ModuleCat.ofHom f` | `Algebra.Category.ModuleCat.Basic` |
| `↥ˢᴹ X` |  | 1000 right | `SemimoduleCat.carrier X` | `Algebra.Category.ModuleCat.Semi` |
| `↥ᴬ X` |  | 1000 right | `AlgCat.carrier X` | `Algebra.Category.AlgCat.Basic` |
| `↥ᴮᴬ X` |  | 1000 right | `BialgCat.carrier X` | `Algebra.Category.BialgCat.Basic` |
| `↥ᴴ X` |  | 1000 right | `HopfAlgCat.carrier X` | `Algebra.Category.HopfAlgCat.Basic` |
| `↥ᴹ X` |  | 1000 right | `ModuleCat.carrier X` | `Algebra.Category.ModuleCat.Basic` |
| `↥ᶜᴬ X` |  | 1000 right | `CommAlgCat.carrier X` | `Algebra.Category.CommAlgCat.Basic` |
| `↥ᶜᴮᴬ X` |  | 1000 right | `CommBialgCat.carrier X` | `Algebra.Category.CommBialgCat` |
| `↥ᶜᴴ X` |  | 1000 right | `CommHopfAlgCat.X X` | `Algebra.Category.CommHopfAlgCat` |
| `∏ᶠ∈ s f` |  |  | `finprod (fun x => finprod (Membership.mem s x) (fun _ => f x))` | `Algebra.BigOperators.Finprod` |
| `∏ᶠ f` |  | 1000 right | `finprod f` | `Algebra.BigOperators.Finprod` |
| `∏∈ s f` |  |  | `Finset.prod s f` | `Algebra.BigOperators.Group.Finset.Defs` |
| `∏ f` |  | 1000 right | `Finset.prod Finset.univ f` | `Algebra.BigOperators.Group.Finset.Defs` |
| `∑ᶠ∈ s f` |  |  | `finsum (fun x => finsum (Membership.mem s x) (fun _ => f x))` | `Algebra.BigOperators.Finprod` |
| `∑ᶠ f` |  | 1000 right | `finsum f` | `Algebra.BigOperators.Finprod` |
| `∑∈ s f` |  |  | `Finset.sum s f` | `Algebra.BigOperators.Group.Finset.Defs` |
| `∑ f` |  | 1000 right | `Finset.sum Finset.univ f` | `Algebra.BigOperators.Group.Finset.Defs` |
| `∣ a ∣` |  |  | `abs a` | `Algebra.Order.Group.Unbundled.Abs` |
| `⌈ a ⌉` |  |  | `Int.ceil a` | `Algebra.Order.Floor.Defs` |
| `⌈ a ⌉₊` |  |  | `Nat.ceil a` | `Algebra.Order.Floor.Defs` |
| `⌈ r ⌉ₑ` |  |  | `ENat.ceil r` | `Algebra.Order.Floor.Extended` |
| `⌊ a ⌋` |  |  | `Int.floor a` | `Algebra.Order.Floor.Defs` |
| `⌊ a ⌋₊` |  |  | `Nat.floor a` | `Algebra.Order.Floor.Defs` |
| `⌊ r ⌋ₑ` |  |  | `ENat.floor r` | `Algebra.Order.Floor.Extended` |
| `p %ₘ q` |  | 70 left | `Polynomial.modByMonic p q` | `Algebra.Polynomial.Div` |
| `a -ᵥ b` |  | 65 left | `VSub.vsub a b` | `Algebra.Notation.Defs` |
| `a -ᵥ⟨ G ⟩ b` |  | 65 left | `VSub.vsub G a b` | `Algebra.Notation.Defs` |
| `p /ₘ q` |  | 70 left | `Polynomial.divByMonic p q` | `Algebra.Polynomial.Div` |
| `a /ₚ b` |  | 70 left | `divp a b` | `Algebra.Group.Units.Defs` |
| `a /ₛ b` |  | 65 left | `SDiv.sdiv a b` | `Algebra.Notation.Defs` |
| `a /ₛ⟨ G ⟩ b` |  | 65 left | `SDiv.sdiv G a b` | `Algebra.Notation.Defs` |
| `a /∙ b` |  | 70 left | `Rat.divInt a b` | `Algebra.Arithmetic.Rat` |
| `m <• r` |  | 73 left | `HSMul.hSMul (MulOpposite.op r) m` | `Algebra.Opposites` |
| `R [T⁻¹]` |  | 1024 left | `LaurentPolynomial R` | `Algebra.Polynomial.Laurent` |
| `R [X]` |  | 1024 left | `Polynomial R` | `Algebra.Polynomial.Basic` |
| `R [ε]` |  | 1024 left | `DualNumber R` | `Algebra.DualNumber` |
| `x ^ℤ n` |  | 80 right | `HPow.hPow x n` at `Int` | `Algebra.Arithmetic.Int` |
| `a ~ᵤ b` | `a ~ᵤᵖ b` | 50 | `Associated a b` | `Algebra.GroupWithZero.Associated` |
| `α ˢʸᵐ` |  | 1024 left | `SymAlg α` | `Algebra.Symmetrized` |
| `α ˣ` |  | 1024 left | `Units α` | `Algebra.Group.Units.Defs` |
| `α ᵃᵒᵖ` |  | 1024 left | `AddOpposite α` | `Algebra.Opposites` |
| `α ᵐᵒᵖ` |  | 1024 left | `MulOpposite α` | `Algebra.Opposites` |
| `α ᵐ⁰` |  | 1024 left | `WithZero (Multiplicative α)` | `Algebra.Group.WithOne.Defs` |
| `n •ℤ x` |  | 73 right | `HSMul.hSMul n x` at `Int` | `Algebra.Arithmetic.Int` |
| `M ⁰` |  | 1024 left | `nonZeroDivisors M` | `Algebra.GroupWithZero.NonZeroDivisors` |
| `a ⁺` |  | 1024 left | `PosPart.posPart a` | `Algebra.Notation` |
| `a ⁺ᵐ` |  | 1024 left | `OneLePart.oneLePart a` | `Algebra.Notation` |
| `a ⁻` |  | 1024 left | `NegPart.negPart a` | `Algebra.Notation` |
| `a ⁻ᵐ` |  | 1024 left | `LeOnePart.leOnePart a` | `Algebra.Notation` |
| `α →*o β` |  | 0 right | `OrderMonoidHom α β` | `Algebra.Order.Hom.Monoid` |
| `α →*₀o β` |  | 0 right | `OrderMonoidWithZeroHom α β` | `Algebra.Order.Hom.MonoidWithZero` |
| `α →*₀ β` |  | 0 right | `MonoidWithZeroHom α β` | `Algebra.GroupWithZero.Hom` |
| `M →* N` |  | 0 right | `MonoidHom M N` | `Algebra.Group.Hom.Defs` |
| `α →+*o β` |  | 0 | `OrderRingHom α β` | `Algebra.Order.Hom.Ring` |
| `α →+* β` |  | 0 right | `RingHom α β` | `Algebra.Ring.Hom.Defs` |
| `α →+o β` |  | 0 right | `OrderAddMonoidHom α β` | `Algebra.Order.Hom.Monoid` |
| `M →+ N` |  | 0 right | `AddMonoidHom M N` | `Algebra.Group.Hom.Defs` |
| `A →ₐ⟨ R ⟩ B` |  | 0 right | `AlgHom R A B` | `Algebra.Algebra.Hom` |
| `L →ₗ⁅⁆⟨ R ⟩ L'` |  | 0 right | `LieHom R L L'` | `Algebra.Lie.Basic` |
| `M →ₗ⟨ R ⟩ N` |  | 0 right | `LinearMap (RingHom.id R) M N` | `Algebra.Module.LinearMap.Defs` |
| `M →ₙ* N` |  | 0 right | `MulHom M N` | `Algebra.Group.Hom.Defs` |
| `α →ₙ+* β` |  | 0 right | `NonUnitalRingHom α β` | `Algebra.Ring.Hom.Defs` |
| `M →ₙ+ N` |  | 0 right | `AddHom M N` | `Algebra.Group.Hom.Defs` |
| `A →ₙₐ⟨ R ⟩ B` |  | 0 right | `NonUnitalAlgHom (MonoidHom.id R) A B` | `Algebra.Algebra.NonUnitalHom` |
| `E →ₚ⟨ R ⟩ F` |  | 0 right | `PositiveLinearMap R E F` | `Algebra.Order.Module.PositiveLinearMap` |
| `M →ₛₗ⟨ σ ⟩ N` |  | 0 right | `LinearMap σ M N` | `Algebra.Module.LinearMap.Defs` |
| `A →⋆* B` |  | 0 right | `StarMonoidHom A B` | `Algebra.Star.MonoidHom` |
| `A →⋆ₐ⟨ R ⟩ B` |  | 0 right | `StarAlgHom R A B` | `Algebra.Star.StarAlgHom` |
| `A →⋆ₙ+* B` |  | 0 right | `NonUnitalStarRingHom A B` | `Algebra.Star.StarRingHom` |
| `A →⋆ₙₐ⟨ R ⟩ B` |  | 0 right | `NonUnitalStarAlgHom R A B` | `Algebra.Star.StarAlgHom` |
| `S₁ →◃ S₂` |  | 0 right | `ShelfHom S₁ S₂` | `Algebra.Quandle` |
| `f ∘ₗ g` |  | 80 right | `LinearMap.comp f g` | `Algebra.Module.LinearMap.Defs` |
| `f ∘ₛₗ g` |  | 90 right | `LinearMap.comp f g` | `Algebra.Module.LinearMap.Defs` |
| `f ∘ₛₗ⟨ σ ⟩ g` |  | 90 right | `LinearMap.comp σ f g` | `Algebra.Module.LinearMap.Defs` |
| `a ∣ᵣ b` | `a ∣ᵣᵖ b` | 50 | `RightDvd a b` | `Algebra.Divisibility.Basic` |
| `α ≃*o β` |  | 0 | `OrderMonoidIso α β` | `Algebra.Order.Hom.Monoid` |
| `M ≃* N` |  | 0 | `MulEquiv M N` | `Algebra.Group.Equiv.Defs` |
| `α ≃+*o β` |  | 0 | `OrderRingIso α β` | `Algebra.Order.Hom.Ring` |
| `R ≃+* S` |  | 0 | `RingEquiv R S` | `Algebra.Ring.Equiv` |
| `α ≃+o β` |  | 0 | `OrderAddMonoidIso α β` | `Algebra.Order.Hom.Monoid` |
| `M ≃+ N` |  | 0 | `AddEquiv M N` | `Algebra.Group.Equiv.Defs` |
| `A ≃ₐ⟨ R ⟩ B` |  | 0 | `AlgEquiv R A B` | `Algebra.Algebra.Equiv` |
| `L ≃ₗ⁅⁆⟨ R ⟩ L'` |  | 0 | `LieEquiv R L L'` | `Algebra.Lie.Basic` |
| `M ≃ₗ⟨ R ⟩ N` |  | 0 | `LinearEquiv (RingHom.id R) M N` | `Algebra.Module.Equiv.Defs` |
| `M ≃ₛₗ⟨ σ ， τ ⟩ N` |  | 0 | `LinearEquiv σ τ M N` | `Algebra.Module.Equiv.Defs` |
| `A ≃⋆* B` |  | 0 | `StarMulEquiv A B` | `Algebra.Star.MonoidHom` |
| `A ≃⋆+* B` |  | 0 | `StarRingEquiv A B` | `Algebra.Star.StarRingHom` |
| `A ≃⋆ₐ⟨ R ⟩ B` |  | 0 | `StarAlgEquiv R A B` | `Algebra.Star.StarAlgHom` |
| `e₁ ≪≫ₗ e₂` |  | 80 left | `LinearEquiv.trans e₁ e₂` | `Algebra.Module.Equiv.Defs` |
| `a ⋆` |  | 1024 left | `KStar.kstar a` | `Algebra.Order.Kleene` |
| `b ⌈/⌉ a` |  | 70 left | `CeilDiv.ceilDiv b a` | `Algebra.Order.Floor.Div` |
| `b ⌊/⌋ a` |  | 70 left | `FloorDiv.floorDiv b a` | `Algebra.Order.Floor.Div` |
| `x ◃ y` |  | 65 right | `Shelf.act x y` | `Algebra.Quandle` |
| `A ⧸ s` |  | 35 | `HasQuotient.Quotient A s` | `Algebra.Quotient` |
| `⟦ ρ ⟧ʳ g v` |  |  | `DFunLike.coe (DFunLike.coe ρ g) v` at `LinearMap` | `Algebra.Module.LinearMap.Defs` |
| `⟦ B ⟧₂ x y` |  |  | `DFunLike.coe (DFunLike.coe B x) y` at `LinearMap` | `Algebra.Module.LinearMap.Defs` |
| `⨁ β` |  | 1000 right | `DirectSum β` | `Algebra.DirectSum.Basic` |
| `𝐂 a` |  | 1000 right | `Polynomial.C a` | `Algebra.Polynomial.Basic` |
| `𝐗` |  |  | `Polynomial.X` | `Algebra.Polynomial.Basic` |

## AlgebraicGeometry

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `Scheme.base f` |  |  | `(Scheme.Hom.toLRSHom' f) .toHom.base` | `AlgebraicGeometry.Scheme.Scheme` |
| `Scheme.presheaf X` |  |  | `X .toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace.presheaf` | `AlgebraicGeometry.Scheme.Scheme` |
| `Scheme.presheafed X` |  |  | `X .toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace` | `AlgebraicGeometry.Scheme.Scheme` |
| `Scheme.sheafed X` |  |  | `X .toLocallyRingedSpace.toSheafedSpace` | `AlgebraicGeometry.Scheme.Scheme` |
| `Scheme.top X` |  |  | `X .toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace.carrier` | `AlgebraicGeometry.Scheme.Scheme` |
| `Γˢ X U` |  |  | `X .presheaf.obj (Opposite.op U)` | `AlgebraicGeometry.Scheme` |
| `↥ˢ X` |  | 1000 right | `X .toLocallyRingedSpace.toSheafedSpace.toPresheafedSpace.carrier.carrier` | `AlgebraicGeometry.Scheme` |
| `f ''ᵁ U` |  | 90 right | `(AlgebraicGeometry.Scheme.Hom.opensFunctor f) .obj U` | `AlgebraicGeometry.OpenImmersion` |
| `f ⁻¹ᵁ U` |  | 90 right | `(TopologicalSpace.Opens.map (Scheme.Hom.toLRSHom' f) .toHom.base) .obj U` | `AlgebraicGeometry.Scheme` |
| `f ∣_ U` |  | 85 left | `AlgebraicGeometry.morphismRestrict f U` | `AlgebraicGeometry.Restrict` |
| `X ⤏ Y` |  | 10 | `AlgebraicGeometry.Scheme.RationalMap X Y` | `AlgebraicGeometry.Birational.RationalMap` |

## AlgebraicTopology

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `BifibrantObjectᶜ 𝒞` |  |  | the category on `BifibrantObject C` | `AlgebraicTopology.ModelCategory.Bifibrant` |
| `CofibrantObjectᶜ 𝒞` |  |  | the category on `CofibrantObject C` | `AlgebraicTopology.ModelCategory.Bifibrant` |
| `CosimplicialObject.Augmentedᶜ 𝒞` |  |  | `CategoryTheory.CosimplicialObject.instCategoryAugmented 𝒞` | `AlgebraicTopology.SimplicialObject.Basic.CosimplicialObject` |
| `CosimplicialObject.Truncatedᶜ 𝒞 n` |  |  | `CategoryTheory.CosimplicialObject.instCategoryTruncated 𝒞 n` | `AlgebraicTopology.SimplicialObject.Basic.CosimplicialObject` |
| `CosimplicialObjectᶜ 𝒞` |  |  | the category on `CosimplicialObject C` | `AlgebraicTopology.SimplicialObject.Basic` |
| `FibrantObjectᶜ 𝒞` |  |  | the category on `FibrantObject C` | `AlgebraicTopology.ModelCategory.Bifibrant` |
| `HomologyPretheoryᶜ 𝒞 c` |  |  | `TopPair.HomologyPretheory.instCategory 𝒞 c` | `AlgebraicTopology.EilenbergSteenrod` |
| `SSet.Truncatedᶜ n` |  |  | the category on `SSet.Truncated n` | `AlgebraicTopology.SimplicialSet.Basic.SSet` |
| `SSetᶜ` |  |  | the category on `SSet` | `AlgebraicTopology.SimplicialSet.Basic` |
| `SimplexCategory.Truncatedᶜ n` |  |  | the category on `SimplexCategory.Truncated n` | `AlgebraicTopology.SimplexCategory.Defs.SimplexCategory` |
| `SimplicialObject.Augmentedᶜ 𝒞` |  |  | `CategoryTheory.SimplicialObject.instCategoryAugmented 𝒞` | `AlgebraicTopology.SimplicialObject.Basic.SimplicialObject` |
| `SimplicialObject.Splitᶜ 𝒞` |  |  | `CategoryTheory.SimplicialObject.instCategorySplit 𝒞` | `AlgebraicTopology.SimplicialObject.Split.SimplicialObject` |
| `SimplicialObjectᶜ 𝒞` |  |  | the category on `SimplicialObject C` | `AlgebraicTopology.SimplicialObject.Basic` |
| `Δ⟨ n ⟩` |  |  | `SSet.stdSimplex.obj (SimplexCategory.mk n)` | `AlgebraicTopology.SimplicialSet.StdSimplex` |
| `⟦ x ⟧ᐞ` |  |  | `DFunLike.coe x` | `AlgebraicTopology.SimplicialSet.StdSimplex` |
| `⦋ n ⦌` |  |  | `SimplexCategory.mk n` | `AlgebraicTopology.SimplexCategory.Defs` |
| `⦋ m ， p ⦌ₙ` |  |  | `(⟨SimplexCategory.mk m, p⟩ : SimplexCategory.Truncated n)` | `AlgebraicTopology.SimplexCategory.Defs` |

## Analysis

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `Box.Icc· I` |  |  | `DFunLike.coe BoxIntegral.Box.Icc I` | `Analysis.BoxIntegral.Box.Basic.Box` |
| `ContinuousLinearMap.adjoint· A` |  |  | `DFunLike.coe ContinuousLinearMap.adjoint A` | `Analysis.InnerProductSpace.Adjoint.ContinuousLinearMap` |
| `LinearMap.adjoint· A` |  |  | `DFunLike.coe LinearMap.adjoint A` | `Analysis.InnerProductSpace.Adjoint.LinearMap` |
| `Matrix.to_euclidean_lin· A` |  |  | `DFunLike.coe Matrix.toEuclideanLin A` | `Analysis.InnerProductSpace.PiL2.Matrix` |
| `RcLike.im· z` |  |  | `DFunLike.coe RCLike.im z` | `Analysis.RcLike.Basic.RcLike` |
| `RcLike.re· z` |  |  | `DFunLike.coe RCLike.re z` | `Analysis.RcLike.Basic.RcLike` |
| `log⁺ x` |  |  | `Real.posLog x` | `Analysis.SpecialFunctions.Log.PosLog` |
| `π` |  |  | `Real.pi` | `Analysis.SpecialFunctions.Trigonometric.Basic` |
| `‖ x ‖` |  |  | `Norm.norm x` | `Analysis.Normed.Group.Defs` |
| `‖ x ‖₊` |  |  | `NNNorm.nnnorm x` | `Analysis.Normed.Group.Defs` |
| `‖ x ‖₊⟬ i ⟭` |  |  | `NNNorm.nnnorm i x` | `Analysis.Normed.Group.Defs` |
| `‖ x ‖ₑ` |  |  | `ENorm.enorm x` | `Analysis.Normed.Group.Defs` |
| `‖ x ‖⟬ i ⟭` |  |  | `Norm.norm i x` | `Analysis.Normed.Group.Defs` |
| `ℍ` |  |  | `UpperHalfPlane` | `Analysis.Complex.UpperHalfPlane.Basic` |
| `℘ L` |  |  | `PeriodPair.weierstrassP L` | `Analysis.SpecialFunctions.Elliptic.Weierstrass` |
| `℘' L` |  |  | `PeriodPair.derivWeierstrassP L` | `Analysis.SpecialFunctions.Elliptic.Weierstrass` |
| `ℝ*` |  |  | `Hyperreal` | `Analysis.Real.Hyperreal` |
| `ℝ↑ x` |  |  | `RCLike.ofReal x` | `Analysis.RcLike.Basic` |
| `√ x` |  | 1000 right | `Real.sqrt x` | `Analysis.Real.Sqrt` |
| `f =O⟨ l ⟩ g` | `f =Oᵖ⟨ l ⟩ g` | 100 | `Asymptotics.IsBigO l f g` | `Analysis.Asymptotics.Defs` |
| `f =o⟨ l ⟩ g` | `f =oᵖ⟨ l ⟩ g` | 100 | `Asymptotics.IsLittleO l f g` | `Analysis.Asymptotics.Defs` |
| `f =Θ⟨ l ⟩ g` | `f =Θᵖ⟨ l ⟩ g` | 100 | `Asymptotics.IsTheta l f g` | `Analysis.Asymptotics.Defs` |
| `f ~⟨ l ⟩ g` | `f ~ᵖ⟨ l ⟩ g` | 50 | `Asymptotics.IsEquivalent l f g` | `Analysis.Asymptotics.AsymptoticEquivalent` |
| `K ᗮ` |  | 1024 left | `Submodule.orthogonal K` | `Analysis.InnerProductSpace.Orthogonal` |
| `P →ᵃⁱ⟨ k ， V ， W ⟩ Q` |  | 0 right | `AffineIsometry k P Q V W` | `Analysis.Normed.Affine.Isometry` |
| `E →ₗᵢ⟨ R ⟩ F` |  | 0 right | `LinearIsometry (RingHom.id R) E F` | `Analysis.Normed.Operator.LinearIsometry` |
| `E →ₛₗᵢ⟨ σ ⟩ F` |  | 0 right | `LinearIsometry σ E F` | `Analysis.Normed.Operator.LinearIsometry` |
| `P ≃ᵃⁱ⟨ k ， V ， W ⟩ Q` |  | 0 | `AffineIsometryEquiv k P Q V W` | `Analysis.Normed.Affine.Isometry` |
| `E ≃ₗᵢ⟨ R ⟩ F` |  | 0 | `LinearIsometryEquiv (RingHom.id R) E F` | `Analysis.Normed.Operator.LinearIsometry` |
| `E ≃ₛₗᵢ⟨ σ ， τ ⟩ F` |  | 0 | `LinearIsometryEquiv σ τ E F` | `Analysis.Normed.Operator.LinearIsometry` |
| `x ─⟨ 𝕜 ⟩ y` |  | 64 | `segment 𝕜 x y` | `Analysis.Convex.Segment` |
| `U ⟂ V` | `U ⟂ᵖ V` | 50 | `Submodule.IsOrtho U V` | `Analysis.InnerProductSpace.Orthogonal` |
| `⟦ b ⟧ʰᵇ` |  |  | `DFunLike.coe b` at `HilbertBasis` | `Analysis.InnerProductSpace.L2Space` |
| `⟦ f ⟧ᵃⁱ` |  |  | `DFunLike.coe f` | `Analysis.Normed.Affine.Isometry` |
| `⟦ e ⟧ᵃⁱᵉ` |  |  | `DFunLike.coe e` | `Analysis.Normed.Affine.Isometry` |
| `⟦ b ⟧ᵒ` |  |  | `DFunLike.coe b` at `OrthonormalBasis` | `Analysis.InnerProductSpace.PiL2` |
| `⟪ x ， y ⟫_⟨ 𝕜 ⟩` |  |  | `Inner.inner 𝕜 x y` | `Analysis.InnerProductSpace.Defs` |
| `𝐞` |  |  | `Real.fourierChar` | `Analysis.Complex.Circle` |
| `𝓕 f` |  |  | `FourierTransform.fourier f`, from a type to itself | `Analysis.Fourier.Notation` |
| `𝓕⁻ f` |  |  | `FourierTransformInv.fourierInv f`, from a type to itself | `Analysis.Fourier.Notation` |
| `𝓢 E F` |  |  | `SchwartzMap E F` | `Analysis.Distribution.SchwartzSpace.Basic` |
| `𝓢ℂ E F` |  |  | `SchwartzMap E F`, for a complex space `F` | `Analysis.Distribution.SchwartzSpace.Basic` |
| `𝔻` |  |  | `Complex.UnitDisc` | `Analysis.Complex.UnitDisc.Basic` |
| `𝕔𝔻` |  |  | `Complex.UnitClosedDisc` | `Analysis.Complex.UnitDisc.Basic` |

## Basic

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `SignType.sign· a` |  |  | `DFunLike.coe SignType.sign a` | `Basic.Sign.Defs.SignType` |
| `ℂ` |  |  | `Complex` | `Basic.Complex.Basic` |
| `ℂ# n` |  |  | `Nat.cast n` at `Complex`, for a numeral | `Basic.Complex.Basic` |
| `ℝ` |  |  | `Real` | `Basic.Real.Basic` |
| `ℝ# n` |  |  | `Nat.cast n` at `Real`, for a numeral | `Basic.Real.Basic` |
| `ℝ≥0` |  |  | `NNReal` | `Basic.NnReal.Defs` |
| `ℝ≥0# n` |  |  | `Nat.cast n` at `NNReal`, for a numeral | `Basic.NnReal.Defs` |
| `ℝ≥0∞` |  |  | `ENNReal` | `Basic.EnnReal.Basic` |
| `ℝ≥0∞# n` |  |  | `Nat.cast n` at `ENNReal`, for a numeral | `Basic.EnnReal.Basic` |
| `↑ℂ x` |  | 1000 right | `Complex.ofReal x` | `Basic.Complex.Basic` |
| `↑ℝ≥0∞ x` |  | 1000 right | `ENNReal.ofNNReal x` | `Basic.EnnReal.Basic` |
| `↑ℝ x` |  | 1000 right | `NNReal.toReal x` | `Basic.NnReal.Defs` |
| `∃! p` | `∃!ᵖ p` |  | `ExistsUnique p` | `Basic.ExistsUnique` |
| `∞` |  |  | `⊤` | `Basic.EnnReal.Basic` |
| `x ^ℂ n` |  | 80 right | `HPow.hPow x n` at `Complex` | `Basic.Complex.Basic` |
| `x ^ℝ n` |  | 80 right | `HPow.hPow x n` at `Real` | `Basic.Real.Basic` |
| `s ×ℂ t` |  | 72 left | `Complex.reProdIm s t` | `Basic.Complex.Basic` |
| `α ᵒᵖ` |  | 1024 left | `Opposite α` | `Basic.Opposite` |
| `X ᵒᵖ₀` |  | 1024 left | `Opposite.op X` | `Basic.Opposite` |
| `n •ℂ x` |  | 73 right | `HSMul.hSMul n x` at `Complex` | `Basic.Complex.Basic` |
| `n •ℝ x` |  | 73 right | `HSMul.hSMul n x` at `Real` | `Basic.Real.Basic` |
| `α ≃∙ β` |  | 0 | `PEquiv α β` | `Basic.PEquiv` |
| `⟦ s ⟧ˢ⟨ i ⟩` |  |  | `SetLike.coe i s` | `Basic.SetLike.Basic` |
| `⟦ f ⟧ᵉ⟨ i ⟩` |  |  | `DFunLike.coe f` | `Basic.FunLike.Equiv` |
| `⟦ f ⟧⟨ i ⟩` |  |  | `DFunLike.coe i f` | `Basic.FunLike.Basic` |
| `𝟘ℂ` |  |  | `OfNat.ofNat 0` at `Complex` | `Basic.Complex.Basic` |
| `𝟘ℝ` |  |  | `OfNat.ofNat 0` at `Real` | `Basic.Real.Basic` |
| `𝟙ℂ` |  |  | `OfNat.ofNat 1` at `Complex` | `Basic.Complex.Basic` |
| `𝟙ℝ` |  |  | `OfNat.ofNat 1` at `Real` | `Basic.Real.Basic` |

## Batteries

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `ℚ↑ a` |  |  | `Rat.cast a` | `Batteries.Classes.RatCast` |
| `l₁ <+~ l₂` | `l₁ <+~ᵖ l₂` | 50 | `List.Subperm l₁ l₂` | `Batteries.Data.List.Basic` |

## CategoryTheory

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `Actionᶜ 𝒱 G` |  |  | `Action.instCategory 𝒱 G` | `CategoryTheory.Action.Basic` |
| `AddGrpᶜ 𝒞` |  |  | `CategoryTheory.AddGrp.instCategory 𝒞` | `CategoryTheory.Monoidal.Grp` |
| `AddModᶜ 𝒞 𝒟 A` |  |  | `CategoryTheory.AddMod.instCategory 𝒞 𝒟 A` | `CategoryTheory.Monoidal.Mod` |
| `AddMonᶜ 𝒞` |  |  | `CategoryTheory.AddMon.instCategory 𝒞` | `CategoryTheory.Monoidal.Mon` |
| `Adj-Homˢ a b` |  |  | `CategoryTheory.Bicategory.Adj.instCategoryStructHom a b` | `CategoryTheory.Bicategory.Adjunction.Adj` |
| `Adj-Homᶜ a b` |  |  | `CategoryTheory.Bicategory.Adj.instCategoryHom a b` | `CategoryTheory.Bicategory.Adjunction.Adj` |
| `Adjˢ 𝔅` |  |  | `CategoryTheory.Bicategory.Adj.instCategoryStruct 𝔅` | `CategoryTheory.Bicategory.Adjunction.Adj` |
| `Adjᵇ 𝔅` |  |  | `CategoryTheory.Bicategory.Adj.inst 𝔅` | `CategoryTheory.Bicategory.Adjunction.Adj` |
| `Arrowᶜ 𝒯` |  |  | `instCategoryArrow 𝒯` | `CategoryTheory.Comma.Arrow` |
| `Bimodᶜ A B` |  |  | `Bimod.instCategory A B` | `CategoryTheory.Monoidal.Bimod` |
| `Bimonᶜ 𝒞` |  |  | `CategoryTheory.Bimon.instCategory 𝒞` | `CategoryTheory.Monoidal.Bimon` |
| `BinaryBiconeᶜ 𝒞 P Q` |  |  | `CategoryTheory.Limits.BinaryBicone.category 𝒞 P Q` | `CategoryTheory.Limits.Shapes.BinaryBiproducts` |
| `CatCommSqOverᶜ F G 𝒳` |  |  | `CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.instCategory F G 𝒳` | `CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic` |
| `CatCospanTransformᶜ F G F' G'` |  |  | `CategoryTheory.Limits.CatCospanTransform.category F G F' G'` | `CategoryTheory.Limits.Shapes.Pullback.Categorical.CatCospanTransform` |
| `CategoricalPullbackᶜ F G` |  |  | `CategoryTheory.Limits.CategoricalPullback.instCategory F G` | `CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic` |
| `Centerᵠ 𝒞` |  |  | `CategoryTheory.Center.instQuiver 𝒞` | `CategoryTheory.Monoidal.Center` |
| `Centerᶜ 𝒞` |  |  | `CategoryTheory.Center.instCategory 𝒞` | `CategoryTheory.Monoidal.Center` |
| `CoEilenbergMooreˢ G` |  |  | `CategoryTheory.Comonad.Coalgebra.instCategoryStruct G` | `CategoryTheory.Monad.Algebra` |
| `CoEilenbergMooreᶜ G` |  |  | `CategoryTheory.Comonad.Coalgebra.eilenbergMoore G` | `CategoryTheory.Monad.Algebra` |
| `Coconeᶜ F` |  |  | `Limits.Cocone.category F` | `CategoryTheory.Limits.Cones` |
| `CommComonᶜ 𝒞` |  |  | `CategoryTheory.CommComon.instCategory 𝒞` | `CategoryTheory.Monoidal.CommComon` |
| `CommGrpᶜ 𝒞` |  |  | `CategoryTheory.CommGrp.instCategory 𝒞` | `CategoryTheory.Monoidal.CommGrp` |
| `CommMonᶜ 𝒞` |  |  | `CategoryTheory.CommMon.instCategory 𝒞` | `CategoryTheory.Monoidal.CommMon` |
| `CommRingObjCatᶜ 𝒞` |  |  | `CategoryTheory.CommRingObjCat.instCategory 𝒞` | `CategoryTheory.Monoidal.Ring` |
| `Commaᶜ L R` |  |  | `commaCategory L R` | `CategoryTheory.Comma.Basic` |
| `Comonᶜ 𝒞` |  |  | `CategoryTheory.Comon.instCategory 𝒞` | `CategoryTheory.Monoidal.Comon` |
| `CondensedModᶜ R` |  |  | the category on `CondensedMod R` | `Condensed.Module` |
| `CondensedSetᶜ` |  |  | the category on `CondensedSet` | `Condensed.Basic` |
| `Coneᶜ F` |  |  | `Limits.Cone.category F` | `CategoryTheory.Limits.Cones` |
| `Coreᵍ 𝒞` |  |  | `CategoryTheory.coreCategory 𝒞` | `CategoryTheory.Core` |
| `CostructuredArrowᶜ S T` |  |  | `instCategoryCostructuredArrow S T` | `CategoryTheory.Comma.StructuredArrow.Basic` |
| `DayFunctorᶜ 𝒞 𝒱` |  |  | `CategoryTheory.MonoidalCategory.DayFunctor.instCategory 𝒞 𝒱` | `CategoryTheory.Monoidal.DayConvolution.DayFunctor` |
| `DescentDataAsCoalgebraᶜ F f` |  |  | `CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra.instCategory F f` | `CategoryTheory.Sites.Descent.DescentDataAsCoalgebra` |
| `DescentDataᶜ F f` |  |  | `CategoryTheory.Pseudofunctor.DescentData.instCategory F f` | `CategoryTheory.Sites.Descent.DescentData` |
| `Dialᶜ 𝒞` |  |  | `CategoryTheory.Dial.instCategory 𝒞` | `CategoryTheory.Dialectica.Basic` |
| `DifferentialObjectᶜ S 𝒞` |  |  | `CategoryTheory.DifferentialObject.categoryOfDifferentialObjects S 𝒞` | `CategoryTheory.DifferentialObject` |
| `EilenbergMooreˢ T` |  |  | `CategoryTheory.Monad.Algebra.instCategoryStruct T` | `CategoryTheory.Monad.Algebra` |
| `EilenbergMooreᶜ T` |  |  | `CategoryTheory.Monad.Algebra.eilenbergMoore T` | `CategoryTheory.Monad.Algebra` |
| `Elementsᶜ F` |  |  | `CategoryTheory.Functor.Elements.instCategory F` | `CategoryTheory.Elements` |
| `EndMonoidalᶜ ℭ X` |  |  | `CategoryTheory.instCategoryEndMonoidal ℭ X` | `CategoryTheory.Bicategory.End` |
| `EnrichedFunctorᶜ 𝒱 C D` |  |  | `CategoryTheory.EnrichedFunctor.category 𝒱 C D` | `CategoryTheory.Enriched.Basic` |
| `ExactFunctorᶜ 𝒞 𝒟` |  |  | the category on `ExactFunctor C D` | `CategoryTheory.Limits.ExactFunctor` |
| `FilteredObjectᶜ 𝒞 ℐ` |  |  | `CategoryTheory.FilteredObject.instCategory 𝒞 ℐ` | `CategoryTheory.Filtration.Basic` |
| `FintypeCatᶜ` |  |  | the category on `FintypeCat` | `CategoryTheory.FintypeCat` |
| `ForgetEnrichmentᶜ C 𝒲` |  |  | `CategoryTheory.categoryForgetEnrichment C 𝒲` | `CategoryTheory.Enriched.Basic` |
| `FormalCoproductᶜ 𝒞` |  |  | `CategoryTheory.Limits.FormalCoproduct.category 𝒞` | `CategoryTheory.Limits.FormalCoproducts.Basic` |
| `FreeGroupoidᵍ 𝒞` |  |  | `CategoryTheory.instGroupoidFreeGroupoid 𝒞` | `CategoryTheory.Groupoid.FreeGroupoidOfCategory` |
| `FreeReflᶜ q` |  |  | `CategoryTheory.Cat.FreeRefl.instCategory q` | `CategoryTheory.Category.ReflQuiv` |
| `FullSubcategoryᶜ 𝒞 P` |  |  | `ObjectProperty.FullSubcategory.category 𝒞 P` | `CategoryTheory.ObjectProperty.FullSubcategory` |
| `FunctorsInvertingᶜ W 𝒟` |  |  | `CategoryTheory.MorphismProperty.instCategoryFunctorsInverting W 𝒟` | `CategoryTheory.MorphismProperty.IsInvertedBy` |
| `GradedObjectᶜ 𝒞 β` |  |  | `CategoryTheory.GradedObject.categoryOfGradedObjects 𝒞 β` | `CategoryTheory.GradedObject` |
| `GrothendieckTopology.Pointᶜ J` |  |  | `CategoryTheory.GrothendieckTopology.Point.instCategory J` | `CategoryTheory.Sites.Point.Category.GrothendieckTopology` |
| `Grothendieckᶜ F` |  |  | `CategoryTheory.Grothendieck.instCategory F` | `CategoryTheory.Grothendieck` |
| `Grpᶜ 𝒞` |  |  | `CategoryTheory.Grp.instCategory 𝒞` | `CategoryTheory.Monoidal.Grp` |
| `Homᶜ 𝔅 a b` |  |  | `Bicategory.homCategory 𝔅 a b` | `CategoryTheory.Bicategory.Basic` |
| `Indᶜ 𝒞` |  |  | `CategoryTheory.instCategoryInd 𝒞` | `CategoryTheory.Limits.Indization.Category` |
| `InjectiveObjectᶜ 𝒞` |  |  | the category on `InjectiveObject C` | `CategoryTheory.Preadditive.Injective.InjectiveObject` |
| `Joinᶜ 𝒞 𝒟` |  |  | `CategoryTheory.Join.instCategory 𝒞 𝒟` | `CategoryTheory.Join.Basic` |
| `Karoubiᶜ 𝒞` |  |  | `CategoryTheory.Idempotents.Karoubi.instCategory 𝒞` | `CategoryTheory.Idempotents.Karoubi` |
| `Lax.LaxTransˢ 𝔅 ℭ` |  |  | `CategoryTheory.Lax.LaxTrans.instCategoryStructLaxFunctor 𝔅 ℭ` | `CategoryTheory.Bicategory.NaturalTransformation.Lax.Lax` |
| `Lax.LaxTransᵇ 𝔅 ℭ` |  |  | `CategoryTheory.Lax.LaxTrans.LaxFunctor.bicategory 𝔅 ℭ` | `CategoryTheory.Bicategory.FunctorBicategory.Lax.Lax` |
| `Lax.LaxTransᶜ F G` |  |  | `CategoryTheory.Lax.LaxTrans.homCategory F G` | `CategoryTheory.Bicategory.Modification.Lax.Lax` |
| `Lax.OplaxTransˢ 𝔅 ℭ` |  |  | `CategoryTheory.Lax.OplaxTrans.instCategoryStructLaxFunctor 𝔅 ℭ` | `CategoryTheory.Bicategory.NaturalTransformation.Lax.Lax` |
| `Lax.OplaxTransᵇ 𝔅 ℭ` |  |  | `CategoryTheory.Lax.OplaxTrans.LaxFunctor.bicategory 𝔅 ℭ` | `CategoryTheory.Bicategory.FunctorBicategory.Lax.Lax` |
| `Lax.OplaxTransᶜ F G` |  |  | `CategoryTheory.Lax.OplaxTrans.homCategory F G` | `CategoryTheory.Bicategory.Modification.Lax.Lax` |
| `LaxBraidedFunctorᶜ 𝒞 𝒟` |  |  | `CategoryTheory.LaxBraidedFunctor.instCategory 𝒞 𝒟` | `CategoryTheory.Monoidal.Braided.Basic` |
| `LaxMonoidalFunctorᶜ 𝒞 𝒟` |  |  | `CategoryTheory.LaxMonoidalFunctor.instCategory 𝒞 𝒟` | `CategoryTheory.Monoidal.NaturalTransformation` |
| `LeftExactFunctorᶜ 𝒞 𝒟` |  |  | the category on `LeftExactFunctor C D` | `CategoryTheory.Limits.ExactFunctor` |
| `LeftFraction-Localizationᶜ W` |  |  | `CategoryTheory.MorphismProperty.LeftFraction.Localization.instCategory W` | `CategoryTheory.Localization.CalculusOfFractions` |
| `LeftResolutionᶜ Φ X₂` |  |  | `CategoryTheory.LocalizerMorphism.LeftResolution.instCategory Φ X₂` | `CategoryTheory.Localization.Resolution` |
| `LightCondModᶜ R` |  |  | the category on `LightCondMod R` | `Condensed.Light.Module` |
| `LightCondSetᶜ` |  |  | the category on `LightCondSet` | `Condensed.Light.Basic` |
| `Localization'ᶜ W` |  |  | `CategoryTheory.MorphismProperty.instCategoryLocalization' W` | `CategoryTheory.Localization.HasLocalization` |
| `LocallyDiscreteˢ 𝒞` |  |  | `CategoryTheory.LocallyDiscrete.categoryStruct 𝒞` | `CategoryTheory.Bicategory.LocallyDiscrete` |
| `LocallyDiscreteᵇ 𝒞` |  |  | `CategoryTheory.locallyDiscreteBicategory 𝒞` | `CategoryTheory.Bicategory.LocallyDiscrete` |
| `Mat'ᶜ 𝒞` |  |  | `CategoryTheory.Mat_.instCategory 𝒞` | `CategoryTheory.Preadditive.Mat` |
| `Modᶜ 𝒞 𝒟 A` |  |  | `CategoryTheory.Mod.instCategory 𝒞 𝒟 A` | `CategoryTheory.Monoidal.Mod` |
| `Monadᵠ 𝒞` |  |  | `CategoryTheory.instQuiverMonad 𝒞` | `CategoryTheory.Monad.Basic` |
| `MonoOverᶜ 𝒞 X` |  |  | the category on `MonoOver X` | `CategoryTheory.Subobject.MonoOver` |
| `Monᶜ 𝒞` |  |  | `CategoryTheory.Mon.instCategory 𝒞` | `CategoryTheory.Monoidal.Mon` |
| `OneHypercoverᶜ J S` |  |  | `CategoryTheory.GrothendieckTopology.OneHypercover.instCategory J S` | `CategoryTheory.Sites.Hypercover.One` |
| `Oplax.LaxTransˢ 𝔅 ℭ` |  |  | `CategoryTheory.Oplax.LaxTrans.instCategoryStructOplaxFunctor 𝔅 ℭ` | `CategoryTheory.Bicategory.NaturalTransformation.Oplax.Oplax` |
| `Oplax.LaxTransᵇ 𝔅 ℭ` |  |  | `CategoryTheory.Oplax.LaxTrans.OplaxFunctor.bicategory 𝔅 ℭ` | `CategoryTheory.Bicategory.FunctorBicategory.Oplax.Oplax` |
| `Oplax.LaxTransᶜ F G` |  |  | `CategoryTheory.Oplax.LaxTrans.homCategory F G` | `CategoryTheory.Bicategory.Modification.Oplax.Oplax` |
| `Oplax.OplaxTransˢ 𝔅 ℭ` |  |  | `CategoryTheory.Oplax.OplaxTrans.categoryStruct 𝔅 ℭ` | `CategoryTheory.Bicategory.NaturalTransformation.Oplax.Oplax` |
| `Oplax.OplaxTransᵇ 𝔅 ℭ` |  |  | `CategoryTheory.Oplax.OplaxTrans.OplaxFunctor.bicategory 𝔅 ℭ` | `CategoryTheory.Bicategory.FunctorBicategory.Oplax.Oplax` |
| `Oplax.OplaxTransᶜ F G` |  |  | `CategoryTheory.Oplax.OplaxTrans.homCategory F G` | `CategoryTheory.Bicategory.Modification.Oplax.Oplax` |
| `Oplax.StrongTransˢ 𝔅 ℭ` |  |  | `CategoryTheory.Oplax.StrongTrans.categoryStruct 𝔅 ℭ` | `CategoryTheory.Bicategory.NaturalTransformation.Oplax.Oplax` |
| `Oplax.StrongTransᶜ F G` |  |  | `CategoryTheory.Oplax.StrongTrans.homCategory F G` | `CategoryTheory.Bicategory.Modification.Oplax.Oplax` |
| `Opposite.Homᶜ 𝔅 a b` |  |  | `Bicategory.Opposite.homCategory 𝔅 a b` | `CategoryTheory.Bicategory.Opposites.Opposite` |
| `Opposite.shift 𝒞` |  |  | `CategoryTheory.Pretriangulated.Opposite.instHasShiftOppositeInt 𝒞` | `CategoryTheory.Triangulated.Opposite.Basic.Opposite` |
| `OppositeShiftᶜ 𝒞 A` |  |  | `CategoryTheory.instCategoryOppositeShift 𝒞 A` | `CategoryTheory.Shift.Opposite` |
| `Overᶜ 𝒯 X` |  |  | `instCategoryOver 𝒯 X` | `CategoryTheory.Comma.Over.Basic` |
| `Pathsᶜ q` |  |  | `CategoryTheory.Paths.categoryPaths q` | `CategoryTheory.PathCategory.Basic` |
| `Pith-Homᵍ 𝔅 a b` |  |  | `CategoryTheory.Bicategory.Pith.homGroupoid 𝔅 a b` | `CategoryTheory.Bicategory.LocallyGroupoid` |
| `Pithᵇ 𝔅` |  |  | `CategoryTheory.Bicategory.Pith.inst 𝔅` | `CategoryTheory.Bicategory.LocallyGroupoid` |
| `PreOneHypercoverᶜ 𝒞 S` |  |  | `CategoryTheory.PreOneHypercover.instCategory 𝒞 S` | `CategoryTheory.Sites.Hypercover.One` |
| `PreZeroHypercoverᶜ 𝒞 S` |  |  | `CategoryTheory.PreZeroHypercover.instCategory 𝒞 S` | `CategoryTheory.Sites.Hypercover.Zero` |
| `Pseudofunctor.CoGrothendieckˢ F` |  |  | `CategoryTheory.Pseudofunctor.CoGrothendieck.categoryStruct F` | `CategoryTheory.Bicategory.Grothendieck.Pseudofunctor` |
| `Pseudofunctor.CoGrothendieckᶜ F` |  |  | `CategoryTheory.Pseudofunctor.CoGrothendieck.category F` | `CategoryTheory.Bicategory.Grothendieck.Pseudofunctor` |
| `Pseudofunctor.Grothendieckˢ F` |  |  | `CategoryTheory.Pseudofunctor.Grothendieck.categoryStruct F` | `CategoryTheory.Bicategory.Grothendieck.Pseudofunctor` |
| `Pseudofunctor.Grothendieckᶜ F` |  |  | `CategoryTheory.Pseudofunctor.Grothendieck.category F` | `CategoryTheory.Bicategory.Grothendieck.Pseudofunctor` |
| `Pseudofunctorˢ 𝔅 ℭ` |  |  | `CategoryTheory.Pseudofunctor.StrongTrans.categoryStruct 𝔅 ℭ` | `CategoryTheory.Bicategory.NaturalTransformation.Pseudo` |
| `Pseudofunctorᵇ 𝔅 ℭ` |  |  | `CategoryTheory.Pseudofunctor.StrongTrans.instBicategory 𝔅 ℭ` | `CategoryTheory.Bicategory.FunctorBicategory.Pseudo` |
| `PullbackShiftᶜ 𝒞 x` |  |  | `CategoryTheory.instCategoryPullbackShift 𝒞 x` | `CategoryTheory.Shift.Pullback` |
| `Quiver.FreeGroupoidᶜ q` |  |  | `Quiver.FreeGroupoid.instCategory q` | `CategoryTheory.Groupoid.FreeGroupoid.Quiver` |
| `RightExactFunctorᶜ 𝒞 𝒟` |  |  | the category on `RightExactFunctor C D` | `CategoryTheory.Limits.ExactFunctor` |
| `RightResolutionᶜ Φ X₂` |  |  | `CategoryTheory.LocalizerMorphism.RightResolution.instCategory Φ X₂` | `CategoryTheory.Localization.Resolution` |
| `RingObjCatᶜ 𝒞` |  |  | `CategoryTheory.RingObjCat.instCategory 𝒞` | `CategoryTheory.Monoidal.Ring` |
| `Sheafᶜ J 𝒜` |  |  | the category on `Sheaf J A` | `CategoryTheory.Sites.Sheaf` |
| `SingleFunctorsᶜ 𝒞 𝒟 A` |  |  | `CategoryTheory.SingleFunctors.instCategory 𝒞 𝒟 A` | `CategoryTheory.Shift.SingleFunctors` |
| `Skeletonᶜ 𝒞` |  |  | `CategoryTheory.instCategorySkeleton 𝒞` | `CategoryTheory.Skeletal` |
| `SpanBicatˢ Wₗ Wᵣ` |  |  | `CategoryTheory.Span.SpanBicat.instCategoryStruct Wₗ Wᵣ` | `CategoryTheory.Bicategory.Span.Basic` |
| `SpanBicatᵇ Wₗ Wᵣ` |  |  | `CategoryTheory.Span.SpanBicat.instBicategory Wₗ Wᵣ` | `CategoryTheory.Bicategory.Span.Basic` |
| `Spanᶜ Wₗ Wᵣ c c'` |  |  | `CategoryTheory.Span.instCategory Wₗ Wᵣ c c'` | `CategoryTheory.Bicategory.Span.Basic` |
| `Squareᶜ 𝒞` |  |  | `CategoryTheory.Square.category 𝒞` | `CategoryTheory.Square` |
| `StrongTransᶜ F G` |  |  | `CategoryTheory.Pseudofunctor.StrongTrans.homCategory F G` | `CategoryTheory.Bicategory.Modification.Pseudo` |
| `StructuredArrowᶜ S T` |  |  | `instCategoryStructuredArrow S T` | `CategoryTheory.Comma.StructuredArrow.Basic` |
| `Subterminalsᶜ 𝒞` |  |  | `CategoryTheory.instCategorySubterminals 𝒞` | `CategoryTheory.Subterminal` |
| `Triangleᶜ 𝒞` |  |  | `CategoryTheory.Pretriangulated.triangleCategory 𝒞` | `CategoryTheory.Triangulated.Basic` |
| `Triangulated.SpectralObjectᶜ 𝒞 ℐ` |  |  | `CategoryTheory.Triangulated.SpectralObject.instCategory 𝒞 ℐ` | `CategoryTheory.Triangulated.SpectralObject.Triangulated` |
| `Underᶜ 𝒯 X` |  |  | `instCategoryUnder 𝒯 X` | `CategoryTheory.Comma.Over.Basic` |
| `WithInitialᶜ 𝒞` |  |  | `CategoryTheory.WithInitial.instCategory 𝒞` | `CategoryTheory.WithTerminal.Basic` |
| `WithTerminalᶜ 𝒞` |  |  | `CategoryTheory.WithTerminal.instCategory 𝒞` | `CategoryTheory.WithTerminal.Basic` |
| `ZeroHypercoverᶜ J S` |  |  | `CategoryTheory.Precoverage.ZeroHypercover.instCategory J S` | `CategoryTheory.Sites.Hypercover.Zero` |
| `forget₂⟨ i ⟩` |  |  | `forget₂ i` | `CategoryTheory.ConcreteCategory.Forget` |
| `forget⟨ i ⟩` |  |  | `forget i` | `CategoryTheory.ConcreteCategory.Forget` |
| `hom⟨ i ⟩ f` |  |  | `ConcreteCategory.hom i f` | `CategoryTheory.ConcreteCategory.Basic` |
| `Δᶜ⟨ 𝒞 ， X ⟩` |  |  | `ComonObj.comul 𝒞 X` | `CategoryTheory.Monoidal.Comon` |
| `Πᶜ 𝒞` |  |  | `CategoryTheory.pi 𝒞` | `CategoryTheory.Pi.Basic` |
| `α_ 𝒱 X Y Z` |  |  | `MonoidalCategoryStruct.associator X Y Z` | `CategoryTheory.Monoidal.Category` |
| `αᵇ⟨ 𝔅 ⟩ f g h` |  |  | `Bicategory.associator 𝔅 f g h` | `CategoryTheory.Bicategory.Basic` |
| `β_ 𝔅 X Y` |  |  | `BraidedCategory.braiding 𝔅 X Y` | `CategoryTheory.Monoidal.Braided.Basic` |
| `ε⟨ 𝒞 ， X ⟩` |  |  | `ComonObj.counit 𝒞 X` | `CategoryTheory.Monoidal.Comon` |
| `ζ⟨ 𝒞 ， X ⟩` |  |  | `AddMonObj.zero 𝒞 X` | `CategoryTheory.Monoidal.Mon` |
| `ζ⟬ i ⟭` |  |  | `AddMonObj.zero i` | `CategoryTheory.Monoidal.Mon` |
| `η⟨ 𝒞 ， X ⟩` |  |  | `MonObj.one 𝒞 X` | `CategoryTheory.Monoidal.Mon` |
| `η⟬ i ⟭` |  |  | `MonObj.one i` | `CategoryTheory.Monoidal.Mon` |
| `ι⟨ 𝒞 ， X ⟩` |  |  | `GrpObj.inv 𝒞 X` | `CategoryTheory.Monoidal.Grp` |
| `λ_ 𝒱 X` |  |  | `MonoidalCategoryStruct.leftUnitor X` | `CategoryTheory.Monoidal.Category` |
| `λᵇ⟨ 𝔅 ⟩ f` |  |  | `Bicategory.leftUnitor 𝔅 f` | `CategoryTheory.Bicategory.Basic` |
| `μ⟨ 𝒞 ， X ⟩` |  |  | `MonObj.mul 𝒞 X` | `CategoryTheory.Monoidal.Mon` |
| `μ⟬ i ⟭` |  |  | `MonObj.mul i` | `CategoryTheory.Monoidal.Mon` |
| `ρ_ 𝒱 X` |  |  | `MonoidalCategoryStruct.rightUnitor X` | `CategoryTheory.Monoidal.Category` |
| `ρᵇ⟨ 𝔅 ⟩ f` |  |  | `Bicategory.rightUnitor 𝔅 f` | `CategoryTheory.Bicategory.Basic` |
| `σ⟨ 𝒞 ， X ⟩` |  |  | `AddMonObj.add 𝒞 X` | `CategoryTheory.Monoidal.Mon` |
| `σ⟬ i ⟭` |  |  | `AddMonObj.add i` | `CategoryTheory.Monoidal.Mon` |
| `↥ᴮ X` |  | 1000 right | `CategoryTheory.Bundled.α X` | `CategoryTheory.ConcreteCategory.Bundled` |
| `↾ f` |  | 1000 right | `TypeCat.ofHom f` | `CategoryTheory.Types.Basic` |
| `∏ᶜ⟨ 𝒞 ⟩ f` |  |  | `Limits.piObj 𝒞 f` | `CategoryTheory.Limits.Shapes.Products` |
| `∐⟨ 𝒞 ⟩ f` |  |  | `Limits.sigmaObj 𝒞 f` | `CategoryTheory.Limits.Shapes.Products` |
| `⊤_ 𝒞` |  |  | `Limits.terminal 𝒞` | `CategoryTheory.Limits.Shapes.Terminal` |
| `⊥_ 𝒞` |  |  | `Limits.initial 𝒞` | `CategoryTheory.Limits.Shapes.Terminal` |
| `⌜ C ⌝` |  |  | the category on C | `CategoryTheory.Category.Basic` |
| `⌜ 𝒞 ⌝ᵐ` |  |  | the monoidal structure on 𝒞 | `CategoryTheory.Monoidal.Category` |
| `⌜ C ⌝ₛ` |  |  | the small category on C | `CategoryTheory.Category.Basic` |
| `F $₁ f` |  | 100 right | `CategoryTheory.Functor.map F f` | `CategoryTheory.Functor.Basic` |
| `F $₂ η` |  | 100 right | `PrelaxFunctorStruct.map₂ F η` | `CategoryTheory.Bicategory.Functor.Prelax` |
| `𝒞 ×ᶜ 𝒟` |  | 35 right | `CategoryTheory.prod' 𝒞 𝒟` | `CategoryTheory.Products.Basic` |
| `f ×ₘ g` |  | 70 right | `CategoryTheory.Prod.mkHom f g` | `CategoryTheory.Products.Basic` |
| `𝒞 ˢᵗ` |  | 1024 left | `Category.toCategoryStruct 𝒞` | `CategoryTheory.Category.Basic` |
| `C ᴹᵒᵖ` |  | 1024 left | `MonoidalOpposite C` | `CategoryTheory.Monoidal.Opposite` |
| `𝒞 ᴹᵒᵖᶜ` |  | 1024 left | `CategoryTheory.MonoidalOpposite.monoidalOppositeCategory 𝒞` | `CategoryTheory.Monoidal.Opposite` |
| `𝒞 ᵒᵖˢ` |  | 1024 left | `CategoryTheory.CategoryStruct.opposite 𝒞` | `CategoryTheory.Opposites` |
| `𝔅 ᵒᵖᵇ` |  | 1024 left | `Bicategory.Opposite.bicategory 𝔅` | `CategoryTheory.Bicategory.Opposites` |
| `𝒞 ᵒᵖᶜ` |  | 1024 left | `Category.opposite 𝒞` | `CategoryTheory.Opposites` |
| `𝒞 ᵠ` |  | 1024 left | `CategoryStruct.toQuiver` | `CategoryTheory.Category.Basic` |
| `X ⇧⟨ s ⟩ n` |  | 90 left | `(shiftFunctor s n) .obj X` | `CategoryTheory.Shift.Basic` |
| `f ≅ᵇ⟨ i ⟩ g` |  | 10 right | `Iso f g` | `CategoryTheory.Bicategory.Basic` |
| `F ≅ᶠ G` |  | 10 right | `Iso F G` | `CategoryTheory.Functor.Category` |
| `X ≅ₛ Y` |  | 10 right | `Iso X Y` | `CategoryTheory.Iso` |
| `X ≅ Y` |  | 10 right | `Iso X Y` | `CategoryTheory.Iso` |
| `X ≅⟨ 𝒞 ⟩ Y` |  | 10 right | `Iso 𝒞 X Y` | `CategoryTheory.Iso` |
| `𝒞 ≌ᶜ 𝒟` |  | 10 right | `CategoryTheory.Equivalence.instCategory 𝒞 𝒟` | `CategoryTheory.Equivalence` |
| `𝒞 ≌ 𝒟` |  | 10 right | `CategoryTheory.Equivalence 𝒞 𝒟` | `CategoryTheory.Equivalence` |
| `a ≪≫ b` |  | 80 right | `Iso.trans a b` | `CategoryTheory.Iso` |
| `f ≫ᵇ⟨ i ⟩ g` |  | 80 right | `CategoryStruct.comp f g` | `CategoryTheory.Bicategory.Basic` |
| `f ≫ g` |  | 80 right | `CategoryStruct.comp f g` | `CategoryTheory.Category.Basic` |
| `f ≫⟨ i ⟩ g` |  | 80 right | `CategoryStruct.comp f g` | `CategoryTheory.Category.Basic` |
| `𝒞 ⊕ᶜ 𝒟` |  | 30 right | `CategoryTheory.sum 𝒞 𝒟` | `CategoryTheory.Sums.Basic` |
| `f ⊗ᵢ g` |  | 70 right | `CategoryTheory.MonoidalCategory.tensorIso f g` | `CategoryTheory.Monoidal.Category` |
| `X ⊗ᶜ⟨ 𝒱 ⟩ Y` |  | 70 right | `MonoidalCategoryStruct.tensorObj X Y` | `CategoryTheory.Monoidal.Category` |
| `f ⊗ₘ g` |  | 70 right | `MonoidalCategoryStruct.tensorHom f g` | `CategoryTheory.Monoidal.Category` |
| `X ⊞⟨ 𝒞 ⟩ Y` |  | 20 right | `Limits.biprod 𝒞 X Y` | `CategoryTheory.Limits.Shapes.BinaryBiproducts` |
| `F ⊣ G` |  | 15 left | `Adjunction F G` | `CategoryTheory.Adjunction.Basic` |
| `F ⋙ G` |  | 80 right | `CategoryTheory.Functor.comp F G` | `CategoryTheory.Functor.Basic` |
| `η ▷ᵇ h` |  | 81 left | `Bicategory.whiskerRight η h` | `CategoryTheory.Bicategory.Basic` |
| `f ▷ᵢ Y` |  | 81 left | `CategoryTheory.MonoidalCategory.whiskerRightIso f Y` | `CategoryTheory.Monoidal.Category` |
| `f ▷ Y` |  | 81 left | `MonoidalCategoryStruct.whiskerRight f Y` | `CategoryTheory.Monoidal.Category` |
| `f ◁ᵇ η` |  | 81 right | `Bicategory.whiskerLeft f η` | `CategoryTheory.Bicategory.Basic` |
| `X ◁ᵢ f` |  | 81 right | `CategoryTheory.MonoidalCategory.whiskerLeftIso X f` | `CategoryTheory.Monoidal.Category` |
| `X ◁ f` |  | 81 right | `MonoidalCategoryStruct.whiskerLeft X f` | `CategoryTheory.Monoidal.Category` |
| `α ◫ β` |  | 80 left | `CategoryTheory.NatTrans.hcomp α β` | `CategoryTheory.Functor.Category` |
| `X ⟶ˢ⟨ 𝒞 ⟩ Y` |  | 10 right | `Quiver.Hom X Y` | `CategoryTheory.Category.Basic` |
| `a ⟶ᵇ⟨ 𝔅 ⟩ b` |  | 10 right | `Quiver.Hom a b` | `CategoryTheory.Bicategory.Basic` |
| `X ⟶ₛ Y` |  | 10 right | `Quiver.Hom X Y` | `CategoryTheory.Category.Basic` |
| `X ⟶ Y` |  | 10 right | `Quiver.Hom X Y` | `CategoryTheory.Category.Basic` |
| `X ⟶⟨ 𝒞 ⟩ Y` |  | 10 right | `Quiver.Hom X Y` | `CategoryTheory.Category.Basic` |
| `f ⟹ᵇ⟨ i ⟩ g` |  | 10 right | `Quiver.Hom f g` | `CategoryTheory.Bicategory.Basic` |
| `F ⟹ G` |  | 10 right | `Quiver.Hom F G` | `CategoryTheory.Functor.Category` |
| `𝒞 ⥤ᶜ 𝒟` |  | 26 right | `Functor.category 𝒞 𝒟` | `CategoryTheory.Functor.Category` |
| `𝒞 ⥤ 𝒟` |  | 26 right | `CategoryTheory.Functor 𝒞 𝒟` | `CategoryTheory.Functor.Basic` |
| `X ⨯⟨ 𝒞 ⟩ Y` |  | 20 right | `Limits.prod 𝒞 X Y` | `CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts` |
| `X ⨿⟨ 𝒞 ⟩ Y` |  | 20 right | `Limits.coprod 𝒞 X Y` | `CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts` |
| `⨁ᶜ⟨ 𝒞 ⟩ f` |  |  | `Limits.biproduct 𝒞 f` | `CategoryTheory.Limits.Shapes.Biproducts` |
| `𝟘ᶜ 𝒞` |  |  | `OfNat.ofNat 0` | `CategoryTheory.Limits.Shapes.ZeroObjects` |
| `𝟙ˡ X` |  |  | `CategoryStruct.id X` | `CategoryTheory.Category.Basic` |
| `𝟙ᵇ⟨ 𝔅 ⟩ a` |  |  | `CategoryStruct.id a` | `CategoryTheory.Bicategory.Basic` |
| `𝟙ᵗ 𝒱` |  |  | `MonoidalCategoryStruct.tensorUnit` | `CategoryTheory.Monoidal.Category` |
| `𝟙ᶜ X` |  |  | `CategoryStruct.id X` | `CategoryTheory.Category.Basic` |
| `𝟙ᶠ F` |  |  | `CategoryStruct.id F` | `CategoryTheory.Functor.Category` |
| `𝟙₂⟨ 𝔅 ⟩ f` |  |  | `CategoryStruct.id f` | `CategoryTheory.Bicategory.Basic` |
| `𝟙ₛ X` |  |  | `CategoryStruct.id X` | `CategoryTheory.Category.Basic` |
| `𝟙⟨ 𝒞 ⟩ X` |  |  | `CategoryStruct.id X` | `CategoryTheory.Category.Basic` |
| `𝟭 𝒞` |  |  | `CategoryTheory.Functor.id 𝒞` | `CategoryTheory.Functor.Basic` |

## Combinatorics

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `F $q f` |  | 100 right | `Prefunctor.map F f` | `Combinatorics.Quiver.Prefunctor` |
| `q ᵒᵖᵠ` |  | 1024 left | `Quiver.opposite q` | `Combinatorics.Quiver.Basic` |
| `f ᵒᵖ₁` |  | 1024 left | `Quiver.Hom.op f` | `Combinatorics.Quiver.Basic` |
| `f ᵘⁿᵒᵖ₁` |  | 1024 left | `Quiver.Hom.unop f` | `Combinatorics.Quiver.Basic` |
| `G →g G'` |  | 50 left | `SimpleGraph.Hom G G'` | `Combinatorics.SimpleGraph.Maps` |
| `G ↪g G'` |  | 50 left | `SimpleGraph.Embedding G G'` | `Combinatorics.SimpleGraph.Maps` |
| `M ↾ₘ R` |  | 65 left | `Matroid.restrict M R` | `Combinatorics.Matroid.Minor.Restrict` |
| `G ≃g G'` |  | 50 left | `SimpleGraph.Iso G G'` | `Combinatorics.SimpleGraph.Maps` |
| `N ≤m M` | `N ≤mᵖ M` | 50 | `Matroid.IsMinor N M` | `Combinatorics.Matroid.Minor.Order` |
| `N ≤r M` | `N ≤rᵖ M` | 50 | `Matroid.IsRestriction N M` | `Combinatorics.Matroid.Minor.Restrict` |
| `G ⊑ H` | `G ⊑ᵖ H` | 50 | `SimpleGraph.IsContained G H` | `Combinatorics.SimpleGraph.Copy` |
| `G ⊕g H` |  | 60 left | `SimpleGraph.sum G H` | `Combinatorics.SimpleGraph.Sum` |
| `F ⋙q G` |  | 60 left | `Prefunctor.comp F G` | `Combinatorics.Quiver.Prefunctor` |
| `G □ H` |  | 70 left | `SimpleGraph.boxProd G H` | `Combinatorics.SimpleGraph.Prod` |
| `M ✶` |  | 1024 left | `Matroid.dual M` | `Combinatorics.Matroid.Dual` |
| `X ⟶q⟨ q ⟩ Y` |  | 10 right | `Quiver.Hom q X Y` | `Combinatorics.Quiver.Basic` |
| `q ⥤q r` |  | 50 left | `Prefunctor q r` | `Combinatorics.Quiver.Prefunctor` |
| `M ／ C` |  | 75 left | `Matroid.contract M C` | `Combinatorics.Matroid.Minor.Contract` |
| `M ＼ D` |  | 75 left | `Matroid.delete M D` | `Combinatorics.Matroid.Minor.Delete` |

## Data

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `!⟨ a ⟩` |  |  | `Matrix.vecCons a Matrix.vecEmpty` | `Data.Fin.VecNotation` |
| `!⟨ a ， b ⟩` |  |  | `Matrix.vecCons a (Matrix.vecCons b Matrix.vecEmpty)` | `Data.Fin.VecNotation` |
| `Finsupp.degree· d` |  |  | `DFunLike.coe Finsupp.degree d` | `Data.Finsupp.Weight.Finsupp` |
| `Finsupp.to_multiset· f` |  |  | `DFunLike.coe Finsupp.toMultiset f` | `Data.Finsupp.Multiset.Finsupp` |
| `Finsupp.weight· w d` |  |  | `DFunLike.coe (Finsupp.weight w) d` | `Data.Finsupp.Weight.Finsupp` |
| `T% F σ` |  |  | `T% σ` | `Data.Bundle` |
| `[]ᵥ` |  |  | `Matrix.vecEmpty` | `Data.Fin.VecNotation` |
| `of_deg_lex· a` |  |  | `DFunLike.coe ofDegLex a` | `Data.Finsupp.MonomialOrder.DegLex` |
| `set_of p` |  |  | `Set.ofPred p` | `Data.Set.Defs` |
| `s⟨ x ， y ⟩` |  |  | `Sym2.mk x y` | `Data.Sym.Sym2` |
| `to_deg_lex· a` |  |  | `DFunLike.coe toDegLex a` | `Data.Finsupp.MonomialOrder.DegLex` |
| `Π₀ β` |  | 1000 right | `DFinsupp β` | `Data.DFinsupp.Defs` |
| `ℕ+` |  |  | `PNat` | `Data.PNat.Notation` |
| `ℕ∞` |  |  | `ENat` | `Data.ENat.Defs` |
| `ℚ≥0` |  |  | `NNRat` | `Data.Rat.Init` |
| `ℚ≥0↑ a` |  |  | `NNRat.cast a` | `Data.Rat.Init` |
| `n !` |  | 1024 left | `Nat.factorial n` | `Data.Nat.Factorial.Basic` |
| `f '' s` |  | 80 right | `Set.image f s` | `Data.Set.Defs` |
| `M *ᵥ v` |  | 73 right | `Matrix.mulVec M v` | `Data.Matrix.Mul` |
| `M *ₘ N` |  | 70 left | `HMul.hMul M N` at `Matrix` | `Data.Matrix.Mul` |
| `a ::ᵥ v` |  | 67 right | `Matrix.vecCons a v` | `Data.Fin.VecNotation` |
| `a ::ₘ s` |  | 67 right | `Multiset.cons a s` | `Data.Multiset.ZeroCons` |
| `l ~r l'` | `l ~rᵖ l'` | 50 | `List.IsRotated l l'` | `Data.List.Rotate` |
| `s ×ˢᶠ t` |  | 82 right | `SProd.sprod s t` at `Finset` | `Data.Finset.Prod` |
| `s ×ˢ t` |  | 82 right | `SProd.sprod s t` at `Set` | `Data.Set.Operations` |
| `v ᵥ* M` |  | 73 left | `Matrix.vecMul v M` | `Data.Matrix.Mul` |
| `s ᶜˢ` |  | 1024 left | `Finset.compls s` | `Data.Finset.Sups` |
| `n ‼` |  | 1024 left | `Nat.doubleFactorial n` | `Data.Nat.Factorial.DoubleFactorial` |
| `f ⁻¹' s` |  | 80 right | `Set.preimage f s` | `Data.Set.Operations` |
| `α →₀ β` |  | 0 right | `Finsupp α β` | `Data.Finsupp.Defs` |
| `α →∙ β` |  | 0 right | `PFun α β` | `Data.PFun` |
| `a ≡mod⟨ n ⟩ b` | `a ≡modᵖ⟨ n ⟩ b` | 50 | `Nat.ModEq n a b` | `Data.Nat.ModEq` |
| `a ≡zmod⟨ n ⟩ b` | `a ≡zmodᵖ⟨ n ⟩ b` | 50 | `Int.ModEq n a b` | `Data.Int.ModEq` |
| `s ⊻ t` |  | 74 left | `HasSups.sups s t` | `Data.Set.Sups` |
| `s ⊼ t` |  | 75 left | `HasInfs.infs s t` | `Data.Set.Sups` |
| `v ⬝ᵥ w` |  | 72 left | `dotProduct v w` | `Data.Matrix.Mul` |
| `♯ s` |  | 1000 right | `Finset.card s` | `Data.Finset.Card` |
| `｛ a ， b ｝ˢ` |  |  | `Insert.insert a (Singleton.singleton b)` at `Set` | `Data.Set.Defs` |
| `｛ a ， b ｝ᶠ` |  |  | `Insert.insert a (Singleton.singleton b)` at `Finset` | `Data.Finset.Insert` |
| `｛ a ｝ˢ` |  |  | `Singleton.singleton a` at `Set` | `Data.Set.Defs` |
| `｛ a ｝ᶠ` |  |  | `Singleton.singleton a` at `Finset` | `Data.Finset.Insert` |
| `𝒫 s` |  | 1000 right | `Set.powerset s` | `Data.Set.Defs` |

## FieldTheory

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `F ⦅ x ⦆` |  | 1024 left | `F⟮x⟯` | `FieldTheory.IntermediateField.Adjoin.Defs` |
| `K ⟮X⟯` |  | 1024 left | `RatFunc K` | `FieldTheory.RatFunc.Defs` |

## Geometry

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `MfldCatᶜ I n` |  |  | `ModelWithCorners.MfldCat.instCategory I n` | `Geometry.Manifold.Category.MfldCat.OfModel` |
| `PresheafedSpaceᶜ 𝒞` |  |  | `AlgebraicGeometry.PresheafedSpace.categoryOfPresheafedSpaces 𝒞` | `Geometry.RingedSpace.PresheafedSpace` |
| `SheafedSpaceᶜ 𝒞` |  |  | `AlgebraicGeometry.SheafedSpace.instCategory 𝒞` | `Geometry.RingedSpace.SheafedSpace` |
| `𝓡∂ n` |  |  | `𝓡∂ n` | `Geometry.Manifold.Instances.Real` |
| `𝓡 n` |  |  | `𝓡 n` | `Geometry.Manifold.Instances.Real` |
| `∠⟨ V ⟩ p₁ p₂ p₃` |  |  | `EuclideanGeometry.angle V p₁ p₂ p₃` | `Geometry.Euclidean.Angle.Unoriented.Affine` |
| `∡⟨ V ⟩ p₁ p₂ p₃` |  |  | `EuclideanGeometry.oangle V p₁ p₂ p₃` | `Geometry.Euclidean.Angle.Oriented.Affine` |
| `𝓘 𝕜 E` |  |  | `modelWithCornersSelf 𝕜 E` | `Geometry.Manifold.IsManifold.Basic` |

## GroupTheory

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `Equiv.Perm.sign· f` |  |  | `DFunLike.coe Equiv.Perm.sign f` | `GroupTheory.Perm.Sign.Equiv.Perm` |
| `r /ₒ s` |  | 70 left | `OreLocalization.oreDiv r s` | `GroupTheory.OreLocalization.Basic` |
| `M ᵈᵃᵃ` |  | 1024 left | `DomAddAct M` | `GroupTheory.GroupAction.DomAct.Basic` |
| `M ᵈᵐᵃ` |  | 1024 left | `DomMulAct M` | `GroupTheory.GroupAction.DomAct.Basic` |
| `A →*⟨ M ⟩ B` |  | 0 right | `MulDistribMulActionHom (MonoidHom.id M) A B` | `GroupTheory.GroupAction.Hom` |
| `R →+*⟨ M ⟩ S` |  | 0 right | `MulSemiringActionHom (MonoidHom.id M) R S` | `GroupTheory.GroupAction.Hom` |
| `A →+⟨ M ⟩ B` |  | 0 right | `DistribMulActionHom (MonoidHom.id M) A B` | `GroupTheory.GroupAction.Hom` |
| `A →ₑ*⟨ φ ⟩ B` |  | 0 right | `MulDistribMulActionHom φ A B` | `GroupTheory.GroupAction.Hom` |
| `R →ₑ+*⟨ φ ⟩ S` |  | 0 right | `MulSemiringActionHom φ R S` | `GroupTheory.GroupAction.Hom` |
| `A →ₑ+⟨ φ ⟩ B` |  | 0 right | `DistribMulActionHom φ A B` | `GroupTheory.GroupAction.Hom` |
| `X →ₑ⟨ φ ⟩ Y` |  | 0 right | `MulActionHom φ X Y` | `GroupTheory.GroupAction.Hom` |
| `X →⟨ M ⟩ Y` |  | 0 right | `MulActionHom (id M) X Y` | `GroupTheory.GroupAction.Hom` |

## LinearAlgebra

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `Gl n R` |  |  | `Matrix.GeneralLinearGroup n R` | `LinearAlgebra.Matrix.GeneralLinearGroup.Defs` |
| `Gl.det· g` |  |  | `DFunLike.coe Matrix.GeneralLinearGroup.det g` | `LinearAlgebra.Matrix.GeneralLinearGroup.Defs.Gl` |
| `LinearMap.det· f` |  |  | `DFunLike.coe LinearMap.det f` | `LinearAlgebra.Determinant.LinearMap` |
| `Matrix.of· f` |  |  | `DFunLike.coe Matrix.of f` | `LinearAlgebra.Matrix.Defs.Matrix` |
| `Sl n R` |  |  | `Matrix.SpecialLinearGroup n R` | `LinearAlgebra.Matrix.SpecialLinearGroup` |
| `ℙ K V` |  |  | `Projectivization K V` | `LinearAlgebra.Projectivization.Basic` |
| `⋀ R n M` |  |  | `ExteriorAlgebra.exteriorPower R n M` | `LinearAlgebra.ExteriorAlgebra.Basic` |
| `M ᴴ` |  | 1024 left | `Matrix.conjTranspose M` | `LinearAlgebra.Matrix.ConjTranspose` |
| `M ᵀ` |  | 1024 left | `Matrix.transpose M` | `LinearAlgebra.Matrix.Defs` |
| `P →ᵃ⟨ k ， V ， W ⟩ Q` |  | 0 right | `AffineMap k V P W Q` | `LinearAlgebra.AffineSpace.AffineMap` |
| `E →ₗ∙⟨ R ⟩ F` |  | 0 right | `LinearPMap (RingHom.id R) E F` | `LinearAlgebra.LinearPMap` |
| `R ∙ₛ x` |  | 70 | `Submodule.span R (Singleton.singleton x)` | `LinearAlgebra.Span.Defs` |
| `s₁ ∥ₐ s₂` | `s₁ ∥ₐᵖ s₂` | 50 | `AffineSubspace.Parallel s₁ s₂` | `LinearAlgebra.AffineSpace.AffineSubspace.Basic` |
| `P ≃ᵃ⟨ k ， V ， W ⟩ Q` |  | 0 | `AffineEquiv k P Q V W` | `LinearAlgebra.AffineSpace.AffineEquiv` |
| `x ≡smod⟨ U ⟩ y` | `x ≡smodᵖ⟨ U ⟩ y` | 50 | `SModEq U x y` | `LinearAlgebra.SModEq.Basic` |
| `A ⊗ᴷ B` |  | 100 left | `Matrix.kroneckerMap (fun a b => HMul.hMul a b) A B` | `LinearAlgebra.Matrix.Kronecker` |
| `x ⊗ₜ⟨ R ⟩ y` |  | 100 left | `TensorProduct.tmul R x y` | `LinearAlgebra.TensorProduct.Defs` |
| `M ⊗⟨ R ⟩ N` |  | 100 left | `TensorProduct R M N` | `LinearAlgebra.TensorProduct.Defs` |
| `A ⊙ B` |  | 100 left | `Matrix.hadamard A B` | `LinearAlgebra.Matrix.Hadamard` |
| `⟦ f ⟧ᵃ` |  |  | `DFunLike.coe f` at `AffineMap` | `LinearAlgebra.AffineSpace.AffineMap` |
| `⟦ e ⟧ᵃᵉ` |  |  | `DFunLike.coe e` | `LinearAlgebra.AffineSpace.AffineEquiv` |
| `⟦ b ⟧ᵇ` |  |  | `DFunLike.coe b` at `Module.Basis` | `LinearAlgebra.Basis.Defs` |
| `⨂ R s` |  |  | `PiTensorProduct R s` | `LinearAlgebra.PiTensorProduct.Basic` |

## Logic

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `↿ f` |  | 1000 right | `Function.HasUncurry.uncurry f` | `Logic.Function.Basic` |
| `f ^⟨ n ⟩` |  | 1024 left | `Nat.iterate f n` | `Logic.Function.Iterate` |
| `f on g` |  | 2 left | `Function.onFun f g` | `Logic.Function.Defs` |
| `α ↪ β` |  | 0 | `Function.Embedding α β` | `Logic.Embedding.Basic` |
| `e ≫ₚ e'` |  | 100 right | `PartialEquiv.trans e e'` | `Logic.Equiv.PartialEquiv` |

## MeasureTheory

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `AeStronglyMeasurable⟬ m ⟭ f μ` | `AeStronglyMeasurableᵖ⟬ m ⟭ f μ` |  | `MeasureTheory.AEStronglyMeasurable m f μ` | `MeasureTheory.Function.StronglyMeasurable.AeStronglyMeasurable` |
| `MeasurableSet⟬ m ⟭ s` | `MeasurableSetᵖ⟬ m ⟭ s` |  | `MeasurableSet m s` | `MeasureTheory.MeasurableSpace.Defs` |
| `Measure⟬ m ⟭` |  |  | `MeasureTheory.Measure m` | `MeasureTheory.Measure.MeasureSpaceDef` |
| `StronglyMeasurable⟬ m ⟭ f` | `StronglyMeasurableᵖ⟬ m ⟭ f` |  | `MeasureTheory.StronglyMeasurable m f` | `MeasureTheory.Function.StronglyMeasurable.Basic` |
| `μH d` |  |  | `MeasureTheory.Measure.hausdorffMeasure d` | `MeasureTheory.Measure.Hausdorff` |
| `∀ᵐ μ p` | `∀ᵐᵖ μ p` |  | `Filter.Eventually p (MeasureTheory.ae μ)` | `MeasureTheory.OuterMeasure.Ae` |
| `∫⁻∂ μ f` |  |  | `MeasureTheory.lintegral μ f` | `MeasureTheory.Integral.Lebesgue.Basic` |
| `∫⁻∈ s f` |  |  | `MeasureTheory.lintegral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume s) f` | `MeasureTheory.Integral.Lebesgue.Basic` |
| `∫⁻∈∂ s μ f` |  |  | `MeasureTheory.lintegral (MeasureTheory.Measure.restrict μ s) f` | `MeasureTheory.Integral.Lebesgue.Basic` |
| `∫⁻ f` |  | 1000 right | `MeasureTheory.lintegral MeasureTheory.MeasureSpace.volume f` | `MeasureTheory.Integral.Lebesgue.Basic` |
| `∫∂ μ f` |  |  | `MeasureTheory.integral μ f` | `MeasureTheory.Integral.Bochner.Basic` |
| `∫∈ s f` |  |  | `MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume s) f` | `MeasureTheory.Integral.Bochner.Basic` |
| `∫∈∂ s μ f` |  |  | `MeasureTheory.integral (MeasureTheory.Measure.restrict μ s) f` | `MeasureTheory.Integral.Bochner.Basic` |
| `∫ f` |  | 1000 right | `MeasureTheory.integral MeasureTheory.MeasureSpace.volume f` | `MeasureTheory.Integral.Bochner.Basic` |
| `∫⟨ a ⋯ b ⟩ f` |  |  | `intervalIntegral f a b MeasureTheory.MeasureSpace.volume` | `MeasureTheory.Integral.IntervalIntegral.Basic` |
| `∫⟨ a ⋯ b ⟩∂ μ f` |  |  | `intervalIntegral f a b μ` | `MeasureTheory.Integral.IntervalIntegral.Basic` |
| `∮ c R f` |  |  | `circleIntegral f c R` | `MeasureTheory.Integral.CircleIntegral` |
| `s =ᵐˢ⟨ μ ⟩ t` | `s =ᵐˢᵖ⟨ μ ⟩ t` | 50 | `Filter.EventuallyEqSet (MeasureTheory.ae μ) s t` | `MeasureTheory.OuterMeasure.Ae` |
| `f =ᵐ⟨ μ ⟩ g` | `f =ᵐᵖ⟨ μ ⟩ g` | 50 | `Filter.EventuallyEq (MeasureTheory.ae μ) f g` | `MeasureTheory.OuterMeasure.Ae` |
| `α →ₘ⟨ μ ⟩ β` |  | 0 right | `MeasureTheory.AEEqFun α β μ` | `MeasureTheory.Function.AeEqFun` |
| `μ ∗ₘ ν` |  | 80 right | `MeasureTheory.Measure.mconv μ ν` | `MeasureTheory.Group.Convolution` |
| `μ ∗ ν` |  | 80 right | `MeasureTheory.Measure.conv μ ν` | `MeasureTheory.Group.Convolution` |
| `κ ∘ₘ μ` |  | 100 right | `MeasureTheory.Measure.bind μ κ` | `MeasureTheory.Measure.GiryMonad` |
| `α ≃ᵐ β` |  | 0 | `MeasurableEquiv α β` | `MeasureTheory.MeasurableSpace.Embedding` |
| `f ≤ᵐ⟨ μ ⟩ g` | `f ≤ᵐᵖ⟨ μ ⟩ g` | 50 | `Filter.EventuallyLE (MeasureTheory.ae μ) f g` | `MeasureTheory.OuterMeasure.Ae` |
| `μ ≪ ν` | `μ ≪ᵖ ν` | 50 | `MeasureTheory.Measure.AbsolutelyContinuous μ ν` | `MeasureTheory.Measure.AbsolutelyContinuous` |
| `s ⊆ᵐ⟨ μ ⟩ t` | `s ⊆ᵐᵖ⟨ μ ⟩ t` | 50 | `Filter.EventuallySubset (MeasureTheory.ae μ) s t` | `MeasureTheory.OuterMeasure.Ae` |
| `μ ⟂ₘ ν` | `μ ⟂ₘᵖ ν` | 50 | `MeasureTheory.Measure.MutuallySingular μ ν` | `MeasureTheory.Measure.MutuallySingular` |
| `⟦ f ⟧ᵐ` |  |  | `MeasureTheory.AEEqFun.cast f` | `MeasureTheory.Function.AeEqFun` |
| `⨍⁻∂ μ f` |  |  | `MeasureTheory.laverage μ f` | `MeasureTheory.Integral.Average` |
| `⨍∂ μ f` |  |  | `MeasureTheory.average μ f` | `MeasureTheory.Integral.Average` |

## ModelTheory

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `A →ᴸ⟨ L ⟩ B` |  | 0 right | `FirstOrder.Language.Hom L A B` | `ModelTheory.Basic` |
| `A ↪ᴸ⟨ L ⟩ B` |  | 0 | `FirstOrder.Language.Embedding L A B` | `ModelTheory.Basic` |
| `A ↪ₑ⟨ L ⟩ B` |  | 0 | `FirstOrder.Language.ElementaryEmbedding L A B` | `ModelTheory.ElementaryMaps` |
| `A ≃ᴸ⟨ L ⟩ B` |  | 0 | `FirstOrder.Language.Equiv L A B` | `ModelTheory.Basic` |
| `M ≃ₚ⟨ L ⟩ N` |  | 0 | `FirstOrder.Language.PartialEquiv L M N` | `ModelTheory.PartialEquiv` |

## NumberTheory

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `J⟨ a ∣ b ⟩` |  |  | `jacobiSym a b` | `NumberTheory.LegendreSymbol.JacobiSymbol` |
| `ℂ_⟨ p ⟩` |  |  | `PadicComplex p` | `NumberTheory.Padics.Complex` |
| `ℚ_⟨ p ⟩` |  |  | `Padic p` | `NumberTheory.Padics.PadicNumbers` |
| `ℤ_⟨ p ⟩` |  |  | `PadicInt p` | `NumberTheory.Padics.PadicIntegers` |
| `ℤ√ d` |  | 1000 right | `Zsqrtd d` | `NumberTheory.Zsqrtd.Basic` |
| `f ∣ₛ⟨ k ⟩ a` |  | 100 left | `SlashAction.map k a f` | `NumberTheory.ModularForms.SlashActions` |
| `𝓞 K` |  | 1000 right | `NumberField.RingOfIntegers K` | `NumberTheory.NumberField.Basic` |
| `𝔸⟨ R ， K ⟩` |  |  | `NumberField.AdeleRing R K` | `NumberTheory.NumberField.AdeleRing` |
| `𝒮ℒ` |  |  | `MonoidHom.range (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ)` | `NumberTheory.ModularForms.ArithmeticSubgroups` |

## Order

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `OrderDual.of_dual· a` |  |  | `DFunLike.coe OrderDual.ofDual a` | `Order.OrderDual.OrderDual` |
| `OrderDual.to_dual· a` |  |  | `DFunLike.coe OrderDual.toDual a` | `Order.OrderDual.OrderDual` |
| `of_lex· a` |  |  | `DFunLike.coe ofLex a` | `Order.Lex` |
| `to_lex· a` |  |  | `DFunLike.coe toLex a` | `Order.Lex` |
| `Ι a b` |  |  | `Set.uIoc a b` | `Order.Interval.Set.UnorderedInterval` |
| `↑⊤ a` |  | 1000 right | `WithTop.some a` | `Order.TypeTags` |
| `↑⊥ a` |  | 1000 right | `WithBot.some a` | `Order.TypeTags` |
| `∀ᶠ l p` | `∀ᶠᵖ l p` |  | `Filter.Eventually p l` | `Order.Filter.Defs` |
| `∃ᶠ l p` | `∃ᶠᵖ l p` |  | `Filter.Frequently p l` | `Order.Filter.Defs` |
| `⊤` |  |  | `Top.top` | `Order.Notation` |
| `⊥ₒ` |  |  | `Bot.bot` | `Order.Notation` |
| `⋂₀ S` |  | 1000 right | `Set.sInter S` | `Order.SetNotation` |
| `⋂∈ s f` |  |  | `Set.iInter (fun x => Set.iInter (Membership.mem s x) (fun _ => f x))` | `Order.SetNotation` |
| `⋂ f` |  | 1000 right | `Set.iInter f` | `Order.SetNotation` |
| `⋃₀ S` |  | 1000 right | `Set.sUnion S` | `Order.SetNotation` |
| `⋃∈ s f` |  |  | `Set.iUnion (fun x => Set.iUnion (Membership.mem s x) (fun _ => f x))` | `Order.SetNotation` |
| `⋃ f` |  | 1000 right | `Set.iUnion f` | `Order.SetNotation` |
| `a <⟨ p ⟩ q` |  | 2 right | `lt_of_lt_of_le a p q` | `Order.Defs.PartialOrder` |
| `s =ᶠˢ⟨ l ⟩ t` | `s =ᶠˢᵖ⟨ l ⟩ t` | 50 | `Filter.EventuallyEqSet l s t` | `Order.Filter.Defs` |
| `f =ᶠ⟨ l ⟩ g` | `f =ᶠᵖ⟨ l ⟩ g` | 50 | `Filter.EventuallyEq l f g` | `Order.Filter.Defs` |
| `f ×ᶠ g` |  | 82 right | `SProd.sprod f g` at `Filter` | `Order.Filter.Defs` |
| `α ×ₗ β` |  | 2 right | `Lex (α × β)` | `Order.Lex` |
| `α ᵒᵈ` |  | 1024 left | `OrderDual α` | `Order.OrderDual` |
| `a ᶜ` |  | 1024 left | `Compl.compl a` | `Order.Notation` |
| `α →o β` |  | 0 right | `OrderHom α β` | `Order.Hom.Basic` |
| `r →r s` |  | 25 | `RelHom r s` | `Order.RelIso.Basic` |
| `α →𝒄 β` |  | 0 right | `OmegaCompletePartialOrder.ContinuousHom α β` | `Order.OmegaCompletePartialOrder` |
| `α ↪o β` |  | 0 | `OrderEmbedding α β` | `Order.Hom.Basic` |
| `r ↪r s` |  | 25 | `RelEmbedding r s` | `Order.RelIso.Basic` |
| `a ⇔ b` |  | 100 left | `bihimp a b` | `Order.SymmDiff` |
| `a ⇨ b` |  | 60 right | `HImp.himp a b` | `Order.Notation` |
| `a ∆ b` |  | 100 left | `symmDiff a b` | `Order.SymmDiff` |
| `α ≃o β` |  | 0 | `OrderIso α β` | `Order.Hom.Basic` |
| `r ≃r s` |  | 25 | `RelIso r s` | `Order.RelIso.Basic` |
| `a ≤<⟨ p ⟩ q` |  | 2 right | `lt_of_le_of_lt a p q` | `Order.Defs.PartialOrder` |
| `f ≤ᶠ⟨ l ⟩ g` | `f ≤ᶠᵖ⟨ l ⟩ g` | 50 | `Filter.EventuallyLE l f g` | `Order.Filter.Defs` |
| `a ≤⟨ p ⟩ q` |  | 2 right | `le_trans a p q` | `Order.Defs.PartialOrder` |
| `r ≺i s` |  | 25 | `PrincipalSeg r s` | `Order.InitialSeg` |
| `r ≼i s` |  | 25 | `InitialSeg r s` | `Order.InitialSeg` |
| `s ⊆ᶠ⟨ l ⟩ t` | `s ⊆ᶠᵖ⟨ l ⟩ t` | 50 | `Filter.EventuallySubset l s t` | `Order.Filter.Defs` |
| `α ⊕ₗ β` |  | 1 right | `Lex (α ⊕ β)` | `Order.Lex` |
| `a ⋖ b` | `a ⋖ᵖ b` | 50 | `CovBy a b` | `Order.Defs.PartialOrder` |
| `a ⩿ b` | `a ⩿ᵖ b` | 50 | `WCovBy a b` | `Order.Defs.PartialOrder` |
| `⟦⟦ a ， b ⟧⟧` |  |  | `Set.uIcc a b` | `Order.Interval.Set.UnorderedInterval` |
| `⟦⟦ a ， b ⟧⟧ᶠ` |  |  | `Finset.uIcc a b` | `Order.Interval.Finset.Defs` |
| `⨅∈ s f` |  |  | `iInf (fun x => iInf (Membership.mem s x) (fun _ => f x))` | `Order.SetNotation` |
| `⨅ f` |  | 1000 right | `iInf f` | `Order.SetNotation` |
| `⨆∈ s f` |  |  | `iSup (fun x => iSup (Membership.mem s x) (fun _ => f x))` | `Order.SetNotation` |
| `⨆ f` |  | 1000 right | `iSup f` | `Order.SetNotation` |
| `￢ a` |  | 72 right | `HNot.hnot a` | `Order.Notation` |
| `𝓟 s` |  | 1000 right | `Filter.principal s` | `Order.Filter.Defs` |

## Probability

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `κ ×ₖ η` |  | 100 left | `ProbabilityTheory.Kernel.prod κ η` | `Probability.Kernel.Composition.Prod` |
| `η ∘ₖ κ` |  | 100 left | `ProbabilityTheory.Kernel.comp η κ` | `Probability.Kernel.Composition.Comp` |
| `κ ∥ₖ η` |  | 100 left | `ProbabilityTheory.Kernel.parallelComp κ η` | `Probability.Kernel.Composition.ParallelComp` |
| `μ ⊗ᵐ κ` |  | 100 left | `MeasureTheory.Measure.compProd μ κ` | `Probability.Kernel.Composition.MeasureCompProd` |
| `κ ⊗ₖ η` |  | 100 left | `ProbabilityTheory.Kernel.compProd κ η` | `Probability.Kernel.Composition.CompProd` |
| `f ⟂ᵢ⟨ μ ⟩ g` | `f ⟂ᵢᵖ⟨ μ ⟩ g` | 50 | `ProbabilityTheory.IndepFun f g μ` | `Probability.Independence.Basic` |
| `⟦ κ ⟧ᵏ a s` |  |  | `DFunLike.coe (DFunLike.coe κ a) s` | `Probability.Kernel.Defs` |

## RepresentationTheory

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `FdRepᶜ R G` |  |  | the category on `FDRep R G` | `RepresentationTheory.FdRep` |
| `Repᶜ k G` |  |  | `Rep.instCategory k G` | `RepresentationTheory.Rep.Basic` |
| `TopRepᶜ k G` |  |  | `TopRep.instCategory k G` | `RepresentationTheory.Continuous.TopRep` |
| `↥ᴿ X` |  | 1000 right | `Rep.V X` | `RepresentationTheory.Rep.Basic` |
| `↥ᵀᴿ X` |  | 1000 right | `TopRep.V X` | `RepresentationTheory.Continuous.TopRep` |

## RingTheory

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `Ideal.abs_norm· I` |  |  | `DFunLike.coe Ideal.absNorm I` | `RingTheory.Ideal.Norm.AbsNorm.Ideal` |
| `Ideal.comap· f I` |  |  | `Ideal.comap f I` | `RingTheory.Ideal.Maps.Ideal` |
| `Ideal.map· f I` |  |  | `Ideal.map f I` | `RingTheory.Ideal.Maps.Ideal` |
| `MvPowerSeries.C· a` |  |  | `DFunLike.coe MvPowerSeries.C a` | `RingTheory.MvPowerSeries.Basic.MvPowerSeries` |
| `MvPowerSeries.coeff· n φ` |  |  | `DFunLike.coe (MvPowerSeries.coeff n) φ` | `RingTheory.MvPowerSeries.Basic.MvPowerSeries` |
| `MvPowerSeries.constant_coeff· φ` |  |  | `DFunLike.coe MvPowerSeries.constantCoeff φ` | `RingTheory.MvPowerSeries.Basic.MvPowerSeries` |
| `MvPowerSeries.monomial· n a` |  |  | `DFunLike.coe (MvPowerSeries.monomial n) a` | `RingTheory.MvPowerSeries.Basic.MvPowerSeries` |
| `PowerSeries.C· a` |  |  | `DFunLike.coe PowerSeries.C a` | `RingTheory.PowerSeries.Basic.PowerSeries` |
| `PowerSeries.coeff· n φ` |  |  | `DFunLike.coe (PowerSeries.coeff n) φ` | `RingTheory.PowerSeries.Basic.PowerSeries` |
| `PowerSeries.constant_coeff· φ` |  |  | `DFunLike.coe PowerSeries.constantCoeff φ` | `RingTheory.PowerSeries.Basic.PowerSeries` |
| `RingHom.ker· f` |  |  | `RingHom.ker f` | `RingTheory.Ideal.Maps.RingHom` |
| `Ω⟨ S ⁄ R ⟩` |  |  | `KaehlerDifferential R S` | `RingTheory.Kaehler.Basic` |
| `x <ᵥ y` | `x <ᵥᵖ y` | 50 | `ValuativeRel.vlt x y` | `RingTheory.Valuation.ValuativeRel.Basic` |
| `x =ᵥ y` | `x =ᵥᵖ y` | 50 | `ValuativeRel.veq x y` | `RingTheory.Valuation.ValuativeRel.Basic` |
| `a ᵈ` |  | 1024 left | `Differential.deriv a` | `RingTheory.Derivation.DifferentialRing` |
| `A →ₐc⟨ R ⟩ B` |  | 0 right | `BialgHom R A B` | `RingTheory.Bialgebra.Hom` |
| `A →ₗc⟨ R ⟩ B` |  | 0 right | `CoalgHom R A B` | `RingTheory.Coalgebra.Hom` |
| `M →ₚₗ⟨ R ⟩ N` |  | 0 right | `PolynomialLaw R M N` | `RingTheory.PolynomialLaw.Basic` |
| `A ≃ₐc⟨ R ⟩ B` |  | 0 | `BialgEquiv R A B` | `RingTheory.Bialgebra.Equiv` |
| `A ≃ₗc⟨ R ⟩ B` |  | 0 | `CoalgEquiv R A B` | `RingTheory.Coalgebra.Equiv` |
| `x ≤ᵥ y` | `x ≤ᵥᵖ y` | 50 | `ValuativeRel.vle x y` | `RingTheory.Valuation.ValuativeRel.Basic` |
| `R ⟦X⟧` |  | 1024 left | `PowerSeries R` | `RingTheory.PowerSeries.Basic` |
| `R ⸨X⸩` |  | 1024 left | `LaurentSeries R` | `RingTheory.LaurentSeries` |
| `𝔸ᶠ⟨ R ， K ⟩` |  |  | `IsDedekindDomain.FiniteAdeleRing R K` | `RingTheory.DedekindDomain.FiniteAdeleRing` |

## SetTheory

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `ω₀` |  |  | `Ordinal.omega0` | `SetTheory.Ordinal.Basic` |
| `ℵ` |  |  | `Cardinal.aleph` | `SetTheory.Cardinal.Aleph` |
| `ℵ₀` |  |  | `Cardinal.aleph0` | `SetTheory.Cardinal.Defs` |
| `ℶ o` |  | 1000 right | `Cardinal.beth o` | `SetTheory.Cardinal.Aleph` |
| `♯ᶜ α` |  | 1000 right | `Cardinal.mk α` | `SetTheory.Cardinal.Defs` |
| `𝔠` |  |  | `Cardinal.continuum` | `SetTheory.Cardinal.Continuum` |

## SolverAdapter and Rules

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `a ✕ b` | `a ✕ᵖ b` | 70 left; the code 40 right | a product of two facts, for linarith | `SolverAdapter.Order` |
| `a ⨾ b` |  | 20 left | one more fact for a solver | `SolverAdapter.Reading` |
| `h +ᵉ k`, `h -ᵉ k` |  | 65 left | the sum, the difference of two equations | `SolverAdapter.Combinations` |
| `c *ᵉ h`, `h ᵉ* c`, `c •ᵉ h` |  | 70 right, 71 left, 73 right | a multiple of an equation | `SolverAdapter.Combinations` |
| `a ⋄ b` |  | 30 left | two shapes side by side, for the code of a data type | `Rules.DataCodes` |

## Topology

| Write | Code | Binds | Lean | Module |
|---|---|---|---|---|
| `AddCircle.mk p x` |  |  | `(x : AddCircle p)` | `Topology.Instances.AddCircle.Defs.AddCircle` |
| `HasProdᵘ f a` | `HasProdᵘᵖ f a` |  | `HasProd f a SummationFilter.unconditional` | `Topology.Algebra.InfiniteSum.Defs` |
| `HasSumᵘ f a` | `HasSumᵘᵖ f a` |  | `HasSum f a SummationFilter.unconditional` | `Topology.Algebra.InfiniteSum.Defs` |
| `IsClosed⟬ t ⟭ s` | `IsClosedᵖ⟬ t ⟭ s` |  | `IsClosed t s` | `Topology.Defs.Basic` |
| `IsOpen⟬ t ⟭ s` | `IsOpenᵖ⟬ t ⟭ s` |  | `IsOpen t s` | `Topology.Defs.Basic` |
| `Multipliableᵘ f` | `Multipliableᵘᵖ f` |  | `Multipliable f SummationFilter.unconditional` | `Topology.Algebra.InfiniteSum.Defs` |
| `Summableᵘ f` | `Summableᵘᵖ f` |  | `Summable f SummationFilter.unconditional` | `Topology.Algebra.InfiniteSum.Defs` |
| `TopCat.Presheafᶜ 𝒞 X` |  |  | `TopCat.instCategoryPresheaf 𝒞 X` | `Topology.Sheaves.Presheaf.TopCat` |
| `TopCat.Sheafᶜ 𝒞 X` |  |  | `TopCat.instCategorySheaf 𝒞 X` | `Topology.Sheaves.Sheaf.TopCat` |
| `v⟨ Γ ⟩ x` |  |  | `DFunLike.coe (Valued.v Γ) x` | `Topology.Algebra.Valued.ValuationTopology` |
| `∏' f` |  | 1000 right | `tprod f SummationFilter.unconditional` | `Topology.Algebra.InfiniteSum.Defs` |
| `∑' f` |  | 1000 right | `tsum f SummationFilter.unconditional` | `Topology.Algebra.InfiniteSum.Defs` |
| `x ~ᵢ y` | `x ~ᵢᵖ y` | 50 | `Inseparable x y` | `Topology.Defs.Filter` |
| `A →A⟨ R ⟩ B` |  | 0 right | `ContinuousAlgHom R A B` | `Topology.Algebra.Algebra` |
| `α →CO β` |  | 0 right | `ContinuousOpenMap α β` | `Topology.Hom.Open` |
| `α →C_c β` |  | 0 right | `CompactlySupportedContinuousMap α β` | `Topology.ContinuousMap.CompactlySupported` |
| `α →Co β` |  | 0 right | `ContinuousOrderHom α β` | `Topology.Order.Hom.Basic` |
| `α →C₀ β` |  | 0 right | `ZeroAtInftyContinuousMap α β` | `Topology.ContinuousMap.ZeroAtInfty` |
| `M →L⟨ R ⟩ N` |  | 0 right | `ContinuousLinearMap (RingHom.id R) M N` | `Topology.Algebra.Module.ContinuousLinearMap.Basic` |
| `E →P⟨ R ⟩ F` |  | 0 right | `PositiveContinuousLinearMap R E F` | `Topology.Algebra.Module.ContinuousLinearMap.Positive` |
| `M →SL⟨ σ ⟩ N` |  | 0 right | `ContinuousLinearMap σ M N` | `Topology.Algebra.Module.ContinuousLinearMap.Basic` |
| `P →ᴬ⟨ k ， V ， W ⟩ Q` |  | 0 right | `ContinuousAffineMap k P Q V W` | `Topology.Algebra.ContinuousAffineMap` |
| `α →ᵇ β` |  | 0 right | `BoundedContinuousFunction α β` | `Topology.ContinuousMap.Bounded.Basic` |
| `α →ᵈ β` |  | 0 | `Dilation α β` | `Topology.MetricSpace.Dilation` |
| `α →ᵤ β` |  | 0 right | `UniformFun α β` | `Topology.UniformSpace.UniformConvergenceTopology` |
| `α →ᵤ⟨ 𝔖 ⟩ β` |  | 0 right | `UniformOnFun α β 𝔖` | `Topology.UniformSpace.UniformConvergenceTopology` |
| `X →ᶜ₀ R` |  | 0 right | `ContinuousMapZero X R` | `Topology.ContinuousMap.ContinuousMapZero` |
| `X →ᶜ Y` |  | 0 right | `ContinuousMap X Y` | `Topology.ContinuousMap.Defs` |
| `A →ₜ* B` |  | 0 right | `ContinuousMonoidHom A B` | `Topology.Algebra.ContinuousMonoidHom` |
| `A →ₜ+ B` |  | 0 right | `ContinuousAddMonoidHom A B` | `Topology.Algebra.ContinuousMonoidHom` |
| `f ∘L g` |  | 80 right | `ContinuousLinearMap.comp f g` | `Topology.Algebra.Module.ContinuousLinearMap.Basic` |
| `A ≃A⟨ R ⟩ B` |  | 0 | `ContinuousAlgEquiv R A B` | `Topology.Algebra.Algebra.Equiv` |
| `M ≃L⟨ R ⟩ N` |  | 0 | `ContinuousLinearEquiv (RingHom.id R) M N` | `Topology.Algebra.Module.Equiv.Basic` |
| `M ≃SL⟨ σ ， τ ⟩ N` |  | 0 | `ContinuousLinearEquiv σ τ M N` | `Topology.Algebra.Module.Equiv.Basic` |
| `P ≃ᴬ⟨ k ， V ， W ⟩ Q` |  | 0 | `ContinuousAffineEquiv k P Q V W` | `Topology.Algebra.ContinuousAffineEquiv` |
| `α ≃ᵈ β` |  | 0 | `DilationEquiv α β` | `Topology.MetricSpace.DilationEquiv` |
| `α ≃ᵢ β` |  | 0 | `IsometryEquiv α β` | `Topology.MetricSpace.Isometry` |
| `α ≃ᵤ β` |  | 0 | `UniformEquiv α β` | `Topology.UniformSpace.Equiv` |
| `X ≃ₕ Y` |  | 0 | `ContinuousMap.HomotopyEquiv X Y` | `Topology.Homotopy.Equiv` |
| `M ≃ₜ* N` |  | 0 | `ContinuousMulEquiv M N` | `Topology.Algebra.ContinuousMonoidHom` |
| `M ≃ₜ+ N` |  | 0 | `ContinuousAddEquiv M N` | `Topology.Algebra.ContinuousMonoidHom` |
| `X ≃ₜ Y` |  | 0 | `Homeomorph X Y` | `Topology.Homeomorph.Defs` |
| `e ≫ₕ e'` |  | 100 right | `OpenPartialHomeomorph.trans e e'` | `Topology.OpenPartialHomeomorph.Composition` |
| `x ⤳ b` | `x ⤳ᵖ b` | 50 | `Specializes x b` | `Topology.Defs.Filter` |
| `⟦ e ⟧ʰ` |  |  | `OpenPartialHomeomorph.toFun' e` | `Topology.OpenPartialHomeomorph.Defs` |
| `⟦ f ⟧ᴬ` |  |  | `DFunLike.coe f` | `Topology.Algebra.ContinuousAffineMap` |
| `⟦ e ⟧ᴬᵉ` |  |  | `DFunLike.coe e` | `Topology.Algebra.ContinuousAffineEquiv` |
| `𝓝< x` |  | 1000 right | `nhdsWithin x (Set.Iio x)` | `Topology.Defs.Filter` |
| `𝓝> x` |  | 1000 right | `nhdsWithin x (Set.Ioi x)` | `Topology.Defs.Filter` |
| `𝓝ˢ s` |  | 1000 right | `nhdsSet s` | `Topology.Defs.Filter` |
| `𝓝≠ x` |  | 1000 right | `nhdsWithin x (Compl.compl (Singleton.singleton x))` | `Topology.Defs.Filter` |
| `𝓝≤ x` |  | 1000 right | `nhdsWithin x (Set.Iic x)` | `Topology.Defs.Filter` |
| `𝓝≥ x` |  | 1000 right | `nhdsWithin x (Set.Ici x)` | `Topology.Defs.Filter` |
| `𝓝 x` |  | 1000 right | `nhds x` | `Topology.Defs.Filter` |
| `𝓝⟨ s ⟩ x` |  |  | `nhdsWithin x s` | `Topology.Defs.Filter` |
| `𝓝⟬ t ⟭ x` |  |  | `nhds t x` | `Topology.Defs.Filter` |
| `𝓤 α` |  | 1000 right | `uniformity α` | `Topology.UniformSpace.Defs` |
| `𝓤⟬ u ⟭` |  |  | `uniformity u` | `Topology.UniformSpace.Defs` |
