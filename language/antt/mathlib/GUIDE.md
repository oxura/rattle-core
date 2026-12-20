# Mathlib in AnTT

This library is Mathlib, with the parts of Lean's core, Batteries and Aesop that it rests on, translated from Lean 4 and checked by AnTT.
Of what Mathlib declares outside its tactics, it lacks deprecated names, 88 of 230,940 theorems, 183 of 39,425 definitions and 715 of 30,403 instances.
`Base`, `Instances`, `Prelude`, `Names`, `Rules`, `SolverAdapter`, `Solve`, `Underlying`, `Link`, `LinkLaws`, `Algebra.Algebra.Complex` and the modules named `…Casts` were added for the port.
[`TRUST.md`](TRUST.md) says what a theorem rests on and where the translation differs from Lean, [`NOTATION.md`](NOTATION.md) has each operator, and [`examples/`](examples/src) has checked files.

## Begin

1. Copy `examples/antt-project.json` and mend its paths. It mounts this library, `coded` and five of AnTT's, and allows `lem`, `ac` and `eps`. Point those five at the `lib` that this library's own `antt-project.json` mounts, not at a copy of it.
2. Write your statements, with each name as `tools/find.py` prints it.
3. Have the header written: `tools/find.py -H FILE all_rings` prints the lines for the names in `FILE` and for the sets named after it, and tells what it can't place and which lines may not mean what they seem to. They go below the file's own `use` and `from` lines. It misses `[]` and `∷` in the patterns of clauses: add `from std.List use [], ◌∷◌` yourself.
4. Name the file in `src/Lib.antt` (`pub mod File`) and run `antt check --allow-holes src/File.antt`; a hole is `?name`. The first run, and one under another step limit, checks all that the file imports; later runs take that from the cache.

| A file under | Modules | First run, 8 threads | Later runs | Cache on disk |
|---|---|---|---|---|
| `all_algebra` (`Start.antt`) | 600 | 25 s, 1 GB | 0.6 s, 0.4 GB | 0.2 GB |
| `all_rings` (`Real.antt`) | 2,900 | 3 minutes, 4 GB | 5 s, 2 GB | 2 GB |
| `real_analysis` (`Analysis.antt`) | 3,500 | 4 minutes, 5 GB | 6 s, 2 GB | 3 GB |
| `all_measure` (`Measure.antt`) | 5,200 | 6 minutes, 7 GB | 10 s, 4 GB | 5 GB |

A later run pays for each module that the header reaches, and more for each that has a member of a set that it names. On the same machine Lean's `import Mathlib` takes 7 s.
An interface, one file with what the library shows, halves the time and the memory of later runs. `antt interface . OUT/mathlib.iantt`, in this folder, with `OUT` a folder outside it, checks the whole library and writes one (4 GB; it takes 22 GB of memory). Mount that file in place of this folder, and `coded/` as `coded`. Then check with `--interfaces`, or copy `mathlib.iantt.record` into an empty folder `DIR` and check with `--recheck-links DIR`. Both trust the file; AnTT's `docs/tooling.md` says how far. `antt fmt` needs the folder.

| Call | What it prints |
|---|---|
| `find.py Finset.card_union_le le_antisymm` | for each name, Lean's or this library's: the name here, its import line and its statement |
| `find.py -p 'card.union'` | the names, Lean's or these, that match |
| `find.py -w ♯ ∪ ≤` | the declarations whose statement has each name or operator |
| `find.py -i Field ℝ`, `find.py -i _ ≃ₗ` | the instances of a class or for a type, and the sets that hold them |
| `find.py -s`, `find.py -s rings` | the sets, or the members of one |
| `find.py -S '(l : List ℕ) → List.reverse l ≡ []'` | a ruleset of the lemmas that Lean marks `simp` and that may fit the statement |

A whole file (`examples/src/Real.antt`):

    from mathlib.Algebra.Arithmetic.NatCast use #◌
    from mathlib.Basic.Real.Basic use ℝ
    from mathlib.Instances.Ring use all_rings
    from mathlib.Prelude.Base use ◌*◌, ◌+◌, ◌-◌, ◌^ₙ◌, ◌≤◌
    from mathlib.SolverAdapter.Calls use by_default, found, linarith, over_field, square, terms, ◌⨾◌

    pub am_gm : (a b : ℝ) → # 2 * a * b ≤ a ^ₙ 2 + b ^ₙ 2
    am_gm a b = linarith (over_field ℝ ⨾ square (a - b)) (reify terms) found tt

`from M use a, b as c` brings in names, `use M as N` a module, and a block `mod Foo where` gathers the names that the file writes as `Foo.bar`.
Import a name from the module that declares it. A module that only passes names on (`Rules` itself, `Names.Foo`, a `Prelude` other than `Prelude.Base`) loads all that it names: `use mathlib.Names.Finset` serves for any `Finset.x`, at 3,800 modules and 5 s a run, where `Data.Finset.Card` has 700 and half a second. `Names` has some 1,200 such modules, one for each `Foo` that several files add to. The one for `Stream'` has no prime: `use mathlib.Names.Stream as Stream'`.
AnTT's `docs/primer.md` teaches the language and tactics.

### Instances

A look-up finds what the header brings in, by name or in a set. One set serves most files; a lower one loads less. The sets hold some 18,000 of some 38,000 instances.

| Set | Module | For |
|---|---|---|
| `all_base`, `all_order` | `Instances.Base`, `Order` | codes of types, logic and lists; those, and orders and lattices |
| `all_algebra` | `Instances.Algebra` | those, and monoids to fields, actions, modules |
| `all_data` | `Instances.Data` | those, and ℕ, ℤ, ℚ, sets, finite sets, functions, pairs, ordered rings, subgroups, linear maps, filters |
| `all_rings` | `Instances.Ring` | those, and algebras, ideals, polynomials, matrices, `ZMod`, intermediate, finite and number fields, graphs, decision procedures, and ℝ and ℂ as fields |
| `all_topology`, `all_analysis`, `all_measure` | `Instances.Topology`, `Analysis`, `Measure` | each on top of the one before; Euclidean spaces and p-adic numbers want the second; integrals, probability and `IsAlgClosed ℂ` the last |
| `real_analysis` | `Instances.RealAnalysis` | the part of `all_measure` for analysis, measure and probability over the number types; it loads less, and its look-ups take a quarter fewer steps |
| `all_categories`, `all_limits` | `Instances.Category`, `Limits` | categories and functors; limits, additive and monoidal categories |
| `all_commutative` | `Instances.Commutative` | `all_rings` and `all_limits`, with commutative algebra, complexes, and `+` and `•` on arrows |

- Where a look-up finds nothing, ask `find.py -i CLASS TYPE` and name the instance on a line of the header, outside any block; `⦃i = _⦄` serves if the goal tells it, and `infer_instance` is the instance as a term. If the refusal says that it can lead back to itself, or `find.py` that it is not marked (some 3,100 of Lean's, as `IsIso (F $₁ f)` and `NeZero 𝟙` at a variable), pass it in `⦃ ⦄`, write `let instance j = … in`, or search for it: `⦃i = search cat_instances⦄`, or a file's ruleset `unmarked`.
- `real_analysis` has the number types, `Fin n`, pairs, functions, matrices, Euclidean and `Lp` spaces, linear and continuous maps, sets, filters, measures and kernels. `↥ (Lp E p μ)` is a module at any `p`, and a normed space where `Fact (𝟙 ≤ᵖ p)` is found: at `𝟙`, `# 2` and `∞`; elsewhere bind it, `⦃h : Fact (𝟙 ≤ᵖ p)⦄`. For polynomials, `ZMod`, subgroups, ideals and manifolds take `all_measure`.
- Classes have no output parameters, so write a type that only an instance would tell, `Ideal.comap {R = R} f I`, `rw (← LinearMap.comp_apply {σ₁₃ = RingHom.id _})`. `∈` and `⟦ ⟧` tell no type either: write `｛ ℕ# 1 ， 2 ｝ᶠ`, `set_of λ (n : ℕ). …`, `volume {α = ℝ}`, `ae {α = α} μ`.
- The sets have the actions between the number types and on measures, but don't restrict scalars in general: write `let instance r : NormedSpace ℝ E = NormedSpace.complex_to_real in`, and at a variable ring `Ring.to_int_algebra R` or `Semiring.to_nat_algebra {R = R}`. From `all_rings` on, `Algebra ℤ K` is found at a variable field that is finite or has `CharZero`, and not at `FractionRing R` or `ResidueField R` over a variable ring. On a localization, `ArithmeticFunction` or `FreeAlgebra` over a number type, and on `RatFunc ℚ`, two actions of ℕ, ℤ or ℚ can fit: multiply by the cast, `ℤ↑ z * a`. ℝ acts on ℂ as on any complex space. A few lemmas have the action of `Complex.algebra` (`Complex.Real-smul`, `Complex.smul-re`) and apply as terms under `unfolding Complex.mul DFunLike.coe`; for `rw` take their primed copies (`Complex.Real-smul'`). For `c : ℝ≥0`, `c • μ` computes to `↑ℝ≥0∞ c • μ`.
- Where Lean derives each of two classes from the other, the sets go one way, and have the other way for the usual types (`Instances.SpecialCases`), as for `PolishSpace` and `IsDedekindDomain`. Pass `is_noetherian_of_is_noetherian_ring_of_finite R M` by hand, and `RingHomInvPair.star_ring_end` except at ℂ, where it is found. `CharZero` of `SplittingField`, `AlgebraicClosure` and `RatFunc` is in no set. `Fact (Nat.Primeᵖ p)` is found for 2 and 3, and from `all_rings` on for 5 and 7.
- Where several instances fit and convert, a look-up takes the first by whole name. The sets are named so that this is the instance that the lemmas use (`Underlying`, `examples/src/Roads.antt`).
- The header chooses what Lean scopes (the norms on matrices, the sets `pointwise` and `finset_pointwise`; not `Classical`, which has a row below), the order and complement of Ω (`proposition_orders`), `Preorder.small_category`, `ProperSpace` or `CompleteSpace` from a finite dimension, and this library's σ-algebras on `Option` and `List` (`measurable_data`). Out of the sets, for a cycle or a clash: `ModuleCat.linear`, `Rep.linear`, `Rep.abelian`, `FundamentalGroupoid.groupoid`, `SingleObj.category`, `category_struct`, `groupoid` and `preadditive`, the categories on `Shrink`, the normed groups, rings and spaces on `ULift`, the rings of `TrivSqZeroExt` (`DualNumber R` has its own), `Nonempty` from `ConnectedSpace`, `NeZero` of a group's exponent (`Monoid.ne_zero_exponent_of_finite`), `IsIntegralClosure R R K`, `Int.units_pow` but at `ZMod 2`, frames and Heyting algebras from a complete linear order such as ℝ≥0∞ (`CompleteLinearOrder.to_completely_distrib_lattice`, `to_biheyting_algebra`), finiteness of a measure from finiteness on compact sets, but for Haar measures, and the order, topology, metric and σ-algebra of `Empty`, which `¬ A` would inherit. `BEq` comes from `DecidableEq` alone; name `List.has_beq` or `Prod.has_beq` for Lean's.
- From `all_data` on the sets decide `∀`, `∃` and equality of functions over the types made of `Fin n`, `Bool` and, from `all_rings` on, `ZMod` at a numeral. For a variable or a type of your own write `let instance l = listed_of_fintype {α = ι} in` (`Instances.Decidable.Listed`). The set `deciding` serves for any `Fintype`, but beside it `≤` on `Finset (α × β)` and the ring of matrices over `m × n` aren't found.
- Where the elements are pairs, options, lists, finite sets or functions, the look-up doesn't decide `a ∈ᵖ s`, `≤ᵖ`, `Disjointᵖ`, `Nodupᵖ` or `Injectiveᵖ`. Pass `search decisions` for the instance: `if◌then◌else◌ (a ∈ᵖ s) ⦃dc = search decisions⦄ x y`, `Finset.filter p ⦃dp = search decisions⦄ s`.
- Only a binder in `⦃ ⦄` is an instance. Under `{m : MeasurableSpace ℝ}` or `(t : TopologicalSpace ℝ)`, `MeasurableSet s` and `IsOpen s` speak of the instance in scope, not of `m` or `t` as in Lean: write `MeasurableSet⟬ m ⟭ s` and `IsOpen⟬ t ⟭ s`. At a type with instances of its own, a binder in `⦃ ⦄` is a second fit: under `⦃s : Semigroup ℝ⦄` and the header that `find.py -H` writes, `x * y` is refused. With a header that lacks the instances from the bound class to its parents, AnTT ignores the binder and says nothing. State such a law for a type variable, or name the instance (`x *⟬ s.to_mul ⟭ y`).
- `WidePushoutShape J` (so `WalkingSpan`), `SingleObj G`, `InducedCategory D f` and `DMatrix m n α` are records with the one field `out`. Match on `record { out = some j }`; the points are `WalkingSpan.left`, `right`, `zero` and `SingleObj.star G`. On full subcategories, `CompHausLike` and a type of your own with an induced category, take the primed names, which speak of that type: `InducedCategory.category'`, `hom_mk'`, `hom_ext'`, `induced_functor'`; so too `FintypeCat.incl-map'` and its kin.
- Some types unfold that Lean's look-ups don't see through (`names/open.tsv`). `*` on `Π₀` is that of `⨁`, `≤` on `α →∙ β` is point by point, and `⌜ Option J ⌝ₛ` is the shape of wide pullbacks. `∈` on `Stream'` is in no set, since it fits every function on ℕ. On `E × F` and `ι → E` two instances of `ChartedSpace` fit: pass `charted_space_self _` for one model on the whole space, and `prod_charted_space` or `pi_charted_space` for `ModelProd` or `ModelPi`.
- Under `unfolding DFunLike.coe`, `IsFiniteMeasure μ` and its kin aren't found: pass the instance.
- With `pointwise` or `finset_pointwise`, `n • s` for `n` in ℕ or ℤ is refused, since it can be the sumset or the dilation; a header that names `smul_set`, `smul_finset` or an action on sets (`mul_action_set`) alone makes it the dilation, so `find.py -H` adds the sumset to it. Lean's, as in `Set.nsmul-univ`, is the sumset: write `n •⟬ Set.has_nsmul ⟭ s` (`Set.has_zsmul` for ℤ), and `n •⟬ Set.smul_set ⟭ s` for the dilation. On finite sets these are `Finset.nsmul`, `zsmul` and `smul_finset`.
- An `unfolding` line that opens a shut type gives it the instances of what it stands for: under `unfolding Matrix`, `*`, `/` and `𝟙` can be those of functions, entry by entry. Leave the type shut, even where AnTT advises the line, and use `⇑`, `⇓` and lemmas: an entry is `⇓ A i j`, one of the inverse is `⇓ (A ⁻¹) i j`, and `Matrix.mul_apply` has the product.

`Instances.antt`, `Scalars.antt` and `Additive.antt` show most of these.

## How to read a statement

    mod _ {ℓ} {α : Type ℓ} ⦃cα : Coded α⦄ ⦃oα : PartialOrder α⦄ {a b : α} where
      pub le_antisymm : a ≤ b → b ≤ a → a ≡ b

- **Blocks.** `mod _ … where` gives its binders to each declaration under it, ahead of its own. Inside the block a sibling is called without them; outside, the explicit ones come first.
- **Types.** `⦃cα : Coded α⦄` is a chosen injection of `α` into the iterative sets, such as each type of Lean has; it is data, not a property. It makes `α` a set, and lets `eps` choose from it.
  `U` is the type of coded types: `⟨ α ⟩ : U`, `A.carrier`, and `let instance c = A.coded in`. A proposition that doesn't name the code holds of any set, by `for_set`, and a structure that takes no code moves along `ua` (`Covers.antt`).
- **Classes** are records, passed in `⦃ ⦄`. A structure is built by `record { … }`, or by `mk` where it has one (some two in three), and an object of a category of structures by `of`: `CommRingCat.of ⟨ R ⟩` (`Additive.antt`).
- **Statements** are plain types: `→ × ↔ ≡ ¬ ∨₁` and `∃ λ x. …`. An iff is a pair, `.0` forward and `.1` back. Some hypotheses stand in a box (below), and so does a proof that `∃` binds: `∃₂ λ (i : ℤ) (_ : i ≭ 𝟘). …`.
  `→` binds more loosely than `↔`, unlike Lean's and unlike `→ᵖ ↔ᵖ`: `A → B ↔ C` is `A → (B ↔ C)`, and `A ↔ B → C` is `(A ↔ B) → C`.
- **Codes.** A proposition as a value is a code `p : Ω`, and `El p` is the type of its proofs. Any two proofs of `El p` are equal by `refl`.
  Codes carry a `ᵖ`: `⊤ᵖ ⊥ᵖ ¬ᵖ ∧ᵖ ∨ᵖ →ᵖ ↔ᵖ ≡ᵖ ≤ᵖ <ᵖ ∈ᵖ ∣ᵖ`, `∀ᵖ λ x. …`, `∃ᵖ λ x. …`. Sets, subtypes, filters, `Fact` and `if` take codes. `encoded P` is the code of a plain `P` that `enc`, `dec` and `Decidable` use. If a premise in `P` is a `×`, `→`, `¬` or `↔`, two instances fit, so write the code by hand. `code_of P` needs no `Coded`. It is the same code only if each premise is an `El p`. At `a ≢ b` or `a ≡ b → …` it is another code, which has no `Decidable` instance; `simp opened` opens it.
- **A predicate** `Foo x` is `El (Fooᵖ x)`, where `Fooᵖ` has Lean's body; so `a ≤ b` is `El (a ≤ᵖ b)`. A class or a structure of proofs is a record.
  `Foo.unfold` leads to that body as a plain statement, one step, and `Foo.fold` leads back: `ContinuousAt.unfold h` is a `Tendsto`. `IsLub`, `BddAbove`, `IsMaxOn`, `IsLocalMax`, `Commute`, `RightInverse`, `MulLeftMono` and their kin go on to the usual form. An argument that an `abbrev` doesn't tell is explicit: `SimpleGraph.IsClique.unfold G h`.
  An inductive predicate is the box of a data type `Fooᴰ`: Lean's constructors build it, `Foo.open h λ d. …` gives a `d` to match on, and `Foo.close` leads back. Some 30 (`GenerateOpen`, `List.Pairwise`) have their induction principle as `unfold` and `fold` instead, on the code's proofs: `List.Pairwise.unfold R l h.out`. Some 100 other predicates, which are fields of records or are defined by cases or on a quotient (`ContDiff`, `Multiset.Nodup`), have Lean's lemmas alone.
  A class that Lean defines by a term is an `abbrev` of another class (`HasPullbacks`, `FiniteDimensional`), or a record with the one field `out`, and `unfold` and `fold` (`MulLeftMono`, `HasProducts`).
- **A law that a record stores** has one prime more on its label than in Lean. It is a code's proof, or a function with a box around an equation, an `∨` or an `∃`:
  `a ≐ b` is `El (a ≡ᵖ b)`, `a ≭ b` the box of `a ≢ b`, and `p ⟺ q` is `El (p ↔ᵖ q)`. The lemma with the plain name has the plain statement. Where a record of proofs has such boxes, `Foo.intro` builds it from plain statements, and `Foo.mk` from the boxed ones.
  A definition that stores an equation takes it in its box too (`pullback-lift h k w`, with `w : h ≫ f ≐ k ≫ g`); `in_eq` puts it in.
- **Arguments.** Lean's `⦃a b⦄` under a predicate are explicit, and so is a category that nothing else tells. In theorems some implicit σ-algebras are instance arguments. Levels come in the order in which the binders name them (`Category {objects, arrows}`), not in Lean's; in `HasLimitsOfSize` and its kin the shape's two stand last, arrows first. `names/levels.tsv` has Lean's order.
- **Defaults.** A default argument of Lean's is explicit (`Integrable f μ`, `e_lp_norm f p μ`), and most calls that lack it are refused. For 31 definitions Lean's name fills in the default, and the general form has a name of its own: `tsum f` is `tsum_along f (SummationFilter.unconditional β)`, `Polynomial.resultant f g` is `resultant_at` at the two degrees, and `List.range' a n` is `range'_by a n 1` (`names/defaults.tsv`; `find.py` shows both). Lemmas speak of the general form, `rw` and `simp` apply them to the short one, and `unfolding` takes the general name. `pdf_wrt`, `convolution_wrt` and `pos_convolution_wrt` have no short form.
  Give the general forms all their arguments. The same goes for `e_lp_norm` and its kin, even if AnTT's error asks only for `{msα = …}`, and for `List.extract`, `Array.extract`, `ByteArray.copy_slice`, `Rat.normalize` and codes such as `Summableᵖ`. With one missing the call is a function, and AnTT may accept it: `tsum_along f ≡ # 2` speaks of every filter.
- **What unfolds.** What Lean marks reducible, most instances, and some 3,000 definitions that statements must see through are `abbrev`. Others open under `unfolding`, or `unfold f in`.
  `norm`, `nnnorm`, `enorm`, `dist`, `nndist`, `edist` and `inner` are shut, as `≤ᵖ` is. A space's formula comes by its lemma (`Real.norm-eq-abs`) or under `unfolding norm`; unfold `norm` together with `nnnorm` or `enorm`, and `dist` with `nndist`. `by_real` reads `‖ ‖` itself and is refused under `unfolding norm`; where a proof needs `∣ ∣`, write `rw Real.norm-eq-abs` before it. `real_simps` has the formulas of `‖ ‖` and `dist` on ℝ, and `real_fun_simps` that of `inner`. In an instance's data, and in the laws that `of_defaults` takes, write `Norm-norm`, `Dist-dist` or their kin, which compute (example `Norms`).
  A type synonym that is shut, and an arrow `X ⟶ Y`, go in and out by `⇑` and `⇓`. `X-cast_Y` and `C.via_X` carry a term or an instance across such a seal.

### Names

Types, classes and predicates are `UpperCamel`, with an acronym as one word (`NnReal`, `Sl`). All else is snake case, also where Lean has a capital (`Real.gamma`, `l_series`). Intervals (`Icc`), single capitals (`X`, `E₄`) and objects used as types (`Spec`, `Lp`) keep it. Spelling is American.
Lean's `Foo.barBaz` is `Foo.bar_baz`. Some 3,000 names are `Foo-bar_baz`: where `bar_baz` is a field of `Foo` (most of them), a name that AnTT derives, a tactic, a part of an operator's name or `Foo` again, where `Foo.bar_baz` is another's, and where `Foo` is a field or a value or has no block. `find.py -H` takes either spelling.
The namespaces that Lean's users open are left out (`CategoryTheory`, `MeasureTheory`, …), and some much-used names stand bare (`Tendsto`, `Injective`), unless the short name is another's.
For a lemma, cut the last part of Lean's name at each `_`:

1. A dash joins two names, and a plain word joins by `_`: `mul-eq-zero`, `add_comm`, `Finset.card-union-le`. Plain are digits, the words of `names/plain.txt` (*of*, *iff*, *left*, *comm*, *banach*), some more where the statement has no such name (`dist_triangle`), and a number type at the end (`Finset.sum-const_nat`).
2. A word that means a type or a predicate is written as that type, with its dash or dot at the head: `isClosed_iff_clusterPt` is `IsClosed.iff_ClusterPt`. In lower case that holds only if the statement or the block has the type; `prime` may be `IsPrime`.
   Relations and operations stay in lower case (*eq*, *le*, *mem*), and a phrase such as `closed_ball` is one word. [`names/README.md`](names/README.md) has the lists.
3. A lemma of one word is snake case: `IsCompact.is_closed`, `IsClosed.icc`. So is the first word of `p_x` where Lean also has `P.x`.
4. An instance is named by its type and class, with `has_` for an operator's class: `Nat.semiring`, `Nat.has_add`.
5. The lemma `f_x` is `f-x`, and the definition `fX` is `f_x`. Where Lean has both `f.x` and `f_x`, the second keeps its `_`. Where two names would still be equal, the later gets a prime, or `_lem` beside a definition.

On a header's line a reserved word is escaped: `«unfold»`, `«coe»`. A name that ends in `⁰` or `ˢ⁰` is the form for Lean's `Sort u` at `Prop`.
A module follows Lean's file of that name, and `mod T where` holds the names that begin with `T`; `Root.x` is an `x` that such a block hides, and `Up.File.x` one that the file itself declares (`Up` is the module above it). Core's lemmas on numbers are in `Algebra.Arithmetic`.

### Notation

| Write | For |
|---|---|
| `𝟘`, `𝟙`, `# 2`, `-# 2`; `ℕ# 2`, `ℝ# 2`, `𝟘ℝ`, `#⟨ R ⟩ 2` | a class's numerals (`#' 2` through `OfNat`); the same with the type told. A bare `2` serves where ℕ is expected |
| `x ^ₙ 2`, `x ^ℤ n`, `x ^ℝ y`, `x ^ n` | powers; a numeral needs the exponent's type |
| `ℕ↑ n`, `ℤ↑ n`, `ℚ↑ q`; `↑ℤ n`, `↑ℝ x`, `↑ℂ x` | casts from ℕ, ℤ, ℚ into a ring or field; from ℕ to ℤ, ℝ≥0 to ℝ, ℝ to ℂ. A point of `Circle` in ℂ is `(Circle.unwrap z).0` |
| `⟦ f ⟧ x`, `Matrix.of· x`, `↥ s`, `⟮ x ， h ⟯` | a bundled map applied, the same where `x` tells its type, a set as a type, a point of a subtype |
| `∑∈ s λ x. …`, `∑ f`, `∑' f`, `♯ s`, `♯ᶜ α` | sums over `s`, over all, infinite; the size of a finite set, the cardinal of a type |
| `set_of p`, `｛ a ， b ｝ˢ`, `｛ a ， b ｝ᶠ`, `f '' s`, `f ⁻¹' s`, `⊤`, `⊥ₒ` | sets, finite sets, images, the ends of an order |
| `∣ x ∣`, `‖ x ‖`, `𝓝 x`, `∀ᶠ l p`, `∫⟨ a ⋯ b ⟩ f`, `∫∂ μ f`, `HasSumᵘ f a`, `𝓕 f` | analysis; `ᵘ` is the unconditional sum; `inner_volume E` is the volume of an inner product space; as an order of `ContDiff`, `↑⊤ ⊤` is Lean's `∞` and `⊤` its `ω` |
| `∫∂ μ X`, `variance X μ`, `cond_exp m μ X`, `⟦ ProbabilityTheory.cond μ t ⟧ s`, `X ⟂ᵢ⟨ μ ⟩ Y`, `⟦ κ ⟧ᵏ a s` | Lean's `μ[X]`, `Var[X; μ]`, `μ[X \| m]`, `μ[s \| t]`, `IndepFun X Y μ`, `κ a s` |
| `M →ₗ⟨ R ⟩ N`, `R [X]`, `𝐗`, `𝐂 a`, `A *ₘ B`, `A ᵀ`, `!⟨ a ， b ⟩` | linear maps, polynomials, matrices, vectors |
| `X ⟶⟨ 𝒞 ⟩ Y`, `𝟙⟨ 𝒞 ⟩ X`, `f ≫ g`, `𝒞 ⥤ 𝒟`, `F $₁ f`, `F ⟹ G`, `(⇓ η).app X`, `F ⊣ G`, `⌜ C ⌝`, `𝒞 ᵒᵖᶜ` | arrows, functors, `F.map f`, transformations, the category on a type, the opposite |
| `Overᶜ 𝒞 X`, `MonoOverᶜ 𝒞 X`, `Sheafᶜ J 𝒜`, `CochainComplexᶜ 𝒞 ℤ`, `𝒞 ˢᵗ` | the category on `Over X` and so on; a category's structure without its laws |
| `a +⟬ i ⟭ b`, `a ≤⟬ i ⟭ b` | an operator at the instance `i` |
| `IsOpen⟬ t ⟭ s`, `MeasurableSet⟬ m ⟭ s`, `‖ x ‖⟬ i ⟭` | a predicate, a type or a function at the instance in the brackets, for those that `NOTATION.md` lists |

- Spaces part all words: `a ⁻¹`, `R [X]`. A call binds tighter than any operator: `f x ⁻¹` is `(f x) ⁻¹`, and `⟦ μ ⟧ s ᶜ` is `(⟦ μ ⟧ s) ᶜ`: write `⟦ μ ⟧ (s ᶜ)`. So too `∫∂ μ X ^ₙ 2` is `(∫∂ μ X) ^ₙ 2`, `Ideal ℤ [X]` is `(Ideal ℤ) [X]`, and `IsNoetherianRing R ᵐᵒᵖ` wraps the statement, not `R`. Put bars inside bars in parentheses: `∣ max (∣ a ∣) b ∣`. A prefix operator takes the whole call behind it, with a postfix sign: `𝓝 f x` is `𝓝 (f x)`, and `⋃ s ᶜ` is `⋃ (s ᶜ)`.
- A `λ` reaches as far right as it can: `∑∈ s λ i. i + 1` sums `i + 1`, where Lean's `∑ i ∈ s, i + 1` adds 1 to the sum.
- `#`, `ℝ#` and their kin take a numeral alone, and `ℕ↑` casts any other term. AnTT doesn't check that: `ℝ# (1 / 2)` is the cast of ℕ's quotient, which is 0. Lean's `(1 / 2 : ℝ)` is `(𝟙 / ℝ# 2)`, with its parentheses: `x ^ℝ 𝟙 / ℝ# 2` is half of `x`.
- `Ω` is the type of propositions; bind a sample space under another name, `{Ω₀ : Type ℓ}`. The sets refuse `MeasurableSpace Ω`: for a predicate write `MeasurableSet (set_of p)` or `Measurable ⦃msβ = Prop-measurable_space⦄ p` (`Programs.antt`), and in a lemma on such a `p` pass that instance as `_`: `Measurable.comp ⦃mγ = _⦄ hp hf`. `Path`, and `Discrete` if you don't import it, are AnTT's own too; Lean's `Path x y` is `Path' x y`.
- `# 0` and `# 1` are casts; lemmas speak of `𝟘` and `𝟙`. The decimal 3.14 is `314 ×10⁻ 2`.
- `# 2 ⁻¹` is `# (2 ⁻¹)`: write `(# 2) ⁻¹`. Write `(-# 2) ^ n` for (−2)ⁿ and `- # 2 ^ n` for −(2ⁿ), which is how Lean reads `-2 ^ n`.
- `A × B × C` is a type of triples. As data it has no code and no instances; as a statement of three or four parts it has `enc`, `dec`, `encoded` and `code_of`. Lean's is `A × (B × C)`. `(i : ι) × β` is the product if `β` doesn't name `i`, with the product's order and topology; Lean's `Σ i, β` is `Sigma λ i. β`.
- Arrows and equivalences between types (`→ₗ⟨ R ⟩`, `→+*`, `↪`, `≃`, `≃ₗ⟨ R ⟩`, …) bind more loosely than `×` and `⊎`, as in Lean: `ℂ ≃ₗ⟨ ℝ ⟩ ℝ × ℝ` has the pair on its right. Those with `→` nest to the right, but for `→+*o` and `→ᵈ`. These two and those with `≃` or `↪` need parentheses beside another arrow, and all do beside `↔`.
  In a statement, put such an arrow, `×ₗ` or `⊕ₗ` in parentheses beside `¬`, `∨₁`, `≡`, `≢` and a `×` that means "and": `¬ A ↪ B` is `(¬ A) ↪ B`, `P × A ↪ B` is `(P × A) ↪ B`, and `A ≡ B →₀ C` is `(A ≡ B) →₀ C`. AnTT accepts these if the arrow asks nothing of that side (`↪`, `≃`, `≃∙`, `→∙`, `→ᵤ`, the left of `→₀`). For orders and spaces it accepts `A ≃ₜ B × n ≤ m`, whose right side is a subtype of `B`.
  Some readings aren't Lean's. The plain `→` is looser still: `A ↪ B → C` is `(A ↪ B) → C`, where Lean has `A ↪ (B → C)`; so too behind `else` and most of these arrows, so write `M ≃ₗ⟨ R ⟩ (ι → R)`. `⟶` and `≅` bind tighter: `X ⟶ Y × A` is `(X ⟶ Y) × A`, and `X ⟶ Y ↪ A` is `(X ⟶ Y) ↪ A`. `A × B ≃ₗ⟨ R ⟩ C` is `(A × B) ≃ₗ⟨ R ⟩ C`, where Lean has `A × (B ≃ₗ[R] C)`; so too for `≃ₛₗ`, `≃ₐ`, `≃ₗ⁅⁆`, `≃ₐc`, `≃ₗc`, `≃A`, `≃L`, `≃SL`, `→C₀` and `→C_c`.
- The comma, parentheses and braces of `（ a ， b ）` and `｛ a ， b ｝ˢ` are wide (U+FF0C, U+FF08, U+FF09, U+FF5B, U+FF5D). A numeral in plain braces is a universe level, not a set: AnTT accepts `Nat.card {0} ≡ 𝟙`, which is about the function `Nat.card`. For the set write `Nat.card (↥ ｛ ℕ# 0 ｝ˢ) ≡ 1`. `(a, b)` is the pair where its type is known, and `（ a ， b ）` where it has to be inferred. `（ a ， b ， c ）` is Lean's `(a, b, c)`. They take up to six entries. Past that, nest the pairs, and put `insert a` before a set and `a ::ᵥ` before a vector; a vector nested in `!⟨ ⟩` is one entry. A `λ`, `let`, `do` or `unfold … in` in these brackets needs parentheses, and so does such a bracket before `.0`, or as an argument of `elim`, `coe` or one of AnTT's own tactics (`rw`, `simp`, `search`, `grind`, …): `(（ a ， b ）).0`.
- `⊆`, `⊂`, `⊇` and `⊃` mean what they do in Lean: `≤` and `<` on sets, finite sets, `ZfSet`, `PSet` and `Class`, and the inclusion of elements on multisets (`⊆ₗ`, `⊂ₗ`) and lists (`⊆ₗ` alone). On other ordered types they are refused (no instance of `SubsetSign`). On subgroups, ideals and their kin write `≤`. On filters, topologies, uniform spaces and upper sets `≤` reverses inclusion, as in Lean: to say that each member of `F` is in `G`, write `G ≤ F`. For `PSet` and `Class` name the instance (`PSet-has_subset_sign`). As an argument whose type isn't known yet, write the order's sign: `trans {r = ◌≤ᵖ◌} h k`.

## How to prove

A row has Lean's tactic or the job, the call, and files of `examples/src`. `t` proves what is left.

### Logic, sets and cases

| For | Write | File |
|---|---|---|
| rcases, by_cases, by_contra | `obtain h λ x hx. …` (`obtain₂` at `∃₂`), `or_elim h f g`, `by_em P f g`, `suppose_not λ n. …` | `Logic`, `Structures` |
| choose | `obtain (Classical.axiom_of_choice' h) λ f hf. …` | `Logic` |
| use, left, right | `∣ (x, h) ∣₁`, in parentheses as an argument; `or_inl h`, `or_inr h` | `Logic` |
| out of a code, into a code | one step: `h ⬝ x`, `out_and`, `out_or`, `out_iff`, `out_ex`, `out_eq`, `out_ne`, `out_not`, and `in_all`, `in_and`, `in_left`, `in_ex`, `in_eq`, `in_ne`, …; all steps, if the plain statement is known: `dec e`, `enc h`, or `simp encode t` where a premise is a `×`, `→`, `¬` or `↔` | `Logic` |
| open a predicate, `∈`, `∣`, `⊆` on sets | `Injective.unfold h`, `Injective.fold`, or `unfold Fooᵖ in h`, `open` and `close` if it is inductive; `simp opened at h`, `simp opened t`; `in_set`, `out_set`, `in_subset`, `out_subset`, on finite sets `in_subsetᶠ`, `out_subsetᶠ` | `Predicates`, `Logic`, `Orders` |
| tauto, aesop, `ext; simp; tauto` | `simp unpacked (grind logic_rules)`, with `all_arith` for numbers. Leave the facts in the goal, or list `simp unpacked at h`. If `simp` finds nothing, leave it out | `Orders` |
| the same, with a fact `h : (x : α) → P x` that no term in sight fits, as `Surjective f` | list it applied to the point that the proof needs, `simp unpacked λ h b. grind (logic_rules, h b)`; `grind_qf` takes it at the goal's own variables, so try `first_of (grind logic_rules, grind_qf)` | `Orders` |
| classical, `open Classical` | `ifᶜ p then a else b`; `⦃dp = classical_pred⦄`; `let instance d : Decidable p = classical in`, or `: DecidableEq α = classical_eq`. These aren't marked, so naming them in the header does nothing. `let instance d = Classical.prop_decidable in` clashes with each decision that the sets have | `Logic` |
| push_neg, contrapose | `simp push_neg t`, `simp push_neg at h`, `contrapose (simp push_neg t)` | `Orders` |
| order | `by_order₀ (in_lattice a) (reify points) tt` at `≤` or `<`, and under `simp encode` at `≡` or `→`; `in_linear`, `in_partial`; with facts `by_order (in_lattice a) (h & enc e) (reify points) tt`, where `e` is an equation | `Solvers` |
| decide | `by_decide (unfold computes in refl)` on small numbers; `by_decide refl` only if the test opens no definition (else it is stuck, though the refusal says "false"); `⦃d = search decisions⦄` where the look-up finds no decision, or two; `by_prime refl` | `Decide` |
| induction | clauses on `zero` and `suc n`; `Finset.induction base step` at a goal that still binds the variable; `by_induction₃ Int.induction_on …`; or write the motive. A principle that wants a code for its motive takes `⦃c_motive = λ _. of_prop Mere-prop⦄` | `Induction` |
| fin_cases, interval_cases, mod_cases, wlog | `fin_cases (a, (b, c))`, `interval_cases`, `cases_below`, `cases_up_to`, `wlog_le symm h`, at a goal that still binds the variable; `mod_cases n k` at any goal | `Induction` |
| filter_upwards | `filter_upwards （ h ， k ） λ x a b. …` at `∀ᶠ` and `∀ᵐ`; `filter_upwards_eq`, `_le`, `_mem` at `=ᶠ`, `≤ᶠ`, `s ∈ l`; an equation comes in its box; `self_mem` is `x ∈ s` at `𝓝⟨ s ⟩ a` | `Measure` |
| solve_by_elim, cc, split_ifs | `search (a, b)`, `grind (a, b)`, `grind if_cases` | `Rewrite` |

### Rewriting

| For | Write | File |
|---|---|---|
| rw, simp only, simpa | `rw (a, ← b) t`, `rw a at h`, `simp (a, b) t`, `simp L (simp L at h)`. `rw` takes no iff; `simp` does | `Rewrite`, `Algebra` |
| simp, by area | `simp (X_simps, closing) tt`, also at an `↔`; at an equation whose sides come to one term `simp X_simps` mostly serves alone. X is `logic`, `set`, `finset`, `list`, `order`, `algebra`, `ring`, `hom`, `nat`, `int`, `real`, `real_fun`, `complex`, `nn_real`, `enn_real`, `polynomial`, `finrank`, `equiv`, `graph`, `cardinal`, `topology`, `measure`, `cat`, `monoidal` or `concrete` | `Simp`, `Algebra`, `Rewrite`, `Counting`, `Probability`, `Categories` |
| simp, anywhere | paste what `find.py -S` prints, and write `simp (fitting, closing) tt`; ask again for what is left | `Simp` |
| entries of vectors and matrices, small sums | `simp vector_entries t`, `simp matrix_entries t`; at an equation of matrices under `Matrix.ext` | `Matrices` |
| simp inside a code (`set_of`, `filter`, `if`) | `simp (eqv foo, logicᵖ)`, where `eqv foo` or a twin `fooᵖ` is the equation of codes; `of_true` turns a goal into one. Under `filter`, `if` and `decide` list `classically` too, which puts the classical decision in; `simp classically at h` does so in a fact | `Logic` |
| `rw` finds no occurrence, or leaves an argument open | tell the lemma its type or its arguments, `rw (mul-zero {M₀ = ℝ})`, `rw (LinearMap.comp_apply f g x)`; or state the step, `let e : a ≡ b = lemma in rw e t`; or chain, `e ∙ ap (λ x. …) e'` | `Analysis`, `Rewrite`, `Algebra` |
| the same under `∑`, `∫` or `deriv` | give the scalar and the function, `rw (integral-smul c f)`. Where `simp` has more to rewrite, take `integral-const-mul_real` and its kin | `Scalars`, `Measure` |
| a term that holds a proof | `rw (any_proof f e)` where the goal has another proof than `e`; `ap_proof f e h` where the proof speaks of what moves; under `↥` write the step, `ap (λ S. finrank K (↥ S)) e` | `Rewrite` |
| grw, rel | `grw (h, grw_rules) t` by `≤`, `<` or `⊆` on sets; `ring_grw`, `real_grw`, `measure_grw` go further; `dvd_rules`, `mod_rules` for `∣` and congruences. An entry moves one place | `Rewrite`, `NumberTheory`, `Analysis`, `Measure` |
| push_cast, norm_cast, zify | `marked (simp push_cast t)`, `simp push_cast at (marking h)`; the same with `norm_cast`, with `real_push_cast` and `real_norm_cast` under `exp`, √, norms and limits, and with `zify`, `qify`, `rify`. `simp rc_like_casts at h` after a lemma on `RcLike` | `Arithmetic`, `Casts`, `Structures` |
| ext on arrows | `types_ext`, `ModuleCat.hom_ext (LinearMap.ext …)`. The carrier of `ModuleCat.of R M` is shut: prove the fact on `M`, then `unfold ModuleCat-carrier in h` | `Categories`, `Additive` |

### Arithmetic and algebra

Most of these calls read the goal by `reify`, and want `by_default` in the header (`SolverAdapter.Calls` passes it on). If one is refused, or its message lists an operation among the atoms (ℕ, ℚ, pairs, functions, subrings, units), write `simp as_written (reify terms)` for `reify terms`, and so for `vectors`, `words` and `points`.

| For | Write | File |
|---|---|---|
| linarith, nlinarith, field_simp, norm_num on ℝ, ℂ, ℕ, ℤ, ℚ, ℝ≥0, with logic, `∣ ∣`, `if`, casts, √, `exp`, `sin` | `by_real （ h ， k ） (simp natively (reify reals)) tt`, with `tt` for no fact; hints are `square x` and `h ✕ k`. The head of `src/SolverAdapter/ByReal.antt` says what it reads | `ByReal` |
| the same on ℝ≥0∞ | `by_enn_real （ h ， k ） (reify extended) (by_real tt (reify reals) tt)`; list what shows an atom finite | `Measure` |
| the same in a variable ordered field | `by_ordered (over_field K ⨾ h ⨾ k) (simp natively (reify ordered_terms)) tt`; in an ordered ring `linarith (over_ring R ⨾ h) (reify terms) found tt`, `nlinarith` | `ByReal`, `Solvers`, `Real` |
| omega | `omega all_arith`, `omega (all_arith, h)` on ℕ, ℤ and `Fin n`; at `∨₁` in the goal `simp as_premises (omega all_arith)`, in a fact `omega (all_arith, simp as_cases at h)`; `grind all_arith` at `∨₁`, `→` or `if`, which uses more steps | `Arithmetic`, `NewData` |
| ring | `by_ring (reify terms) tt`; `by_semiring` with no `-`, `by_field` where it divides (`by_field'` with no `CharZero`); `by_ring_over Polynomial.C (reify words) tt` computes with the constants of a map | `Solvers`, `Structures` |
| abel, module, group | `by_abel (reify vectors) tt`, `by_module R`, `by_vectors K` where the scalars divide, `by_group` | `Solvers`, `Structures`, `Derivatives` |
| noncomm_ring | `by_noncomm_ring (reify words) tt`; with scalars `by_algebra R` | `Structures` |
| field_simp in any field | `field_simp (in_field K ⨾ h ⨾ e) (reify terms) found tt`; `in_field' K` with no `CharZero` | `Solvers` |
| linear_combination, reduce_mod_char | `ring_using (in_ring R ⨾ h ⨾ k) (reify terms) found tt` finds the factors; `in_char R p` in characteristic p; in a module or with no commuting `by_combination (b *ᵉ h ᵉ* a) t`, with `+ᵉ`, `-ᵉ`, `•ᵉ` | `Solvers`, `Structures` |
| norm_num on numerals | `by_numbers (over_field K) (reify terms) tt`, after `simp (decimal-div K)` at a decimal; on ℕ `simp nat_eval`, or `refl` for `* / %`; on ℤ `refl` under `unfolding Int.computes` | `Solvers`, `Arithmetic` |
| compute_degree, monicity | `has_nat_degree (search degree_rules) refl h`, where `h` says that the top coefficient is not 𝟘; `nat_degree_at_most`, `monic_by`, … | `Structures` |

### Search by the shape of a term

`search SET` takes the hypotheses too. Add `depth 8` or more for a deep term. Bind another fact by `let`, or list it as `given h`. In the first three rows each set contains the ones before it. A function that your own file defines is shut: write `unfolding f` under the theorem's signature, or mark `f` as `abbrev`.
A function needs no `λ` (`Real.sin`, `dist x`, `(c *◌)`); if one is refused, write `λ y. f y`.

| For | Write | File |
|---|---|---|
| positivity, also `t ≢ 𝟘` | `search positivity` on ℕ, ℤ, ℚ, ℝ and ordered rings; `real_positivity` for ℝ≥0, ℂ, norms and ℝ's functions; `measure_positivity`. For `t ≢ 𝟘` at a sum or a product in a variable ring write `ne_of_gt (search positivity)` | `Rewrite`, `Analysis`, `Measure` |
| finiteness, `t ≢ ∞`, `t < ∞` | `search real_finiteness`, `measure_finiteness` | `Analysis`, `Measure` |
| gcongr, bound | `search gcongr_rules`, `ring_gcongr`, `real_gcongr` (also closures, balls, `𝓝⟨ ⟩`), `measure_gcongr`; list `Monotone.imp hf` for a function of your own | `Rewrite`, `Analysis`, `Measure` |
| continuity, fun_prop | `search continuity`; `search differentiability`, also for `ContDiff` and `AnalyticAt`, over any normed field. List `cont_after hf` in a deep term, `near_after₂ hf` for `f x y`, and `computed_continuity` after a `rw`. `fun_prop` joins these, measurability and integrability, for small terms | `Topology`, `Analysis`, `Measure` |
| uniform continuity, Lipschitz | `search lipschitz_rules`; `lipschitz_by (search lipschitz_rules) t`, where `t` bounds the constant found; `lipschitz_after h` | `Lipschitz` |
| limits | `search convergence`; `converges_to TERM (search convergence) t` to compute the limit; `limit_after hf` | `Analysis` |
| series | `search summability`; for a comparison `Summable.of_nonneg_of_le h k (search summability)` | `Analysis` |
| derivatives | `has_deriv (search derivatives) t`, within a set `has_deriv_within …`, over a normed field; list `deriv_after h` for a function of your own, `deriv_along h` for one on ℂ along a curve, `primitives` for `∫⟨ c ⋯ x ⟩ g` (also beside `continuity`) | `Analysis`, `Derivatives` |
| measurability | `search measurability`; beside it `computed_measurability` after a `rw`, `kernel_measurability` for kernels, `cond_exp` and Lp; `out_sigma_le hm hs` for Lean's `hm s hs` | `Measure`, `Probability` |
| the same for programs | `search measurable_programs`, with `measurable_data` in the header: tests, `Option`, `List`, integrals with a parameter | `Programs` |
| integrability | `search integrability` for `Integrable`, `IntegrableOn`, `IntervalIntegrable`, `MemLp`; list `cont_after hf` under an `f` of your own, `integrable_of_abs-le h` for a bounded one | `Measure` |
| from the parts: `t ∈` a subgroup, ideal, span or closure; `a ∣ t`; `t ≢ 𝟘` in any ring; `IsUnit`, `Commute`, `IsIntegral`, `IsCoprime`, `Even` and their kin | `search closure_rules`; add `real_positivity` for a sum that is not 𝟘 | `Structures` |
| a set is open, closed, compact, bounded, connected, dense, a neighborhood; finite, countable | `search topology_rules`; `search finite_rules` | `Spaces`, `Counting` |
| convexity of a set or a function | `search convexity`; `convex_after hg` | `Spaces` |

### New structures

| For | Write | File |
|---|---|---|
| a record | `hlevel codes` for its code (list `Real.coded`; `data_codes` for ℤ and ℚ), `in_eq` for its laws, `of_defaults` for Lean's defaults; `AlgebraLaws.of c d` for an algebra | `NewRecord`, `Spaces`, `Programs` |
| a data type | `hlevel data_codes`; if it recurs, `coded_by_shape` over a `Shape` | `NewData` |
| an inductive predicate | a `data` family `P`; its code is `⟪ P x ⟫`, `prf` goes in, `Prf.trunc` out | `NewData` |
| a quotient | `Quotient s` of a `Setoid` record; `Quotient.lift ⦃s = s⦄`, `ind`, `sound`; `a ≈ b` is a record, opened by `h.out`. A line `unfolding f Quotient.mk` opens `Quotient` too, and `ind` is refused under it: write `Quotient.ind λ a. unfold f Quotient.mk in t`, or a lemma on `f (Quotient.mk s a)` | `NewData` |
| a subgroup, ideal, homomorphism, equivalence | `new_subgroup (λ x. P x) one mul inv`, `new_ideal`, `new_ring_hom f …`, `new_equiv`, with plain laws; `simp built` under `unfolding` | `Structures` |

### What tactics see

- Tactics search what a goal computes to, which AnTT shows beside it. On most types an operation computes to a name of its own, which stays shut: `x + y` is `Cut.add x y` on ℝ, `Nat.add x y` on ℕ and `EnnReal.add x y` on ℝ≥0∞, and `s ∪ t` is `Finset.union s t`. A name that the header lacks prints without its block, as `add x y`. On pairs, functions and subtypes (`↥ S`) it computes on, so `a + b` may not stand in what `rw` searches. In a ring `a • b` computes to `a * b`: leave `smul-eq-mul` out.
- Tactics tell two instances apart by their proofs, and terms don't: where `rw` misses a lemma that fits, apply it as a term.
- `simp` pays for each entry and for what the goal unfolds to, so take one large set a call. A law for any type is looked up at each type that the goal shows: where that uses up the steps or the law doesn't fire, write `add-zero {M = ℝ}`, `abs-mul {α = ℝ} _ _` or, under `¬`, `not-le {a = x}`. If a large set misses a law that it holds and says that nothing supplies an instance, call that law alone, or list it with the instance, `(law ⦃dι = dι⦄, SET)`. Keep the list that `antt info FILE:LINE:COL` prints at the word `simp`.
- `algebra_simps` lacks `mul-eq-zero` and the other laws that leave an `∨₁`: list them. As in Lean, it lacks `mul_assoc`, `add_assoc` and `mul-smul`: list them too. It and `finset_simps` have `nsmul-eq-mul` only for rings, ℝ≥0 and ℚ≥0 (where it misses on ℂ, write `rw nsmul-eq-mul` first). It can run out of steps where the operations compute to large terms (`R ⧸ I`, `PowerSeries R`, `FractionRing R`, matrices), and it and `finset_simps` can go on forever at `# 2 * a` on pairs and functions over ℤ or ℚ. There take `by_ring`, or `ring_simps`, the 44 laws of rings that are used most. In `AdjoinRoot p` and in a subring state the step over a variable ring, and apply that. Under a map take `hom_simps`, and at a bilinear map list `LinearMap.map-add₂` and its kin. Each file ends in sets of what Lean marks there (`simps`, `gcongr`, …). `simps` leaves out some 10,000 lemmas whose left side computes to the right.
- On ℕ, `n + 1` is `suc n`, and tactics break off at a numeral above some 200,000 on the right of `+`: give the term. `n * 0`, `n - 0` and `n ^ 0` don't compute.
- `volume` on ℝ is `Real.lebesgue`; `Real.volume-eq-inner_volume` leads to `inner_volume ℝ`.

`src/SolverAdapter.antt` says which module has each solver, step and set for `search`.

## Base

`Prelude.Base` passes on most of `Base`, but not `Covers` or `Choice`. `Base` has Ω, `El` and the codes (`Prop`, `Logic`), the classes behind the operators (`Notation`), the steps above (`Steps`, `Plain`, `Encode`), coded types, `U` and `eps` (`Codes`, `Covers`, `Choice`), Lean's recursors and quotients (`Primitives`, `Quot`), and Lean's names for the types of AnTT's own libraries (`Data`, `Nat`, `Int`, `Rat`, `Real`, `Std.*`). `Base.Prop`, `Base.Sets` and `eps` are those of the small library `coded`, in `coded/`; messages print its name, as in `coded.Choice.eps`. `Prelude.Base` passes a name `T.x` on as `T-x`. `Exact.*` is mostly for generated proof terms.
`Link` proves that Mathlib's ℝ, its functions and its analysis are those of AnTT's `reals`, and that what both libraries define agrees; `examples/src/Link.antt` carries a theorem across.

## From Rattle

A crate's specs and proofs can import this library. Rattle's rules have no target for it, so add one package, in `rattle/`:

```sh
mkdir -p mathlib/solver mathlib/coded
ln -s ../../antt/mathlib/{src,antt-project.json} mathlib
ln -s ../../../antt/lib/solver/{src,antt-project.json} mathlib/solver
ln -s ../../../antt/mathlib/coded/{src,antt-project.json} mathlib/coded
```

```python
# mathlib/solver/BUILD.bazel
load("//bazel:antt.bzl", "antt_library")

antt_library(name = "solver", folder = "antt/lib/solver")

# mathlib/coded/BUILD.bazel
load("//bazel:antt.bzl", "antt_library")

antt_library(name = "coded", axioms = ["coded.Choice.eps"], folder = "antt/mathlib/coded")

# mathlib/BUILD.bazel
load("//bazel:antt.bzl", "antt_library")
load("//bazel:proofs.bzl", "rattle_logic")

antt_library(
    name = "mathlib",
    axioms = ["coded.Choice.eps"],
    folder = "antt/mathlib",
    jobs = 8,
    deps = ["//mathlib/coded", "//antt:reals_classical", "//mathlib/solver"],
)

rattle_logic(
    name = "logic",
    axioms = ["Prim.Axiom.ac", "Prim.Axiom.lem", "coded.Choice.eps"],
    libraries = {
        "//antt:reals_classical": "reals_classical",
        "//mathlib/solver": "solver",
        "//mathlib/coded": "coded",
        ":mathlib": "mathlib",
    },
    visibility = ["//visibility:public"],
)
```

The crate names that logic and the axioms that its proofs use, which its verdict then lists: `rattle_binary(name = "x", axioms = ["Prim.Axiom.lem", "coded.Choice.eps"], logic = "//mathlib:logic")`.
The logic's step checks the whole library, once for each build of the compiler: some 3,300 CPU seconds (5 to 8 minutes on 8 CPUs or more), 13 GB of memory and 5 GB of disk. Bazel reserves only 3 GB for it, so with under 32 GB build `//mathlib:logic` first, alone. After that, an edit of a crate proved by Bertrand's postulate takes 15 seconds and 2 GB.
A library of your own goes in a `rattle_logic` with `base = "//mathlib:logic"` and the same axioms. Each edit of it takes 2 minutes and 9 GB, and each such logic 5 GB more of disk.
To pay less, copy only the modules that your files need: `python3 ../antt/mathlib/tools/reach.py mathlib x` replaces `mathlib/src` with a copy of those that the folder `x` imports, directly or not. It follows paths that begin `mathlib.`, so write the whole path on each import line. Name every folder that imports the library, but not `.`. For Bertrand's postulate that is a quarter of the modules: the logic's step takes 2 minutes and 4 GB, and an edit of your library 40 seconds and 3 GB. Run it again when your imports or this library change; the logic's step then runs again. Don't commit the copy. To go back: `rm -r mathlib/src && ln -s ../../antt/mathlib/src mathlib`.
No crate needs the target `//mathlib:mathlib`, which checks the library once more, in some 11 minutes and 11 GB.

Licenses: [`NOTICE.md`](NOTICE.md).
