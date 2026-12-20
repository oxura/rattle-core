# Lean's names

- `Algebra.tsv`, `Order.tsv` and so on: one table for each area. A line `# M` names the module `mathlib.M` of the rows below it. A row has Lean's name, the name here, the name in that module if it is another, and the translator's name if it is another. A row with no Lean name is notation, or was made by the translation.
- `aliases.tsv`: Lean's deprecated names, aliases and exported names that have no declaration of their own here, with what they stand for.
- `fields.tsv`: the label for each field of a structure, and each constructor. A structure is built by `record { … }`.
- `instances.tsv`: each instance, but those of `Underlying` and of the class `Along`, with the type that it gives; a remark tells Lean's that can't be marked here and those that are scoped or local in Lean.
- `added.tsv`: in the form of the area tables, what was written by hand after the translation. The translator doesn't read it, so `held` compares no row of it, with a Lean name or not.
- `notation.tsv`: the Lean term for which each operator stands; on lists and multisets `⊆` and `⊇` stand for `HasSubset.Subset`, and on multisets `⊂` and `⊃` for `HasSSubset.SSubset`.
- `defaults.tsv`: each name that fills in Lean's default arguments, with the arguments that it still takes, the name of the general form and the term for which it stands. The area tables have the general form, and `added.tsv` the short one.
- `levels.tsv`: the order of the level parameters, where it isn't Lean's.
- `open.tsv`: the types that unfold here, so that look-ups see through them, and that Lean's look-ups keep shut.
- `Unwritten.tsv`, `casts.tsv`, `labels.tsv`, `noinst.tsv`, `spelling.tsv`, `unfold.tsv`: for the translator, in its own spelling, when it writes a client of the library. The second column of `unfold.tsv` has the library's paths.

## Names from AnTT's own libraries

What `mathlib.Base` passes on:

| Lean | here | module |
|---|---|---|
| `Bool.false` | `false` | `mathlib.Base.Data` |
| `Bool.true` | `true` | `mathlib.Base.Data` |
| `Empty` | `Empty` | `mathlib.Base.Std.Types` |
| `Eq.to_iff` | `Iff.of_eq` | `mathlib.Base.Exact.Aliases.Iff` |
| `Equiv` | `Equiv` | `mathlib.Base.Std.Equivs` |
| `Fin` | `Fin` | `mathlib.Base.Std.Fins` |
| `Iff.of_eq` | `Iff.of_eq` | `mathlib.Base.Exact.Aliases.Iff` |
| `Int.add` | `Int.add` | `mathlib.Base.Int.Int` |
| `Int.beq'` | `Int.beq'` | `mathlib.Base.Int.Int` |
| `Int.ble'` | `Int.ble'` | `mathlib.Base.Int.Int` |
| `Int.blt'` | `Int.blt'` | `mathlib.Base.Int.Int` |
| `Int.ediv` | `Int.ediv` | `mathlib.Base.Int.Int` |
| `Int.emod` | `Int.emod` | `mathlib.Base.Int.Int` |
| `Int.mul_emod_right` | `Int.mul-emod_right` | `mathlib.Base.Int.Laws.Int` |
| `Int.mul` | `Int.mul` | `mathlib.Base.Int.Int` |
| `Int.natAbs` | `Int.nat_abs` | `mathlib.Base.Int.Int` |
| `Int.negOfNat` | `Int.neg_of_nat` | `mathlib.Base.Int.Int` |
| `Int.negSucc` | `Int.neg_succ` | `mathlib.Base.Int.Int` |
| `Int.neg` | `Int.neg` | `mathlib.Base.Int.Int` |
| `Int.ofNat` | `Int.of_nat` | `mathlib.Base.Int.Int` |
| `Int.pow` | `Int.pow` | `mathlib.Base.Int.Int` |
| `Int.sign` | `Int.sign` | `mathlib.Base.Int.Int` |
| `Int.subNatNat` | `Int.sub_nat_nat` | `mathlib.Base.Int.Int` |
| `Int.toNat` | `Int.to_nat` | `mathlib.Base.Int.Int` |
| `List.cons` | `List.cons` | `mathlib.Base.Std.Types.List` |
| `List.nil` | `List.nil` | `mathlib.Base.Std.Types.List` |
| `List` | `List` | `mathlib.Base.Std.Types` |
| `MProd` | `MProd` | `mathlib.Base.Std.Pairs` |
| `Nat.succ` | `suc` | `mathlib.Base.Data` |
| `Nat.zero` | `zero` | `mathlib.Base.Data` |
| `OfNat.ofNat` | `OfNat-of_nat` | `mathlib.Base.Notation` |
| `Option.none` | `none` | `mathlib.Base.Std.Types` |
| `Option.some` | `some` | `mathlib.Base.Std.Types` |
| `Option` | `Option` | `mathlib.Base.Std.Types` |
| `Ordering.eq` | `Ordering.eq` | `mathlib.Base.Std.Types.Ordering` |
| `Ordering.gt` | `Ordering.gt` | `mathlib.Base.Std.Types.Ordering` |
| `Ordering.lt` | `Ordering.lt` | `mathlib.Base.Std.Types.Ordering` |
| `Ordering` | `Ordering` | `mathlib.Base.Std.Types` |
| `PEmpty` | `PEmpty` | `mathlib.Base.Std.Types` |
| `PLift` | `PLift` | `mathlib.Base.Std.Lifts` |
| `PProd` | `PProd` | `mathlib.Base.Std.Pairs` |
| `PSigma` | `PSigma` | `mathlib.Base.Std.Pairs` |
| `PSum.inl` | `PSum.inl` | `mathlib.Base.Std.Types.PSum` |
| `PSum.inr` | `PSum.inr` | `mathlib.Base.Std.Types.PSum` |
| `PSum` | `PSum` | `mathlib.Base.Std.Types` |
| `PUnit` | `PUnit` | `mathlib.Base.Std.Types` |
| `Subtype` | `Subtype` | `mathlib.Base.Std.Subtype` |
| `Sum.inl` | `Sum.inl` | `mathlib.Base.Std.Types.Sum` |
| `Sum.inr` | `Sum.inr` | `mathlib.Base.Std.Types.Sum` |
| `Sum` | `Sum` | `mathlib.Base.Std.Types` |
| `ULift` | `ULift` | `mathlib.Base.Std.Lifts` |
| `congrArg` | `congr_arg` | `mathlib.Base.Exact.Aliases` |
| `congrArg₂` | `congr_arg₂` | `mathlib.Base.Lemmas` |
| `congrFun` | `congr_fun` | `mathlib.Base.Exact.Aliases` |
| `eq_false` | `eq-false` | `mathlib.Base.Lemmas` |
| `le_of_eq_of_le` | `le_of_eq_of_le` | `mathlib.Base.Lemmas` |
| `le_of_le_of_eq` | `le_of_le_of_eq` | `mathlib.Base.Lemmas` |
| `lt_of_eq_of_lt` | `lt_of_eq_of_lt` | `mathlib.Base.Lemmas` |
| `lt_of_lt_of_eq` | `lt_of_lt_of_eq` | `mathlib.Base.Lemmas` |

## Words in a lemma's name

`GUIDE.md` has the rules. `plain.txt` has the words that hang on by `_`.

Words that aren't written as the type or class of that name: `eq` `ne` `le` `lt` `ge` `gt` `heq` `beq` `mem` `subset` `ssubset` `superset` `sublist` `perm` `subperm` `prefix` `suffix` `infix` `dvd` `pos` `neg` `not` `and` `or` `xor` `true` `false` `zero` `one` `add` `mul` `sub` `div` `mod` `inv` `pow` `smul` `vadd` `vsub` `nsmul` `zsmul` `npow` `zpow` `min` `max` `sup` `inf` `top` `bot` `sdiff` `himp` `hnot` `compl` `union` `inter` `insert` `singleton` `append` `prod` `sum` `pi` `sigma` `fun` `equiv` `iso` `quot` `quotient` `coe` `id` `comp` `map` `hom` `norm` `nnnorm` `enorm` `dist` `nndist` `edist` `inner` `star` `bracket` `measure` `natCast` `intCast` `ratCast` `nnratCast` `ofNat` `ofScientific`.

Words that are plain unless the statement or the lemma's block has a name with that word: `absorbing` `all` `approx` `bound` `bounded` `bounds` `braided` `cauchy` `cells` `central` `class` `closed` `cod` `cofan` `cofiltered` `col` `combo` `complete` `component` `components` `cong` `conjugate` `cont` `convergent` `cover` `covering` `cycle` `cycles` `decay` `dense` `diagram` `difference` `dimension` `discrete` `dom` `double` `elem` `entry` `euler` `exact` `expansion` `extension` `factor` `faithful` `fiber` `fibers` `fixed` `function` `holder` `indep` `index` `indiscrete` `interval` `line` `linear` `localized` `loop` `lower` `mean` `metric` `model` `modulus` `monoidal` `monotone` `multiple` `part` `partition` `point` `positive` `process` `ratio` `reflect` `relation` `remainder` `rep` `residue` `row` `scale` `seq` `sequence` `sets` `simple` `smaller` `solution` `split` `splitting` `start` `symmetric` `symmetry` `transform` `translate` `triangle` `trivial` `unary` `upper` `value` `vert` `zeros`.

Phrases that count as one word: `affine_combination` `affine_cover` `affine_open_cover` `antisymm_rel` `associated_primes` `basis_sets` `bdd_above` `bdd_below` `bi_total` `binary_cofan` `binary_fan` `cantor_function` `cau_seq` `chain_complex` `church_rosser` `circle_transform` `closed_ball` `closed_complemented` `comm_sq` `complete_graph` `conj_classes` `connected_component` `connected_components` `contravariant_sequence` `coord_change` `countably_generated` `countably_separated` `covariant_sequence` `creates_colimits` `creates_limits` `cycle_factors` `dense_seq` `differentiable_on` `directed_on` `distrib_lattice` `elementarily_equivalent` `emb_domain` `embed_product` `exists_unique` `extend_domain` `extend_scalars` `factor_thru` `family_of_elements` `fin_strongly_measurable` `finite_affine_combination` `finite_dimensional` `fixed_point` `fourier_coeff` `fpower_series` `fraction_ring` `fundamental_domain` `glued_cover` `golden_ratio` `has_basis` `has_biproduct` `has_cofiltered_limits` `has_colimit` `has_colimits` `has_colimits_of_shape` `has_fderiv_at` `has_filtered_colimits` `has_limit` `has_limits` `has_limits_of_shape` `has_pullbacks` `inj_on` `integer_multiple` `inverse_system` `is_abelian` `is_basis` `is_bilimit` `is_closed` `is_compact` `is_connected` `is_empty` `is_eventually_constant` `is_greatest` `is_integral` `is_invariant` `is_linear` `is_maximal` `is_nilpotent` `is_noetherian` `is_nonarchimedean` `is_open` `is_pell` `is_primitive` `is_pullback` `is_pushout` `is_quadratic` `is_regular` `is_root` `is_simple` `is_torsion` `is_torsion_by` `is_unit` `jointly_surjective` `left_commutative` `left_inverse` `left_transversal` `lie_module` `limit_process` `linear_combination` `linear_isometry` `lipschitz_with` `locally_constant` `locally_integrable` `locally_lipschitz` `locally_small` `log_counting` `maps_to` `mellin_convergent` `monotone_on` `mutually_singular` `nat_trans` `nonsing_inv` `nth_roots` `open_cover` `open_segment` `padic_int` `partial_sups` `paste_horiz` `paste_vert` `preserves_colimit` `preserves_limit` `pullback_symmetry` `quasi_separated` `quasi_separated_space` `restrict_scalars` `right_adjoint` `right_inverse` `right_transversal` `schroeder_bernstein` `scott_continuous` `sheaf_condition` `slash_action` `smith_normal_form` `strict_anti` `strict_mono` `strongly_measurable` `surj_on` `tangent_bundle` `tangent_bundle_core` `taylor_coeff_within` `tensor_unit` `tietze_extension` `translation_number` `two_pointing` `uniform_continuous` `unit_interval` `universally_closed` `verschiebung_poly` `vertical_strip` `weak_dual` `well_order`.
