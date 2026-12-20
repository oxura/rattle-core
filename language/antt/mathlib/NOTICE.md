# Third-party notices

This page lists work by others that this folder follows or reads, and where each license text is kept.
The rest of this folder is under Apache-2.0. Each license file under `third_party/` is kept as we received it: do not edit it.

| upstream | license | version | what we do with it | file |
|---|---|---|---|---|
| [Lean](https://github.com/leanprover/lean4) | Apache-2.0 | v4.35.0 | translated; followed in the files named below | `third_party/lean4/LICENSE` |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | Apache-2.0 | 56a005855ea17e0b0958f73ec801ae140b0a1679 | the same | `third_party/mathlib/LICENSE` |
| [Batteries](https://github.com/leanprover-community/batteries) | Apache-2.0 | 66e469188fe07963e5cf666c7d4433f45b8131c5 | the same | `third_party/batteries/LICENSE` |
| [Aesop](https://github.com/leanprover-community/aesop) | Apache-2.0 | 4a174c490d8707121c4a9290800489f105d85e07 | one file translated (`src/Aesop/`) | `third_party/aesop/LICENSE` |
| [Qq](https://github.com/leanprover-community/quote4) | Apache-2.0 | dce0ad79c486cb1fb504af04f953c3466b0c6db8 | read on the user's machine, with Mathlib | `third_party/qq/LICENSE` |
| [lean4lean](https://github.com/digama0/lean4lean) | Apache-2.0 | a copy for Lean v4.29.0, whose commit isn't recorded; the license file is that copy's | followed in `kernel.rs`, as said below | `third_party/lean4lean/LICENSE` |
| [grh-lean](https://github.com/lsernau/grh-lean), folder `grh` | Apache-2.0, with a NOTICE and an ATTRIBUTION.md | 72fead10 | translated on the user's machine; `grh/` and `tools/` name its five theorems, and `grh/` imports its module `Main` and restates one statement | `third_party/grh-lean/LICENSE`, `third_party/grh-lean/NOTICE` |
| [nanoda](https://github.com/ammkrn/nanoda_lib), by Chris Bailey | Apache-2.0 | the license file is of 0.4.17 | its design is followed, as said below | `third_party/nanoda/LICENSE` |
| [lean4export](https://github.com/leanprover/lean4export) | Apache-2.0 | the license file is of v4.35.0 | its design is followed, as said below | `third_party/lean4export/LICENSE` |
| [rustc-hash](https://github.com/rust-lang/rustc-hash) | Apache-2.0 or MIT | 2.1.3 (multiplier, license files), 1.1.0 (mix) | followed in the hash functions, as said below | `third_party/rustc-hash/LICENSE-APACHE`, `LICENSE-MIT` |
| degski's "invertible hash functions", one file on GitHub | MIT | 2018 | one multiplier, as said below | `third_party/degski/LICENSE`, that file's head as the page showed it |

The credit lines of grh-lean: "The proof is Levent Alpöge's, with Claude." "The Lean text in this repository was written by Claude (AI)."

The library in `src/` is a translation of Mathlib and of parts of Lean's core, Batteries and Aesop. It lies in `third_party/mathlib/src`, and `src` is a link to that folder. Each file that is translated from theirs begins with the headers of the Lean files that it comes from, and a line that says that we modified it; the file `LICENSE` that a header names is the one in the table, and a copy lies in `src/Core`, `src/Algebra/Arithmetic`, `src/Batteries` and `src/Aesop`. The library's other files lie beside these, since they import each other, and begin with our header, which in the five folders named below has a third line that points to this page. The library's comments follow theirs, but for three passages that quoted or adapted a book, Wikipedia and a blog post, with names turned to this library's; the keys that they cite are those of `third_party/mathlib/references.bib`. The tables in `names/` list their names.

The text that `tools/run.sh` writes follows its input declaration by declaration and carries no notices. If you distribute it, add the input's license, copyright lines and notices.

The files in `coded/`, `src/Base/`, `src/Instances/`, `src/Rules/`, `src/SolverAdapter/`, `src/Underlying/`, `tools/translate/base/` and `tools/port/base/` restate definitions or statements of Lean's core, Mathlib or Batteries, with changes. The overrides also copy proofs and definitions, with changes: they lie in `third_party/mathlib/overrides` and `third_party/lean4/overrides`, with the headers of the files that they follow, and `tools/port/base/ov` and both `TrOv.lean` are links to them. Four of Mathlib's folder, `TrOvBools`, `TrOvInt`, `TrOvCodesa` and `TrOvRat`, follow files of Lean's core.
The other such files, in `coded/` and the tools, and `env.rs`, `term.rs` and `util.rs`, have that third line too. The files named `COPYRIGHT` under `third_party/` gather copyright and author lines of upstream files that these follow. Where such a file follows a declaration that `src/` translates, the lines stand at the head of the translated file.
The iterative sets of the bases follow Gratzer, Gylterud, Mörtberg and Stenholm, "The category of iterative sets in homotopy type theory and univalent foundations".

`src/kernel.rs` of both translators (inference, weak head normal forms, definitional equality) is a link into `third_party/lean4/kernel`. It has the headers of Lean's files, and follows two sources in the order of its steps:

- lean4lean, by Mario Carneiro, through our close adaptation of its `TypeChecker.lean`, `Inductive/Reduce.lean`, `EquivManager.lean` and `Quot.lean` (these have no copyright line), which also drew on its `Expr.lean`, `Instantiate.lean`, `LocalContext.lean`, `PtrEq.lean` and `Level.lean`;
- `type_checker.cpp` in Lean's `src/kernel`, function by function, with `inductive.cpp`, `quot.cpp` and `equiv_manager.cpp`. Their copyright lines are those of v4.30.0.

The rules for universe levels in `env.rs` and `term.rs` follow `mk_max`, `mk_imax` and `is_never_zero` of Lean's `src/kernel/level.cpp`. To compare two levels, `kernel.rs` splits a parameter into zero or not zero, as nanoda does. The term store follows nanoda's design, and the dump that of lean4export.

Hash functions in both translators use the constants of FNV-1a (public domain), the multiplier 2⁶⁴/φ of Fibonacci hashing and that of rustc-hash, and follow the shape of rustc-hash's one-line mix (rotate, xor, multiply). `dump.c` uses 2⁶⁴/φ, and `tools/port/src/util.rs` multiplies by degski's 0xD6E8FEB86659FD93.

Some procedures follow the literature: the simplex method of Dutertre and de Moura with Bland's rule, Buchberger's algorithm and Fourier–Motzkin elimination in `SolverAdapter`, normal forms for rings and fields after Grégoire and Mahboubi in `tools/port/base/solve/`, and Knuth's division and Karatsuba's product in `big.rs`.

## What Mathlib's and Lean's files credit

These files say, in comments that we kept, that they port, follow or refer to another project. The license files are of the versions named here, where one is named, and these may be later than those that Mathlib's and Lean's authors used.

| project | license | files under `src/` | file under `third_party/` |
|---|---|---|---|
| Haskell's containers 0.8 (`Data.Set`, (c) Daan Leijen 2002) | BSD-3-Clause | `Data/Ordmap/` | `containers/LICENSE` |
| ghc-bignum 1.3 | BSD-3-Clause | `Data/Nat/Log.antt` | `ghc-bignum/LICENSE` |
| Haskell's random 1.2.1.3 | BSD-3-Clause, with the Haskell Report's license | `Core/Data/Random.antt` | `haskell-random/LICENSE` |
| Haskell's base, mtl and transformers (GHC 9.10.3) | BSD-3-Clause; base also the Haskell Reports' licenses | `Control/` | `haskell-base/LICENSE`, `mtl/LICENSE`, `transformers/LICENSE` |
| pipes 4.3.16; lens 5.3.6 | BSD-3-Clause; BSD-2-Clause | `Core/Prelude.antt`; `Control/` | `pipes/LICENSE`, `lens/LICENSE` |
| Isabelle/HOL (Isabelle2025-2) | BSD-3-Clause | `Order/Zorn.antt`, two `Chain.antt` under `Order/`, `LinearAlgebra/Basis/Defs.antt`, `LinearAlgebra/LinearIndependent/Defs.antt`, `Topology/Homotopy/Basic.antt` | `isabelle/COPYRIGHT` |
| HOL Light | BSD-2-Clause | the same two files of linear algebra | `hol-light/LICENSE` |
| the Archive of Formal Proofs: Deep_Learning, Ergodic_Theory | BSD-3-Clause | `Data/Holor.antt`, `Dynamics/Ergodic/MeasurePreserving.antt` | `afp/LICENSE` |
| Metamath's set.mm | CC0 | `Topology/Algebra/InfiniteSum/Defs.antt`, `NumberTheory/Bertrand.antt` | none |
| PrimeNumberTheoremAnd, ClassFieldTheory, lean4-logic | Apache-2.0 | `NumberTheory/Chebyshev.antt`, `RepresentationTheory/Homological/TateCohomology/Basic.antt`, `Logic/Godel/GodelBetaFunction.antt` | none |
| the Liquid Tensor Experiment, the Sphere Eversion project, Flypitch | not found | under `Algebra/Homology/`, `Algebra/Ring/NegOnePow.antt`, `CategoryTheory/Triangulated/TriangleShift.antt`; `Analysis/Convex/Caratheodory.antt`; under `ModelTheory/` | none |
| b-mehta/topos, lean-scheme, kbb, ModelTheoryInLean8 | not found | under `CategoryTheory/Subobject/`; under `RingTheory/Spectrum/Prime/`; `LinearAlgebra/Matrix/FixedDetMatrices.antt`; `FieldTheory/AxGrothendieck.antt`, `ModelTheory/Algebra/Field/IsAlgClosed.antt` | none |
| CoLoR, in Coq | CeCILL | `Data/Multiset/DershowitzManna.antt` ("inspired by") | none |
| Clément and Martin's papers on Lax–Milgram, with their Coq code | not found | `Analysis/InnerProductSpace/Defs.antt`, `Projection/Basic.antt` | none |

The table isn't complete. Other files name the project, thesis, paper or page in which their text or idea first appeared; those comments are the credits.

## Where each file comes from

- Lean: `lean-4.35.0-linux.tar.zst` of the release, sha256 `7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d`.
- Mathlib, Batteries, Aesop and Qq: the folders that Lake laid out for grh-lean. Each records the version in the table above, which is the one that grh-lean's `lake-manifest.json` pins. We didn't fetch them again to compare.
- grh-lean: the files from which its authors made the release. Its `grh/src` has the git tree `55fe9c6cb2e5be421c5871e772b6d736ecb5d164`, and `git rev-parse 72fead10:grh/src` shows whether the public one is the same.

| file under `third_party/` | sha256 | source |
|---|---|---|
| `lean4/LICENSE` | `8b28515ffffc5c0fe2807d8ae3735b00b324d9b7ce807dd63ff6ac8922fbce7e` | the release's archive for Linux |
| `mathlib/LICENSE` | `b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1` | the copy of Mathlib |
| `mathlib/references.bib` | `44e3a861f2e732543666a4dd75b4c0b538aef34cec1a3be4506ec5684e3103b7` | `docs/` in the copy of Mathlib, less its abstracts, one copyright field and two file fields |
| `batteries/LICENSE` | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4` | the copy of Batteries |
| `aesop/LICENSE`, `qq/LICENSE`, `lean4lean/LICENSE`, `grh-lean/LICENSE` | the same | the copy of each project |
| `grh-lean/NOTICE` | `addbc1704aa68328c99cae493118f6f18d8f3b83af8facdb9f150dce81e1a65c` | `grh/` in the copy of grh-lean |
| `rustc-hash/LICENSE-APACHE` | `95bd3988beee069fa2848f648dab43cc6e0b2add2ad6bcb17360caf749802bcc` | the crate |
| `rustc-hash/LICENSE-MIT` | `30fefc3a7d6a0041541858293bcbea2dde4caa4c0a5802f996a7f7e8c0085652` | the crate |

The other license files come from the packages of the versions named above, and `afp/LICENSE` from the copy in the IsaFoL library.
