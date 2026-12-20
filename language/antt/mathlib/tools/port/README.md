# The translator that wrote the library

It shares its encoding with [`../translate`](../translate/README.md); read that first. It differs in three ways:

- **AnTT's own types.** ℕ, ℤ, ℚ, ℝ, `Fin`, lists, pairs and others are those of AnTT's libraries. `base/NAMES.tsv` says which name of the library's `Base`, in the translator's spelling, stands for which constant of Lean, and `base/ov` restates in Lean what leaned on the old bodies, some definitions that choose what is unique, and 16 instances whose data have shut names here or come by another road.
- **Shut definitions.** Most of what Lean doesn't mark reducible stays shut; some 3,000 definitions that hold types or that statements must see through stay open (`base/OPEN.txt`, `base/LOOSE.txt`), and some 110 are shut against Lean's marks (`base/SHUT.txt`). So are `≤`, `∈`, `norm` and some other functions of classes (`HEADS` and `FIELDS` in `src/env.rs`). Where a statement or an open body needs such a definition to unfold, it gets a cast. Five types are boxes, records of one field whose casts are the constructor and the field (`base/BOXED.txt`). `seal.sh` finds the casts.
- **Readable text.** It can leave out levels, implicit arguments and instances, use notation, and write proofs as calls of tactics.

`run.sh` uses it in two ways, both with every argument written out. Both must know what the library offers, so `tables.sh` first rebuilds that from the compiled Mathlib: the casts, and for each constant its binders and whether it unfolds (`interface.tsv`; `src/table.rs` has the format). `over.sh` then translates, and `link.py` points each name at its place in the library, by the tables in `names/`.
The translator's name is the name here with dashes for dots, or the last column of an area table. The translator reads `Base` from a copy in that spelling with no named blocks, which `link.py flat` writes.

## client

It writes the declarations that the final theorems need and the library lacks. A private helper of the library is translated again, under `Support`. Nothing in this folder is trusted for that: a fault makes AnTT refuse.

## held

It writes, for the declarations that `names/` or `base/NAMES.tsv` tie to a constant of Lean, texts that check only if the two agree. `WORK/out/held.tsv` says what was compared for each, and `WORK/unheld.txt` lists those with no text. The run prints the counts; they don't decide the verdict, so read them.

| kind | what AnTT checks |
|---|---|
| statement, inductive type, constructor or recursor | the library's declaration has the type that Lean's translates to |
| type and body | that, and it equals Lean's body by `refl` |
| type and clauses | that, and each clause of Lean's structural recursion holds by `refl` |
| type alone | the type only: projections, functions on AnTT's own types or by other rules than Lean's, derived decisions, the boxes of `base/BOXED.txt`, opaque constants, and clauses that couldn't be written |
| written again | the library has left this part of a type out (a constructor, recursor, projection or code), and its translation checks over the rest; so a record has just Lean's fields, but for proofs that its constructor derives (`Algebra.laws`), and a data type just Lean's constructors |

What this shows rests on the translator, `link.py` with its copy of `Base`, `base/NAMES.tsv` and `names/`: they say what Lean's text means here and which declaration is compared. Its limits:

- "Lean's body" is the body after `base/ov`, `base/TrOv.lean` and `base/refold` have replaced some, with the casts put in and, in reducible definitions, `norm` and the six others of `FIELDS` read as projections.
- "Lean's statement" has the casts put in too, and `left_type` in `src/seal.rs` moves some equations to the type of their left side, which Lean finds equal to the one it wrote.
- Six statements, one helper lemma, the types of 26 constructors `of_defaults` and some 200 bodies that were written anew equal Lean's only when more definitions unfold, and 27 of Lean's helper proofs check only then; `names/unfold.tsv` names these. More bodies rest on its row `*`: those names, and with them `SetLike.coe`, `Basis.add_haar`, `Padic`, `PadicInt`, `WithLp.equiv` and `op_norm`, unfold in the definitions and proofs that `held` and `client` write.
- What has no name in Lean isn't compared: casts, codes of predicates, helper lemmas, `Instances`, `SolverAdapter`, `Underlying`, and `Link`. Neither are the rows of `names/added.tsv`, some 1,100 of which have a Lean name, nor a declaration that `names/` doesn't list; `unheld.txt` has none of these.
- For `Base`, `base/NAMES.tsv` gives the translator's name and `names/Base.tsv` the declaration of that name. A name that the copy of `Base` takes by mistake isn't compared, and shows up only in `unheld.txt`.
- An inductive type is compared through its former, constructors, projections and recursor.

So a change to the name, the module or an implicit binder of a listed declaration shows up as a refusal.

## The files

| file | what it does |
|---|---|
| `env.rs`, `term.rs`, `kernel.rs`, `big.rs`, `rat.rs`, `util.rs` | the dump, Lean's terms, inference and conversion with a trace |
| `level.rs`, `items.rs`, `base.rs`, `sig.rs`, `decl.rs`, `tr.rs`, `ind.rs`, `rec.rs`, `clauses.rs`, `wf.rs`, `derive.rs` | levels, signatures, declarations, terms, inductive types, recursion |
| `seal.rs`, `paths.rs`, `twin.rs`, `decast.rs`, `fold.rs` | casts, functions over native arithmetic, and bodies restated |
| `lines.rs`, `cases.rs`, `wrap.rs`, `split.rs`, `stated.rs`, `closed.rs`, `trim.rs` | shorter exact proofs |
| `inst.rs`, `note.rs`, `pretty.rs`, `prune.rs`, `dec*.rs` | the readable text |
| `out.rs`, `print.rs`, `names.rs` | AnTT's terms, their text, and names |
| `run.rs`, `table.rs`, `sigs.rs` | the passes, the interface, and the texts of `held` |
| `update.rs` | compares two versions of Mathlib |
| `base/` | tables; notation (`notation`), shortcuts for instances (`inst`) and solvers (`solve`) in Lean; other proofs and bodies (`ov`, `refold`, `TrOv.lean`) |
| `lean/TrDefaults.lean` | what the library adds: constructors that fill a structure's defaults or carry it along an injection, and monotonicity as a step from `a ≤ b` to `f a ≤ f b` |
