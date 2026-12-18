# Delsarte's Association Schemes and Coding Theory

An English **Verso textbook and Lean mathematical library** based on P. Delsarte's
1973 thesis. 

**The complete formalization is not finished.** Of the 69 numbered results,
original Theorem 6.2 is verified, seven have partial or conditional implementations,
and 61 remain pending. Unnumbered assertions and external classifications are
additional obligations. See `coverage.json` and the rendered coverage chapter.

## Versions

- Lean: `leanprover/lean4:v4.35.0`
- Verso: `v4.35.0`
- mathlib: `v4.35.0`
- Exact transitive revisions: `lake-manifest.json`

Project builds treat warnings as errors, including warnings about admitted proofs.
The mathematical library contains no admitted proofs or project-defined axioms.
`scripts/Audit.lean` checks the transitive axiom dependencies of every theorem in
the `Delsarte` namespace. Only the standard Lean foundations `propext`,
`Classical.choice`, and `Quot.sound` are allowed. The exact rational feasibility
certificates use `decide +kernel`, not a computational proof oracle.

## Build and read

```sh
lake build
lake exe textbook
python3 -m http.server 8000 --directory _out/html-multi
```

Open <http://localhost:8000>. The single-page version is generated in
`_out/html-single`. Serve the HTML over HTTP so that Verso's search and hover
assets can be fetched.

For a fresh checkout, avoid fetching all of mathlib's unrelated compiled modules:

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Tactic Mathlib.Data.Matrix.Mul \
  Mathlib.Data.Fintype.Card Mathlib.LinearAlgebra.Matrix.PosDef \
  Mathlib.Algebra.Order.Star.Real Mathlib.InformationTheory.Hamming \
  Mathlib.Algebra.Group.AddChar
lake build
```

The first executable build also compiles native dependencies; subsequent builds
reuse them.

## Check the mathematics and coverage

```sh
./scripts/check.sh
```

This builds the library and textbook, audits theorem axioms, checks all 69 ledger
entries and their generated Verso rendering, and renders the book.
To update the coverage chapter after an honest status change:

```sh
python3 scripts/coverage.py
```

Do not mark an original theorem verified merely because a special case is proved,
or because a structure assumes the required conclusion. In particular,
`AssociationScheme.SpectralData` is explicit input to the current positivity and
clique-bound theorems; constructing that input for every symmetric scheme is
still pending.

## Layout

- `Delsarte/AssociationScheme/Basic.lean`: combinatorial scheme axioms, adjacency
  multiplication, inverse relations, linear independence, and valencies.
- `Delsarte/AssociationScheme/Distribution.lean`: characteristic vectors, inner
  distributions, symmetric idempotent positivity, and conditional transformed
  distribution positivity.
- `Delsarte/LinearProgramming.lean`: finite weak duality over ordered rings.
- `Delsarte/Bounds.lean`: the conditional clique certificate bound.
- `Delsarte/Code/Hamming.lean`: ball disjointness, packing counts, and puncturing
  proof of Singleton's bound.
- `Delsarte/Polynomial.lean`: degree-exact polynomial presentations and the
  entrywise annihilator kernel identity.
- `Delsarte/Characters.lean`: the subgroup character-sum theorem (original 6.2).
- `Delsarte/Code/Certificates.lean`: exact rational primal and dual certificates
  for the explicitly defined `J(5,12)` Eberlein matrix, with universal upper bound.
- `DelsarteBook/`: English explanations and checked declaration displays.
- `TextbookTemplate.lean`: book root, retaining the template's entry-point name.
- `TextbookTemplateMain.lean`: HTML renderer.
- `coverage.json`: source of truth for numbered-result status.

The earlier TeX companion is not copied in as if prose proofs were Lean proofs.
The original template's unused natural-number example and extraction extension
are preserved in the repository but are not included in the textbook.
