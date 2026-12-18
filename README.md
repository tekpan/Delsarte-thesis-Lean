# Delsarte's Association Schemes and Coding Theory in Lean 4

A Lean 4 mathematical library and an English **Verso textbook** for graduate
students, based on P. Delsarte's 1973 thesis *An Algebraic Approach to the
Association Schemes of Coding Theory* (Philips Research Reports Supplements 10).

The textbook is built by GitHub Actions and published with GitHub Pages
(repository Settings → Pages → Source: **GitHub Actions**).

Of the 69 numbered results in Chapters 2–6, 68 are verified. The remaining one,
the classification of perfect additive codes (Theorem 6.6), is partial: Lenstra's
reduction to prime-power alphabets, Lloyd's theorem, the perfectness of both Golay
codes, the full binary case and nonexistence for q = p^m ≥ 3 with e ≥ p are proved.
The classification itself is proved with one explicit arithmetic hypothesis for the
case e < p (Tietäväinen, van Lint); that hypothesis and Pless's uniqueness of the
Golay codes are not yet formalized. `coverage.json` is the source
of truth; the textbook's coverage chapter is generated from it.

## Highlights

- Association schemes, the Bose–Mesner algebra, and complex primitive idempotents
  constructed from the axioms of any commutative scheme (Theorem 2.2).
  The existing real construction for symmetric schemes is unchanged.
- Eigenmatrices `P` and `Q`: expansions and inverse identities over ℂ.
  For symmetric schemes, multiplicities, `μ_j P_i(j) = v_i Q_j(i)`, both
  orthogonality relations, `|P_i(k)| ≤ v_i`, `|Q_k(i)| ≤ μ_k`, and nonnegativity
  of the Krein parameters via the Schur product theorem.
- Subsets: inner and outer distributions, the Gram identity and rank of the outer
  distribution, boundedness of programs, the clique–coclique bound, the Elias
  averaging argument, the LP clique bound, and designs.
- The Hamming scheme `H(n,q)`: two-point homogeneity, Krawtchouk numbers, an
  explicit tensor-product construction of the primitive idempotents and
  `P = Q = K` (Theorem 4.2), Krawtchouk symmetry/inversion/orthogonality as
  corollaries, the Delsarte inequalities and LP bound for codes, a kernel-checked
  certificate that binary codes of length 13 and minimum distance 5 have at most
  64 words, the binary parity extension of the LP (Theorem 4.3), and orthogonal
  arrays as designs (Theorem 4.4).
- The Hamming bound in closed form, derived from the clique–coclique bound.
- The Johnson scheme `J(n,v)` as a symmetric association scheme, with its valencies.
- The LP bound for designs (Theorem 3.11 and (3.29)) in dual-certificate form.
- Characters: the natural product and Krawtchouk numbers (Theorem 4.1) and the
  MacWilliams identities for additive codes (Theorem 6.3), duality of additive
  codes (`Y⊥⊥ = Y` and `|Y|·|Y⊥| = qⁿ`, Theorem 6.1), and Corollary 6.4: the
  external distance of an additive code is the degree of its dual, and its
  strength is one less than the minimum distance of its dual. Character sums
  over an additive code depend only on coset weight distributions of the dual
  (Corollary 6.8). The dual of an additive generalized Hadamard code is perfect
  (Theorem 6.5).
- Theorem 2.1 in the thesis form (A1 and normal adjacency matrices spanning a
  commutative algebra give a scheme; A2 is derived), and the correspondence between
  schemes and partitions of real or complex orthogonal matrices (Lemma 2.5,
  Theorems 2.6 and 2.7, including nonsymmetric schemes).
- For nonsymmetric schemes: the orthogonality relations in conjugate-transpose
  form (Theorem 2.3), the bounds (2.29), and nonnegativity of the Krein parameters
  (Lemma 2.4). For translation schemes, the intersection numbers of the dual are the
  Krein parameters, and its second eigenmatrix is `P`.
- Characteristic matrices of a subset (Theorems 3.12–3.15), complementary
  slackness (Theorem 3.4(ii)) and the bound on optimal dual coefficients (Lemma 3.6).
- The three-term recurrence (4.11) for Krawtchouk numbers, via the differential
  equation of their generating function.
- Polynomial schemes: orthogonality of the polynomials of a P- or Q-polynomial
  scheme (Theorem 5.1), the MacWilliams inequality `s(aQ) ≥ ⌊t(a)/2⌋`
  (Theorem 5.5), the equivalence of P-polynomial and metric schemes
  (Theorem 5.6), and the Hamming bound from the Lloyd-polynomial LP certificate
  with the generalized Lloyd theorem on perfect codes (Theorem 5.7).
- The sum polynomials `Ψ_k = Φ_0 + ⋯ + Φ_k` are orthogonal for the weight
  `z_i μ_i`, with their norms (Theorem 5.2); `Ψ_e` has `e` distinct zeros inside
  the range of the nodes (5.3), with a Gaussian quadrature on them (5.4); this gives
  the distance distribution of perfect codes (5.8) and the inner distribution of
  tight designs (5.22).
- Q-polynomial schemes characterized by the degree condition
  `deg(f * g) ≤ min(deg f, deg g)` in the Bose–Mesner algebra (Theorem 5.17).
- A design of degree `s` and strength at least `2s - 2` in a Q-polynomial scheme
  is itself an association scheme with `s` classes (Theorem 5.25), and its
  second eigenmatrix comes from `Φ_k`, the annihilator and `Ψ_{s-1}` (5.26).
- Codes in metric schemes: the distribution matrix is determined by its first
  `r` columns (Theorem 5.9), the covering radius is at most the external
  distance (5.10), regularity and complete regularity (5.11–5.13), and the
  sphere-packing and covering bounds with their equality cases (5.14), and the
  leading components `β_0 = ⋯ = β_{d-1-r} = 1` of the minimal polynomial (5.15(i)).
- Q-polynomial schemes are characterized by the Krein conditions (Theorem 5.16).
- Designs in Q-polynomial schemes: the maximum strength is read off the
  characteristic matrices (Theorem 5.18), the Rao–Wilson bound (Theorem 5.19), the
  absolute bound `|Y| ≤ μ_0 + ⋯ + μ_s` with the identity (5.44) (5.20), and the
  characterization of tight designs by equality in either bound (5.21).
- The leading components of the annihilator polynomial of a design (5.23(i)), and
  regularity of designs with `t ≥ s - 1` (5.24).

## Versions

- Lean `leanprover/lean4:v4.37.0`, Mathlib `v4.37.0`, Verso `v4.37.0`
- Exact transitive revisions: `lake-manifest.json`

Builds treat warnings as errors. There is no `sorry` and no project axiom:
`scripts/Audit.lean` checks that every theorem in the `Delsarte` namespace depends
only on `propext`, `Classical.choice` and `Quot.sound`. Numerical certificates are
checked with `decide +kernel`, not `native_decide`.

## Build and read locally

You only need this if you want to build the library or read the book offline.
The published book is at https://tekpan.github.io/Delsarte-thesis-Lean/.

**1. Install Lean.** Install `elan`, the Lean version manager, by following
https://lean-lang.org/install/ (on macOS and Linux this is one command in a
terminal; on Windows use the installer). `elan` reads the `lean-toolchain` file
and downloads the right Lean version automatically. Python 3 is also needed for
the last step and the check scripts.

**2. Get the code.** Either clone it with git:

```sh
git clone https://github.com/tekpan/Delsarte-thesis-Lean.git
```

or, without git, click the green **Code** button on the GitHub page, choose
**Download ZIP**, and unzip it. The unzipped folder is called
`Delsarte-thesis-Lean-main`.

**3. Open a terminal in the folder.** On macOS open Terminal, on Windows open
PowerShell, then change into the folder, for example:

```sh
cd Delsarte-thesis-Lean          # or: cd Delsarte-thesis-Lean-main
```

**4. Build and render.** Run these commands one at a time:

```sh
lake exe cache get          # download prebuilt Mathlib (a few minutes)
lake build                  # build the library and the book (first time: 15-30 min)
lake exe delsarte-book      # render the book into _out/html-multi
python3 -m http.server 8000 --directory _out/html-multi
```

**5. Read.** While the last command runs, open http://localhost:8000 in a web
browser. Press `Ctrl+C` in the terminal to stop the server.

For contributors: `./scripts/check.sh` runs the full check: build, axiom audit,
coverage ledger, book rendering and an HTML link check. After changing a status
in `coverage.json`, regenerate the coverage chapter with
`python3 scripts/coverage.py`.

## Layout

- `Delsarte/AssociationScheme/`: scheme axioms and adjacency algebra (`Basic`,
  `Algebra`), joint diagonalization and primitive idempotents (`JointSpectrum`,
  `SpectralAlgebra`, `PrimitiveIdempotents`, `CanonicalSpectrum`), the general
  complex construction (`ComplexSpectrum`), eigenmatrices
  (`Eigenmatrices`, `Orthogonality`), subsets (`Distribution`, `Subsets`,
  `ConstructedBounds`, `DesignPrograms`), and schemes from homogeneous relations
  (`Homogeneous`).
- `Delsarte/Hamming/`: the Hamming scheme (`Scheme`), Krawtchouk numbers and their
  recurrence (`Krawtchouk`, `KrawtchoukRecurrence`), primitive idempotents and eigenmatrices (`Spectrum`), the LP
  bound and the length-13 example (`LPBound`), orthogonal arrays
  (`OrthogonalArray`), characters and MacWilliams identities (`MacWilliams`), dual codes
  (`Duality`), dual distance and strength (`DualDistance`), the Hamming bound (`SpherePacking`). `Delsarte/Johnson/`: the Johnson scheme.
- `Delsarte/LinearProgramming.lean`, `Delsarte/Bounds.lean`: weak duality and the
  clique bound. `Delsarte/Code/`: packing and Singleton bounds, and a rational
  LP certificate for a Johnson-type matrix. `Delsarte/Characters.lean`,
  `Delsarte/Polynomial.lean`: character sums and annihilator polynomials.
- `DelsarteBook.lean`, `DelsarteBook/`: the Verso textbook; `BookMain.lean`
  renders it.
- `.github/workflows/book.yml`: CI build, audit, rendering and Pages deployment.

## Related formalizations

- [TauCeti](https://github.com/TauCetiProject/TauCeti) contains association schemes,
  Hamming and Johnson schemes and Krawtchouk polynomials in Lean 4.
- [Google DeepMind formal-papers](https://google-deepmind.github.io/formal-papers/)
  contains association schemes, Krein conditions, Krawtchouk polynomials and
  Delsarte LP bounds in Lean 4.

This library does not depend on either project: both pin different Mathlib
revisions, and depending on them would make the build much heavier. Their
approaches are good references for future work here.
