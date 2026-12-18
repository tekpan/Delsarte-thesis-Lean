import VersoManual
import DelsarteBook.References
import DelsarteBook.AssociationSchemes
import DelsarteBook.Spectral
import DelsarteBook.Partitions
import DelsarteBook.Distributions
import DelsarteBook.Subsets
import DelsarteBook.Bounds
import DelsarteBook.Hamming
import DelsarteBook.Johnson
import DelsarteBook.Codes
import DelsarteBook.Characters
import DelsarteBook.Polynomials
import DelsarteBook.Certificates
import DelsarteBook.Status

open Verso.Genre Manual InlineLean
open DelsarteBook

#doc (Manual) "Delsarte's Association Schemes and Coding Theory" =>
%%%
shortTitle := "Delsarte"
authors := ["Delsarte formalization project"]
%%%

An English Verso textbook accompanying {citet delsarteThesis}[], written for
graduate students who know linear algebra and some coding theory, and who want to
see how a classical piece of algebraic combinatorics looks when every step is
checked by a proof assistant. The book and its library use Lean 4.37.0,
Mathlib 4.37.0 and Verso 4.37.0; the exact revisions are recorded in the Lake
manifest of the repository.

Every numbered result of the thesis is formalized except Theorem 6.6, the
classification of perfect additive codes, which is partial: the binary case,
Lenstra's reduction to prime-power alphabets and the case e ≥ p are proved, and
the full classification is proved from one explicit arithmetic hypothesis for
the case e < p. Every statement shown in this book is
a declaration of the accompanying Lean library, loaded and checked when the book
is built, and every proof uses only the standard axioms of Lean and Mathlib. The
coverage chapter lists the status of each of the 69 numbered results.

# How to read this textbook

Each chapter alternates between mathematical exposition and Lean declarations.
A declaration box shows the exact statement that Lean has checked; reading the
hypotheses carefully is part of the exercise. You do not need to read Lean proofs
to follow the mathematics, but every proof can be found in the repository.

A suggested path:

* {ref "association-schemes"}[Association schemes]: the combinatorial definition,
  adjacency matrices and valencies.
* {ref "spectral"}[Eigenmatrices of a symmetric scheme]: primitive idempotents,
  the eigenmatrices $`P` and $`Q`, multiplicities, the orthogonality relations and
  the Krein conditions.
* {ref "distributions"}[Subsets and spectral positivity] and
  {ref "subsets"}[outer distributions, cliques and crowns]: the inner and outer
  distribution of a subset and the inequalities they satisfy.
* {ref "linear-programming"}[Linear programming]: weak duality and the clique bound.
* {ref "hamming"}[The Hamming scheme]: Krawtchouk numbers, an explicit construction
  of the primitive idempotents, the LP bound for codes with a fully checked
  numerical example, the Hamming bound, and orthogonal arrays as designs.
* {ref "johnson"}[The Johnson scheme]: constant-weight codes and the scheme
  $`J(n, v)` via two-point homogeneity.
* {ref "codes"}[Codes in Hamming space], {ref "characters"}[characters],
  {ref "polynomials"}[polynomial schemes] and
  {ref "certificates"}[an exact Johnson-scheme certificate] are shorter
  independent chapters.

# Related formalizations

Two other open-source projects formalize parts of the same theory in Lean 4:
the association-scheme and coding-theory files of the TauCeti project, and the
association-scheme, Krawtchouk and Delsarte LP files of Google DeepMind's
formal-papers collection. This library is self-contained on top of Mathlib, so
that it builds with the pinned toolchain alone; it does not import either project.

{include 1 DelsarteBook.AssociationSchemes}
{include 1 DelsarteBook.Spectral}
{include 1 DelsarteBook.Partitions}
{include 1 DelsarteBook.Distributions}
{include 1 DelsarteBook.Subsets}
{include 1 DelsarteBook.Bounds}
{include 1 DelsarteBook.Hamming}
{include 1 DelsarteBook.Johnson}
{include 1 DelsarteBook.Codes}
{include 1 DelsarteBook.Characters}
{include 1 DelsarteBook.Polynomials}
{include 1 DelsarteBook.Certificates}
{include 1 DelsarteBook.Status}

# Index
%%%
number := false
tag := "index"
%%%
{theIndex}
