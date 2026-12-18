import VersoManual
import Delsarte.Johnson.Scheme
open Verso.Genre Manual InlineLean
open Delsarte

#doc (Manual) "The Johnson scheme" =>
%%%
tag := "johnson"
%%%

The Johnson scheme $`J(n, v)` is the second fundamental example of original
Chapter 4. Its points are the $`n`-subsets of a $`v`-set, and two subsets $`x, y`
are $`i`th associates when $`|x \cap y| = n - i`; equivalently, half their
symmetric difference has size $`i`. Codes in $`J(n, v)` are constant-weight codes,
and its designs are the classical $`\tau`-designs $`S_\lambda(\tau, n, v)`.

# Points and relations

{docstring Delsarte.Johnson.Point}
{docstring Delsarte.Johnson.relIndex}
{docstring Delsarte.Johnson.relIndex_eq_zero_iff}
{docstring Delsarte.Johnson.exists_relIndex_eq}

All $`n + 1` relations occur exactly when $`2n \le v`: to realize $`i`, take
$`x` inside an $`(n+i)`-set $`U` and let $`y` consist of $`n - i` points of $`x`
together with the $`i` points of $`U \setminus x`.

# Two-point homogeneity

The scheme axioms again follow from homogeneity. Given pairs $`(x, y)` and
$`(x', y')` with $`|x \cap y| = |x' \cap y'|`, the four regions of the Venn
diagrams have equal sizes, so a permutation of the ground set matches them up.
The abstract statement behind this is a small lemma about fibres:

{docstring Delsarte.exists_perm_comp_eq_of_card_fiber}
{docstring Delsarte.Johnson.card_venn_fiber}
{docstring Delsarte.Johnson.exists_perm}
{docstring Delsarte.Johnson.scheme}
{docstring Delsarte.Johnson.scheme_isSymmetric}

# Valencies

A neighbour $`y` of $`x` at index $`i` is determined by the pair
$`(x \cap y, \; y \setminus x)`, an $`(n-i)`-subset of $`x` and an $`i`-subset of
its complement. Hence $`v_i = \binom{n}{i} \binom{v-n}{i}`.

{docstring Delsarte.Johnson.valency_eq}

Since the scheme is symmetric, every result of
{ref "spectral"}[the chapter on eigenmatrices] and
{ref "subsets"}[the chapter on outer distributions] applies to $`J(n, v)`.

# What remains

The eigenmatrices of $`J(n, v)` are given by the Eberlein polynomials (original
Theorem 4.6), and the $`\{1, \dots, \tau\}`-designs are the classical
$`\tau`-designs (Theorem 4.7). Both are pending. The rational certificate in
{ref "certificates"}[the certificates chapter] uses the Eberlein matrix of
$`J(5, 12)` as an explicitly specified matrix; identifying it with the
eigenmatrix of the scheme constructed here is part of Theorem 4.6.
