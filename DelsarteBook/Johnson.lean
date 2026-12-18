import VersoManual
import Delsarte.Johnson.Scheme
import Delsarte.Johnson.Eberlein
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

# The counting matrices and Lemma 4.5

The adjacency matrices of $`J(n, v)` are not diagonalized by any obvious
orthogonal matrix, so original Section 4.2.1 changes basis. Let $`C_r` have
$`(x, y)` entry $`\binom{|x \cap y|}{r}`, the number of $`r`-subsets of
$`x \cap y`. Then $`C_r = \sum_i \binom{n-i}{r} D_i`, $`C_0` is the all-one
matrix and $`C_n` is the identity.

{docstring Delsarte.Johnson.incl}
{docstring Delsarte.Johnson.incl_eq_sum_adjacency}

Lemma 4.5 multiplies two of them. The $`(x, y)` entry of $`C_r C_s` counts
triples $`(\xi, \eta, z)` with $`\xi \subseteq x`, $`\eta \subseteq y`,
$`|\xi| = r`, $`|\eta| = s`, and $`\xi \cup \eta \subseteq z`. By complements
there are $`\binom{v - |\xi \cup \eta|}{v - n}` such $`z`. Since
$`v - |\xi \cup \eta| = (v - r - s) + |\xi \cap \eta|`, Vandermonde's
identity writes this as
$`\sum_t \binom{v-r-s}{v-n-t} \binom{|\xi \cap \eta|}{t}`. Finally, each
$`t`-subset $`\tau` of $`x \cap y` lies in $`\binom{n-t}{r-t}` choices of
$`\xi` and $`\binom{n-t}{s-t}` choices of $`\eta`.

{docstring Delsarte.Johnson.card_superset_filter}
{docstring Delsarte.Johnson.sum_choose_inter}
{docstring Delsarte.Johnson.sum_choose_mul_choose}
{docstring Delsarte.Johnson.incl_mul}

# Eberlein numbers and Theorem 4.6

Write $`C_r = \sum_j \lambda_r(j) E_j` in the primitive idempotents. Lemma 4.5
holds coefficientwise, so each $`j` gives a solution of
$`\lambda_r \lambda_s = \sum_t c_{rst} \lambda_t` with $`\lambda_n = 1`. Let
$`i` be the least index with $`\lambda_i \neq 0`. Multiplying by $`C_i` kills
every term with $`t < i`, so
$`\lambda_r = c_{rii} = \binom{n-i}{r-i}\binom{v-r-i}{n-r}` for $`r \ge i`.
This is (4.29). The thesis obtains the same numbers from a chain of ideals; the
Lean proof uses the least nonzero index directly.

{docstring Delsarte.Johnson.rho}
{docstring Delsarte.Johnson.eq_rho_of_mul}
{docstring Delsarte.Johnson.inclEigenvalue_mul}

Binomial inversion of $`C_r = \sum_i \binom{n-i}{r} D_i` recovers the eigenvalues
of the $`D_k`, and these are the Eberlein numbers. Different idempotents have
different rows of $`P`, so they have different indices $`i`. The principal
idempotent has index $`0`, because $`C_0` is the all-one matrix.

{docstring Delsarte.Johnson.eberlein}
{docstring Delsarte.Johnson.sum_alternating_rho}
{docstring Delsarte.Johnson.P_eq_sum_inclEigenvalue}
{docstring Delsarte.Johnson.exists_P_eq_eberlein}

# What remains

The multiplicities $`\mu_i = \binom{v}{i} - \binom{v}{i-1}` and the matching
formula for $`Q` (the rest of Theorem 4.6) need Kantor's rank theorem. The
$`\{1, \dots, \tau\}`-designs are the classical $`\tau`-designs
(Theorem 4.7). Both are pending. The rational certificate in
{ref "certificates"}[the certificates chapter] uses the Eberlein matrix of
$`J(5, 12)` as an explicitly specified matrix.
