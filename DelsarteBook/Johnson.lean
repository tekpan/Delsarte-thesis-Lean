import VersoManual
import Delsarte.Johnson.Scheme
import Delsarte.Johnson.Eberlein
import Delsarte.Johnson.Multiplicities
import Delsarte.Johnson.Designs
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

# Kantor's theorem and the multiplicities

Let $`A_r` be the inclusion matrix of $`r`-subsets in $`n`-subsets, so that
$`C_r = A_r A_r^{\mathsf T}`. The thesis quotes Kantor's theorem: for $`r \le n`
and $`n + r \le v`, the columns of $`A_r` are independent. The Lean proof
expands $`|A_r f|^2` with the counting identity of Lemma 4.5. It becomes
$`\sum_t \binom{v-2r}{v-n-t} \sum_{|\tau| = t} \bigl(\sum_{\xi \supseteq \tau} f(\xi)\bigr)^2`.
Every term is nonnegative, and the term $`t = r` alone is
$`\binom{v-2r}{n-r} \sum_\xi f(\xi)^2`.

{docstring Delsarte.Johnson.inclusion}
{docstring Delsarte.Johnson.inclusion_mul_transpose}
{docstring Delsarte.Johnson.sum_sq_inclusion_ge}
{docstring Delsarte.Johnson.inclusion_mulVec_injective}
{docstring Delsarte.Johnson.rank_incl}

So $`C_r` has rank $`\binom{v}{r}`. Since
$`C_r = \sum_{i \le r} \rho_{r,i} E_i` with every coefficient nonzero, its range
is the range of the projection $`E_0 + \cdots + E_r`, whose rank is its trace
$`\mu_0 + \cdots + \mu_r`. Taking differences gives (4.32), and the general
relation $`\mu_i P_k(i) = v_k Q_i(k)` gives the second eigenmatrix.

{docstring Delsarte.Johnson.sum_multiplicity_eq}
{docstring Delsarte.Johnson.eigenmatrices}

# Designs: Theorem 4.7

A classical $`\tau`-design $`S_\lambda(\tau, n, v)` is a set $`Y` of
$`n`-subsets such that every $`\tau`-subset lies in exactly $`\lambda` members of
$`Y`. The count is the $`\xi` entry of $`A_\tau^{\mathsf T} \phi_Y`. If $`Y`
is a $`\{1, \ldots, \tau\}`-design, only the principal term of
$`C_\tau \phi_Y = \sum_i \rho_{\tau,i} E_i \phi_Y` survives, so
$`A_\tau (A_\tau^{\mathsf T} \phi_Y)` is constant, and Kantor's theorem makes
$`A_\tau^{\mathsf T} \phi_Y` constant. Conversely, a constant
$`A_\tau^{\mathsf T} \phi_Y` makes $`C_\tau \phi_Y` constant. Every
non-principal idempotent kills it, and $`\rho_{\tau,k} \neq 0` for $`k \le \tau`.

{docstring Delsarte.Johnson.inclusion_transpose_mulVec}
{docstring Delsarte.Johnson.isDesign_iff}
{docstring Delsarte.Johnson.exists_numbering_isDesign_iff}

The rational certificate in {ref "certificates"}[the certificates chapter] uses
the Eberlein matrix of $`J(5, 12)` as an explicitly specified matrix. Theorem 4.6
identifies it with the second eigenmatrix of the scheme constructed here.

{docstring Delsarte.Johnson.Q_eq_johnsonQ}
