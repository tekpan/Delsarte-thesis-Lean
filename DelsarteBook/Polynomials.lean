import VersoManual
import Delsarte.Polynomial
import Delsarte.PolynomialSchemes.Basic
import Delsarte.PolynomialSchemes.Metric
import Delsarte.PolynomialSchemes.Codes
import Delsarte.PolynomialSchemes.Designs
import Delsarte.PolynomialSchemes.QPolynomial
import Delsarte.PolynomialSchemes.SumPolynomials
import Delsarte.OrthogonalZeros
import Delsarte.PolynomialSchemes.Strength
import Delsarte.PolynomialSchemes.Subscheme
import Delsarte.PolynomialSchemes.Ideal
import Delsarte.PolynomialSchemes.AnnihilatorLP
open Verso.Genre Manual InlineLean

#doc (Manual) "Polynomial schemes and annihilators" =>
%%%
tag := "polynomials"
%%%

This chapter follows Chapter 5 of the thesis. For codes in P-polynomial
(metric) schemes it covers the orthogonal polynomials and the sum polynomials, with
their zeros and Gaussian quadrature (Theorems 5.1–5.4), the MacWilliams inequality
(5.5), the characterization of P-polynomial schemes as metric schemes (5.6), the
Hamming bound, the Lloyd theorem and the distance distribution of perfect codes
(5.7, 5.8), and the distribution matrix of a code (5.9–5.15). For designs
in Q-polynomial schemes it covers the Krein characterization (5.16), the strength
read off the characteristic matrices (5.18), the Rao–Wilson and absolute bounds with
the characterization and inner distribution of tight designs (5.19–5.22), the
annihilator coefficients (5.23), regularity (5.24), the subscheme theorem
(5.25) and its eigenmatrix (5.26), and the ideal characterization (5.17).

# Polynomial presentations

{docstring Delsarte.PolynomialTheory.Presentation}

The presentation specifies distinct nonnegative nodes, a distinguished zero
node, and nonzero polynomials of the exact prescribed degrees. The nonzero
condition matters for the zeroth polynomial: `natDegree` alone assigns zero
to the zero polynomial as well as to nonzero constant polynomials.

The matrix argument is explicit. Constructing a presentation for the eigenmatrix
of a particular scheme is a separate obligation. Orthogonality is not silently
included among the presentation's fields.

# Orthogonal polynomials of a scheme

A symmetric scheme with $`n` classes is *P-polynomial* when there are distinct
nonnegative numbers $`z_0 = 0, z_1, \ldots, z_n` and polynomials $`\Phi_k` of
degree exactly $`k` with $`\Phi_k(z_i) = P_k(i)`. In Lean this is a presentation
of the eigenmatrix `D.P`; a Q-polynomial structure is a presentation of `D.Q`.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.PPolynomial}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.QPolynomial}

Theorem 5.1 is a reformulation of the orthogonality relations of Theorem 2.3:
the $`\Phi_k` are orthogonal for the weight $`w(z_i) = \mu_i`, with norms
$`\sigma_k^2 = |X| v_k`, and they satisfy the normalization
$`\Phi_k(0) = \sigma_k^2 / \sigma_0^2`.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.PPolynomial.orthogonal}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.PPolynomial.eval_zero}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.QPolynomial.orthogonal}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.QPolynomial.eval_zero}

A basic tool used repeatedly below is the triangular basis property: since
$`\deg \Phi_k = k`, the polynomials $`\Phi_0, \ldots, \Phi_d` span all
polynomials of degree at most $`d`.

{docstring Delsarte.PolynomialTheory.Presentation.exists_coeffs}

# Sum polynomials

The sum polynomials $`\Psi_k = \Phi_0 + \cdots + \Phi_k` have a
*reproducing property*: for every polynomial $`g` of degree at most $`k`,
$`\sum_i \mu_i \Psi_k(z_i) g(z_i) = |X| g(0)`. Indeed, expand $`g` in the basis
$`\Phi_l` and use Theorem 5.1; the value $`\Phi_l(0) = v_l` appears on both sides.
Applying it to $`g = z \Psi_j` with $`j < k` gives zero, because $`z_0 = 0`. So the
sum polynomials are orthogonal for the weight $`z_i \mu_i`, which is Theorem 5.2.
The thesis sketches a proof through a three-term recurrence; the reproducing
property avoids the recurrence altogether and gives the norms as well.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.sum_multiplicity_mul_lloyd_mul}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.lloyd_orthogonal}
{docstring Delsarte.PolynomialTheory.Presentation.sumPoly}
{docstring Delsarte.PolynomialTheory.Presentation.sum_mul_sumPoly_mul}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.lloyd_norm}

# Zeros of the sum polynomials

The general theory of orthogonal polynomials on a finite set gives the zeros.
Let $`p` have degree $`e < N` and be orthogonal, for positive weights on $`N`
distinct nodes, to all polynomials of lower degree. Let $`R` be the set of zeros
of odd multiplicity strictly between the smallest node $`a` and the largest node
$`b`, and $`q = \prod_{r \in R} (z - r)`. Every zero of $`F = pq` in $`(a, b)`
has even multiplicity, so $`F` has constant sign on $`[a, b]`: its factor without
real roots has constant sign by the intermediate value theorem. If $`|R| < e`,
orthogonality forces $`F` to vanish at every node. The interior nodes are then
zeros of multiplicity at least $`2`, which gives $`2N - 2` zeros counted with
multiplicity, more than the degree $`e + |R| \le 2N - 3`. So $`R` has $`e`
elements, and these are all the zeros of $`p`.

{docstring Delsarte.PolynomialTheory.roots_of_orthogonal}
{docstring Delsarte.PolynomialTheory.Presentation.sumPoly_roots}

The zeros $`p_1, \ldots, p_e` support a Gaussian quadrature. With $`L_k` the
Lagrange basis of the zeros, the Christoffel numbers are
$`w_k = \sum_i w_i L_k(z_i)`. Dividing $`f` of degree less than $`2e` by $`p`
leaves a remainder of degree less than $`e`. The quotient is killed by
orthogonality, and the remainder is reproduced by Lagrange interpolation.
Testing the formula on $`L_k` and $`L_k^2` gives uniqueness and positivity.

{docstring Delsarte.PolynomialTheory.christoffel}
{docstring Delsarte.PolynomialTheory.quadrature}
{docstring Delsarte.PolynomialTheory.quadrature_unique}
{docstring Delsarte.PolynomialTheory.christoffel_pos}
{docstring Delsarte.PolynomialTheory.Presentation.sumPoly_quadrature}

The Christoffel numbers have a closed form (5.9). Let $`\psi_0, \ldots, \psi_{e-1}`
be orthogonal of degrees less than $`e`, with norms $`\sigma_j^2`. They span
all polynomials of degree less than $`e`, so the kernel
$`K(x, y) = \sum_j \psi_j(x)\psi_j(y)/\sigma_j^2` reproduces them. Apply the
quadrature to $`K(p_k, \cdot) L_k`, of degree less than $`2e - 1`: the left side
is $`w_k K(p_k, p_k)`, the right side is $`L_k(p_k) = 1`. For sum polynomials,
$`\psi_j = \Psi_j`.

{docstring Delsarte.PolynomialTheory.christoffel_mul_sum}
{docstring Delsarte.PolynomialTheory.Presentation.sumPoly_christoffel}

# The MacWilliams inequality

For a vector $`a` let $`t(a)` be the largest $`t` with
$`a_1 = \cdots = a_t = 0`, and let $`s(a)` count the nonzero entries $`a_i`
with $`i \ge 1`. Theorem 5.5 says $`s(aQ) \ge \lfloor t(a)/2 \rfloor` whenever
$`a_0 \neq 0`. The proof takes the polynomial $`\gamma` vanishing at every
$`z_i` with $`(aQ)_i \neq 0`, expands $`\gamma^2` in the basis $`\Phi_k`, and
pairs it with $`aQ`; if $`\gamma` had too small a degree, the weighted sum
$`\sum_i \mu_i \gamma(z_i)^2` would vanish, forcing $`\gamma` to have more
roots than its degree allows. The Lean proof isolates the purely algebraic
argument first.

{docstring Delsarte.PolynomialTheory.macWilliams_inequality}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.PPolynomial.macWilliams}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.QPolynomial.macWilliams}

# The Hamming bound and perfect codes

Let $`Y` be a code whose distinct points are never in relations
$`1, \ldots, 2e`. The Lloyd polynomial
$`\Psi_e = \Phi_0 + \cdots + \Phi_e` gives a dual certificate
$`\alpha_k = (\Psi_e(z_k) / \Psi_e(0))^2` for the linear program of the
clique bound: since $`\Psi_e^2` has degree at most $`2e`, orthogonality kills
$`(\alpha Q^T)_i` for $`i > 2e`, and its value is
$`|X| / (v_0 + \cdots + v_e)`. This is how the thesis recovers the sphere-packing
bound from linear programming, for every P-polynomial scheme.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.lloyd}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.lloydCertificate}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.dualValue_lloyd_eq_zero}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.dualValue_lloyd_zero}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.hamming_bound}

When the bound is attained, complementary slackness (Theorem 3.4) shows that
$`\Psi_e` vanishes at every $`z_k` with $`(aQ)_k \neq 0`. A nonzero polynomial
of degree $`e` has at most $`e` roots, so the external distance is at most
$`e`, and the MacWilliams inequality gives the reverse inequality.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.lloyd_perfect}

For a perfect code the transformed distribution $`b = aQ` is supported on $`0` and
on the $`e` zeros of $`\Psi_e`. The minimum distance $`2e + 1` makes $`b - \mu`
orthogonal to $`\Phi_0, \ldots, \Phi_{2e}`, so the numbers $`b_i z_i` satisfy the
quadrature formula and are the Christoffel numbers. Inverting $`b = aQ` gives the
distance distribution, which is Theorem 5.8.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.perfect_distribution}

# Metric schemes

For a symmetric scheme put $`\rho(x, y) = k` when $`(x, y) \in R_k`. The scheme
is *metric* when $`\rho` is a distance and every pair at distance $`k \ge 1` has
a point at distance $`1` from the first and $`k - 1` from the second; then
$`\rho` is the path distance of the graph $`(X, R_1)`.

{docstring Delsarte.AssociationScheme.IsMetric}

In a metric scheme a neighbour of $`x` cannot be farther than $`k + 1` from a
point at distance $`k`, and the nondegeneracy condition supplies a neighbour one
step closer. In terms of intersection numbers this reads
$`p_{1,k}^{(m)} = 0` for $`m > k + 1` and $`p_{1,k}^{(k+1)} \neq 0`.

{docstring Delsarte.AssociationScheme.IsMetric.intersection_one_eq_zero}
{docstring Delsarte.AssociationScheme.IsMetric.intersection_one_succ_ne_zero}

The eigenvalue relation $`P_1(u) P_k(u) = \sum_m p_{1,k}^{(m)} P_m(u)` then
expresses $`P_{k+1}(u)` as a polynomial of degree $`k + 1` in $`P_1(u)`, and the
nodes $`z_u = v_1 - P_1(u)` are nonnegative (by $`|P_1(u)| \le v_1`) and
distinct (because $`P` is invertible).

{docstring Delsarte.AssociationScheme.IsMetric.exists_poly}
{docstring Delsarte.AssociationScheme.IsMetric.nonempty_pPolynomial}

Conversely, in a P-polynomial scheme $`\Phi_1` has degree one, so
$`P_1(u) = v_1 + b z_u` with $`b \neq 0`. Expanding
$`(v_1 + b z) \Phi_k(z)` in the basis $`\Phi_0, \ldots, \Phi_{k+1}` and
comparing with the eigenvalue relation (the columns of $`P` are linearly
independent) recovers exactly the two intersection-number conditions above.
These imply nondegeneracy directly, and the triangle inequality by induction on
the distance.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.PPolynomial.P_one_affine}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.PPolynomial.intersection_one}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.PPolynomial.isMetric}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.isMetric_iff_nonempty_pPolynomial}

With Theorem 5.6 the results of the previous section apply to every metric
scheme.

{docstring Delsarte.AssociationScheme.IsMetric.hamming_bound}
{docstring Delsarte.AssociationScheme.IsMetric.lloyd_perfect}

# The distribution matrix of a code

For a code $`Y` the distribution matrix has entries
$`B(x, i) = |\{y \in Y : \rho(x, y) = i\}|`. Let $`L` be the set of indices
$`k \ge 1` with $`(aQ)_k \neq 0`, where $`a` is the distance distribution; its
size $`r` is the *external distance*.

{docstring Delsarte.AssociationScheme.externalSet}

Theorem 5.9 uses the polynomial $`z^m \prod_{i \in L} (z - z_i)` of degree
$`m + r`. Its coefficients $`\beta` in the basis $`\Phi_k` satisfy
$`\sum_k \beta_k B(x, k) = \delta_{0m}` for every point $`x`: pairing
$`\beta` with a row of $`B` amounts to evaluating the polynomial at the nodes
where $`B(x) Q` can be nonzero (Theorem 3.3), and it vanishes at all of them
except possibly $`z_0 = 0`. The coefficients depend only on $`a`.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.sum_mul_outer}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.exists_outer_relation}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.outer_row_eq}

With $`m = 0` the relation forbids a row whose first $`r + 1` entries vanish,
which is Theorem 5.10: the true covering radius is at most $`r`.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.exists_mem_le_external}
{docstring Delsarte.AssociationScheme.IsMetric.exists_mem_le_external}

If $`x` is at distance $`j` from the code and $`j \le d - r` or $`j = r`, the
triangle inequality fixes the first $`r` entries of $`B(x)`; Theorem 5.9 then
fixes the whole row. This gives Theorems 5.11–5.13.

{docstring Delsarte.AssociationScheme.IsNearest}
{docstring Delsarte.AssociationScheme.IsMetric.outer_row_eq_of_nearest}
{docstring Delsarte.AssociationScheme.IsMetric.regular}
{docstring Delsarte.AssociationScheme.IsMetric.completelyRegular}

Finally the spheres of radius $`r` cover $`X` and those of radius $`e` are
disjoint, which is Theorem 5.14. Equality on either side means that $`Y` is a
perfect code. Equality on the right forces disjoint spheres of radius $`r`; the
Lean proof finds a common point of two spheres by walking along a geodesic.

{docstring Delsarte.AssociationScheme.IsMetric.exists_between}
{docstring Delsarte.AssociationScheme.IsMetric.card_sphere}
{docstring Delsarte.AssociationScheme.IsMetric.sphere_bounds}
{docstring Delsarte.AssociationScheme.IsMetric.minDistGt_of_covering_eq}
{docstring Delsarte.AssociationScheme.IsMetric.covering_eq_of_packing_eq}

The relation of Theorem 5.9 with $`m = 0` reads $`\sum_k \beta_k B(x, k) = 1`,
where the $`\beta_k` are the components of the minimal polynomial. Take a point
$`x` at distance $`k` from a codeword $`y`, with $`k + r < d`. Any other codeword
within distance $`r` of $`x` would be within distance $`d - 1` of $`y`, so the
row $`B(x)` restricted to $`0, \ldots, r` is the unit vector at $`k`, and
$`\beta_k = 1`. This is part (i) of Theorem 5.15.

{docstring Delsarte.AssociationScheme.IsMetric.coeff_eq_one}
{docstring Delsarte.AssociationScheme.IsMetric.minimalPolynomial_coeff}

Parts (ii) and (iii) come from linear programming. Every code is a design for the
spectral indices outside $`L`, so $`b = |Y|^{-1} a Q` is a program of $`(P, M)`,
$`M = \{0\} \cup L`, with value $`|X| / |Y|`. The minimal polynomial vanishes on
$`L` and takes the value $`|X| / |Y|` at $`z_0`. When its components are
nonnegative, $`\beta / \beta_0` is a dual program with value
$`|X| / (\beta_0 |Y|)`. Weak duality gives $`\beta_0 \le 1`. Complementary
slackness turns $`\beta_0 = 1` into $`a_1 = \cdots = a_r = 0`. Lemma 3.6 bounds
every $`\beta_k` by $`1`, and, because $`p_{r, d-r}^{(d)} > 0` in a metric scheme,
shows that $`\beta_{d-r} \neq 1`.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.exists_minimalPolynomial}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.minimalPolynomial_lp}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.minimalPolynomial_eq_one_iff}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.minimalPolynomial_coeff_ne_one}

# The Krein characterization of Q-polynomial schemes

The dual of Theorem 5.6 replaces intersection numbers by Krein parameters, the
structure constants of the entrywise product of the columns of $`Q`. The thesis
leaves the proof to the reader as "quite similar"; the Lean proof follows the
same two steps. A new ingredient is the symmetry of $`\mu_k q_{i,j}^{(k)}` in all
three indices, which turns the upper bound $`k \le i + j` into the lower bound
$`|i - j| \le k`.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.KreinConditions}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.multiplicity_mul_krein}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.QPolynomial.kreinConditions}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.KreinConditions.nonempty_qPolynomial}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.nonempty_qPolynomial_iff}

Theorem 5.17 gives a second characterization, in terms of the algebra alone. Fix
distinct numbers $`z_0, \dots, z_n`. A polynomial $`f` of degree at most $`n`
gives the matrix $`D^{(f)} = \sum_i f(z_i) D_i`, and the matrix product turns
$`\mathbb{R}_n[z]` into an algebra.

{docstring Delsarte.AssociationScheme.polyMat}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.DegreeIdeal}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.IsQPolynomialWrt}

Let $`\varphi_j` be the polynomial that interpolates $`Q_j(z_i)`. Then
$`D^{(\varphi_j)} = |X| J_j`. Under the degree condition, if $`D^{(f)}` has a
nonzero component on $`J_j`, then $`J_j` lies in the ideal $`A_d` of
polynomials of degree at most $`d = \deg f`. So $`A_d` is spanned by the
$`\varphi_j` of degree at most $`d`. A dimension count shows that exactly
$`d + 1` of them qualify, so the degrees of the $`\varphi_j` are a permutation
of $`0, \dots, n`.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.isQPolynomialWrt_of_degreeIdeal}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.degreeIdeal_of_isQPolynomialWrt}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.isQPolynomialWrt_iff}

# Designs in Q-polynomial schemes

In a Q-polynomial scheme a nonempty subset $`Y` is a $`\tau`-design when
$`(aQ)_1 = \cdots = (aQ)_\tau = 0`. The theory of designs mirrors the theory of
codes, with $`P` and $`Q` exchanged. The Wilson polynomial
$`\Psi_e = \Phi_0 + \cdots + \Phi_e` plays the part of the Lloyd polynomial,
and its square gives a certificate for the design linear program of Theorem 3.11.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.wilson}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.wilsonCertificate}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.strengthSet}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.rao_wilson}

The maximum strength of a design is visible in its characteristic matrices
$`H_k` (Section 3.5). By Theorem 3.15, $`H_i^T H_j = \delta_{ij} |Y| I` exactly
when $`q_{i,j}^{(k)} (aQ)_k = 0` for all $`k \neq 0`. The Krein conditions say
that $`q_{i,j}^{(k)}` vanishes for $`k > i + j` and not for $`k = i + j`. So
$`Y` is a $`2e`-design exactly when $`H_0, \ldots, H_e` are pairwise orthogonal
with $`H_i^T H_i = |Y| I`, and a $`2e`-design has strength $`2e + 1` exactly when
$`H_i^T H_{e+1} = 0` for every $`i \le e`.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.GramOrth}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.isDesign_two_mul_iff}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.isDesign_two_mul_add_one_iff}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.maxStrength}

In the opposite direction, the annihilator polynomial
$`\prod_{i} (z - z_i)`, over the classes $`i \neq 0` that occur in $`Y`, has
degree $`s` (the degree of $`Y`). Its expansion in the basis $`\Phi_k` combines
the restricted idempotents $`E_k|_Y`, $`k \le s`, into a nonzero multiple of the
identity matrix of $`Y`. Since $`E_k` has rank $`\mu_k`, this gives the absolute
bound.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.degreeSet}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.absolute_bound}

When a design attains the Rao–Wilson bound, complementary slackness forces the
Wilson polynomial to vanish at the nodes of the classes that occur, so the degree
is at most $`e`. The MacWilliams inequality gives the reverse inequality, and
both bounds are attained: the design is *tight*.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.tight_of_rao_wilson_eq}

For the converse, write the annihilator identity with the characteristic matrices:
$`\sum_{k \le s} \alpha_k H_k H_k^T = |Y| I`, which is (5.44). When
$`|Y| = \mu_0 + \cdots + \mu_s`, the matrix $`G_s = [H_0, \ldots, H_s]` is
square, so $`G_s \Gamma G_s^T = |Y| I` can be turned around into
$`\Gamma G_s^T G_s = |Y| I`. The trace of the block $`H_k^T H_k` is
$`|Y| \mu_k`, which forces $`\alpha_k = 1`, so $`G_s^T G_s = |Y| I` and $`Y` is a
$`2s`-design by Theorem 5.18. The thesis uses Lemma 3.6 for $`\alpha_k \le 1`;
the trace argument makes that step unnecessary.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.exists_idempotent_comb}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.sum_charMat_mul_transpose}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.gramOrth_of_absolute_eq}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.isDesign_of_absolute_eq}

The same matrices control the annihilator polynomial of any design. For a
$`t`-design of degree $`s` and $`k \le t - s`, the Krein conditions give
$`H_k^T H_j = \delta_{kj} |Y| I` for all $`j \le s`. Multiplying (5.44) by
$`H_k^T` on the left and $`H_k` on the right leaves $`\alpha_k = 1`, which is part
(i) of Theorem 5.23.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.annihilator_coeff_eq_one}

Parts (ii) and (iii) are the duals of those of Theorem 5.15. The inner
distribution is a program of the clique problem $`(Q, \{0\} \cup M)` with value
$`|Y|`, and the annihilator polynomial gives a dual program. In part (iii) the
Krein condition $`q_{s, t+1-s}^{(t+1)} \neq 0` takes the place of the
intersection number.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.exists_annihilator}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.annihilator_lp}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.annihilator_eq_one_iff}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.annihilator_coeff_ne_one}

Theorem 5.24 is the dual of Theorem 5.12. The row $`B(x)` of a point
$`x \in Y` lives on the $`s + 1` classes that occur in $`Y`, and the design
conditions give $`\sum_i B(x, i) \Phi_k(z_i) = |Y| \delta_{0k}` for
$`k \le s - 1`. The difference of two rows is orthogonal to every polynomial of
degree at most $`s - 1`. Testing it against $`\prod_{w \neq v} (z - z_w)`
isolates each entry, so all rows agree.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.design_regular}

The dual argument gives the inner distribution of a tight design (Theorem 5.22).
The zeros of the Wilson polynomial are exactly the nodes of the $`e` classes that
occur in $`Y`, and $`a_i z_i` is proportional to the Christoffel number of $`z_i`.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.tight_distribution}

# Designs that carry a scheme

Theorem 5.25 says that a design $`Y` of degree $`s` and strength at least
$`2s - 2` in a Q-polynomial scheme is itself an association scheme. Its relations
are the classes of $`X` that occur between points of $`Y`, together with the
identity. The relation indices are the following subtype.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SubIdx}

By Theorem 5.18 the strength gives $`H_k^T H_l = \delta_{kl} |Y| I` for
$`k, l \le s - 1`. So the matrices $`J_k = |Y|^{-1} H_k H_k^T` for $`k < s`,
together with $`J_s = I - \sum_{k<s} J_k`, are mutually orthogonal idempotents.
The idempotent $`J_s` is nonzero: otherwise the Wilson polynomial
$`\Psi_{s-1}`, of degree $`s - 1`, would vanish at the $`s` nodes of the classes
in $`Y`.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.subIdem_mul}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.subIdem_ne_zero}

By Theorem 3.13 each $`J_k` is a combination of the restricted adjacency matrices.
These span a space of dimension at most $`s + 1`, and the $`s + 1` independent
idempotents span it. Hence the space is a commutative algebra, and the converse of
Theorem 2.1 gives the scheme.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.span_subIdem}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.subscheme}

The idempotents $`J_k` are therefore the primitive idempotents of the subscheme,
and their expansions in the restricted adjacency matrices give its second
eigenmatrix (Corollary 5.26). For $`k < s` the coefficients are the values
$`\Phi_k(z_{i_v})`. For $`J_s` they are $`\alpha(z_{i_v}) - \Psi_{s-1}(z_{i_v})`,
where the annihilator polynomial $`\alpha` takes the value $`|Y|` at $`z_0 = 0`
and vanishes at the other nodes of $`Y`. So the subscheme is Q-polynomial.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.designAnnihilator}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.subscheme_eigenmatrix}

# Annihilators

{docstring Delsarte.PolynomialTheory.annihilator}
{docstring Delsarte.PolynomialTheory.annihilator_eval_zero}
{docstring Delsarte.PolynomialTheory.annihilator_eval_mem}

The root theorem requires a nonzero node. At node zero, the factor in the
product equals one, so that node would not supply a root. This distinction
is checked in the theorem's hypotheses.

# The entrywise identity

{docstring Delsarte.PolynomialTheory.annihilator_kernel}

For a diagonal pair, the polynomial is evaluated at zero and gives the
normalizing scalar. For a distinct pair, the node is a specified nonzero
root and the value is zero. Matrix extensionality converts these two cases
to the scalar identity matrix.

This is the entrywise step underlying original Theorem 5.20. The characteristic
matrices, coefficient expansion, and rank argument are not assumed or claimed
by the current entrywise theorem.
