import VersoManual
import Delsarte.Polynomial
import Delsarte.PolynomialSchemes.Basic
open Verso.Genre Manual InlineLean

#doc (Manual) "Polynomial schemes and annihilators" =>
%%%
tag := "polynomials"
%%%

This chapter follows Chapter 5 of the thesis. It formalizes polynomial
presentations of the eigenmatrices, the orthogonality of the resulting
polynomials (Theorem 5.1), the MacWilliams inequality (Theorem 5.5), the Hamming
bound and the generalized Lloyd theorem for P-polynomial schemes (Theorem 5.7),
and the elementary annihilator identity behind Theorem 5.20. The three-term
recurrence, the sum polynomials and their zeros, Gaussian quadrature, the metric
characterization and the tight-design rank bounds still require proofs.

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
