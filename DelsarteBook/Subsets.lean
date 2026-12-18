import VersoManual
import Delsarte.AssociationScheme.Subsets
import Delsarte.AssociationScheme.CharacteristicMatrices
import Delsarte.AssociationScheme.OptimalPrograms
import Delsarte.StrongDuality
import Delsarte.AssociationScheme.Complex.Subsets
import Delsarte.AssociationScheme.Complex.CharacteristicMatrices
open Verso.Genre Manual InlineLean
open Delsarte

#doc (Manual) "Outer distributions, cliques and crowns" =>
%%%
tag := "subsets"
%%%

This chapter continues original Chapter 3 for symmetric schemes, using the
spectral system of {ref "spectral"}[the previous chapter]. Given a nonempty subset
$`Y \subseteq X`, its *inner distribution* $`a_i = |Y|^{-1} |R_i \cap Y^2|`
records how pairs inside $`Y` are distributed among the relations. Its *outer
distribution* is the $`X \times (n+1)` matrix

$$`B(x, i) = |\{ y \in Y : (x, y) \in R_i \}|,`

which records, for every point of the whole space, how $`Y` looks from that point.

{docstring Delsarte.AssociationScheme.outerDistribution}

# The Gram matrix of the outer distribution

The columns of $`B` are the vectors $`A_i \chi_Y`. Their inner products are
quadratic forms $`\chi_Y^\top A_i A_k \chi_Y`, and expanding $`A_i A_k` in the
idempotents expresses everything through the transformed inner distribution
$`(aQ)_j = \sum_i a_i Q_j(i)`.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.outer_gram_apply}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.outer_gram}

Original Theorem 3.1 is the identity
$`B^\top B = |Y| |X|^{-1} P^\top \operatorname{diag}(aQ) P`. Since $`P` is
invertible, the rank of $`B` is the number of nonzero entries of $`aQ`
(original Corollary 3.2). In particular the number of distinct "views" of $`Y`
from the points of $`X` is controlled by the support of $`aQ`.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.isUnit_det_P}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.rank_outerDistribution}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.norm_sq_outer_mul_Q}

The last identity, original (3.7), gives a second proof that $`aQ \ge 0`: the
left-hand side is a sum of squares.

# Programs are bounded

Delsarte calls a vector $`b` with $`b_0 = 1`, $`b \ge 0` and $`bQ \ge 0` a
*program*. Original Lemma 3.5 bounds every program entrywise by the valencies,
which is what makes the LP problem of the next chapter have a finite optimum.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.program_Q_le_valency}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.program_P_le_multiplicity}

The proof uses the identity $`\sum_k (v_i - P_i(k)) (bQ)_k = |X| (v_i b_0 - b_i)`
together with $`|P_i(k)| \le v_i` from the orthogonality chapter.

# The clique–coclique bound

Let $`M` and $`M'` be sets of relation indices that meet only in $`0`. If $`Y`
uses only relations in $`M` and $`Z` only relations in $`M'`, then
$`|Y| \cdot |Z| \le |X|` (original Theorem 3.9). For instance, in the Hamming
scheme a code of minimum distance $`2e + 1` and a set of words of mutual distance
at most $`2e` satisfy this inequality.

{docstring Delsarte.AssociationScheme.IsClique}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.sum_transform_mul_transform_div}
{docstring Delsarte.AssociationScheme.clique_coclique_bound}

The key identity pairs the two transformed distributions:
$`\sum_k (aQ)_k (bQ)_k / \mu_k = |X| \sum_i a_i b_i / v_i`. Because $`M \cap M' = \{0\}`,
only $`i = 0` contributes on the right, giving $`|X|`. On the left, all terms are
nonnegative and the $`k = 0` term is $`|Y| |Z|`.

# The Elias averaging argument

A *crown* $`C_L(e)` is the set of points whose relation to a centre $`e` lies in
$`L`; in the Hamming scheme with $`L = \{0, \dots, r\}` it is a ball. Averaging
$`|Y \cap C_L(x)|` over all centres $`x` shows that some crown contains at least
the average density of $`Y` (original Theorem 3.7). This is the combinatorial
step behind the Elias bound in coding theory.

{docstring Delsarte.AssociationScheme.crown}
{docstring Delsarte.AssociationScheme.card_crown}
{docstring Delsarte.AssociationScheme.sum_card_inter_crown}
{docstring Delsarte.AssociationScheme.elias}

# Optimal programs and the dual coefficients

The value of a dual program minus the value of a primal program is a sum of
nonnegative terms, the complementary slackness terms (3.15) and (3.16). Hence
two programs have equal value exactly when all those terms vanish (the second
half of original Theorem 3.4). The existence of optimal programs, which needs
strong duality, is not formalized.

{docstring Delsarte.LinearProgramming.duality_gap}
{docstring Delsarte.LinearProgramming.slackness_of_optimal}
{docstring Delsarte.LinearProgramming.optimal_of_slackness}

Original Lemma 3.6 bounds the coefficients of an optimal dual program. The proof
evaluates $`\sum_u b_u (\sum_i \beta_i A_i(u)) A_j(u)` in two ways. Slackness
kills every term with $`u \ne 0`, leaving $`\gamma A_j(0)`. Expanding
$`A_i(u) A_j(u)` with the structure constants of the scheme instead gives a sum
of nonnegative terms, one of which is $`A_j(0) \beta_j \gamma`. For $`A = P`
the structure constants are the intersection numbers. For $`A = Q` they are the
Krein parameters, which are nonnegative by Lemma 2.4.

{docstring Delsarte.LinearProgramming.dual_coeff_le_one}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.dual_coeff_le_one_P}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.dual_coeff_le_one_Q}

# Strong duality

Original Theorem 3.4 says that the problem $`(A, M)` and its dual $`(A, M)'`
both have extremal programs, and that the maximum of $`g` equals the minimum of
$`\gamma`. The proof here is self-contained. A maximal program exists because
the programs form a compact set: they are closed, and bounded by Lemma 3.5. The
dual is reached through Farkas' lemma, which is derived from Carathéodory's
theorem for cones and the separation theorem for closed convex sets.

{docstring Delsarte.Farkas.farkas}
{docstring Delsarte.LinearProgramming.IsDualProgram}
{docstring Delsarte.LinearProgramming.exists_maximal_program}

Write $`g^*` for the maximal value. Farkas' lemma produces a dual program of
value at most $`g^*` unless some vector $`y \ge 0` separates. If the
coordinate of $`y` belonging to the objective is positive, then $`y` rescales
to a primal program with value above $`g^*`, which is impossible. If that
coordinate vanishes, then $`y` is a recession direction: adding it to a maximal
program gives another program, and the value cannot grow. Weak duality then
closes the gap.

{docstring Delsarte.LinearProgramming.strong_duality}
{docstring Delsarte.LinearProgramming.maximal_eq_minimal}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.strong_duality_Q}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.strong_duality_P}

With strong duality, Lemma 3.6 applies to every pair of extremal programs, and
the clique bound of Theorem 3.8 becomes the optimal value $`g(Q, M)`.

{docstring Delsarte.AssociationScheme.card_le_optimal}

# Characteristic matrices

Original Section 3.5 splits an orthogonal matrix $`S` that diagonalizes the
Bose-Mesner algebra into blocks $`S_k`, one for each eigenspace, normalized by
$`S_k S_k^T = |X| E_k`. We call such a family a spectral frame. Every complete
spectral system has one, by the spectral theorem applied to each $`E_k`.

{docstring Delsarte.AssociationScheme.exists_orthonormal_factor}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.exists_spectralFrame}

The characteristic matrices of a subset $`Y` are the restrictions
$`H_k = S_k|_{Y \times C_k}`. Restricting $`S_k S_k^T = |X| E_k` to $`Y \times Y`
and expanding $`E_k` in the adjacency matrices gives original Theorem 3.13.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.charMat}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.charMat_mul_transpose}

The vector $`H_k^T H_0 = S_k^T \phi_Y` has squared length
$`|X| \phi_Y^T E_k \phi_Y`, which vanishes exactly when $`(aQ)_k` does. This is
original Theorem 3.12.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.isDesign_iff_charMat}

For Lemma 3.14, the squared Frobenius norm of $`H_i^T H_j` is the trace of
$`(H_i H_i^T)(H_j H_j^T)`. That trace is $`|X|^2 \phi_Y^T (E_i \circ E_j) \phi_Y`,
and the entrywise product expands in the idempotents with the Krein parameters
as coefficients.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.norm_sq_charMat_mul}

Theorem 3.15 follows by splitting off the term $`k = 0`, where
$`q_{i,j}^{(0)} = \mu_i \delta_{i,j}` and $`(aQ)_0 = |Y|`. For $`i = j` one also
needs $`\operatorname{tr}(H_i^T H_i) = |Y| \mu_i` and that $`S_i` has $`\mu_i`
columns, so that $`\| H_i^T H_i - |Y| I \|^2` collapses to the remaining terms.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.card_col}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.charMat_mul_eq_zero_iff}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.charMat_mul_self_eq_iff}

# Chapter 3 without symmetry

Every result above also holds for commutative schemes that are not symmetric.
The primitive idempotents are then complex Hermitian matrices, and $`Q` is a
complex matrix. The inner distribution is still real, and so is its transform
$`(aQ)_k = |X| \chi^* E_k \chi / |Y|`. This number is nonnegative because
$`E_k` is positive semidefinite.

{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.transform_nonneg}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.transform_eq_zero_iff}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.outer_gram}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.rank_outerDistribution}

The bounds on programs use $`\|P_k(i)\| \le v_i` and $`\|Q_i(k)\| \le \mu_k`,
taking real parts in the identity $`\sum_k (bQ)_k (v_i - P_k(i)) = |X| (v_i - b_i)`.

{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.program_Q_le_valency}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.program_P_le_multiplicity}

The Elias count only needs the number of points in relation $`i` to a fixed
point, which is the valency of the inverse relation, and so equals $`v_i`.

{docstring Delsarte.AssociationScheme.elias_general}

The clique–coclique bound pairs $`aQ` with the conjugate of $`bQ`, using
$`\mu_k P_i(k) = v_i \overline{Q_k(i)}`.

{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.sum_transform_mul_star_div}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.clique_coclique_bound}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.isDesign_iff_projection}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.design_isProgram}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.design_bound}

Characteristic matrices work the same way with a complex spectral frame, using
the conjugate transpose. The entrywise product $`E_i \circ E_j^T` is positive
semidefinite, so its coefficients in the basis $`E_k`, the Hermitian Krein
parameters, are nonnegative. Their value at $`k = 0` is $`\delta_{ij} \mu_i`,
which gives Theorem 3.15 without symmetry.

{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.SpectralFrame.charMat_mul_conjTranspose}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.kreinStar}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.kreinStar_nonneg}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.kreinStar_zero}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.SpectralFrame.norm_sq_charMat_mul}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.SpectralFrame.charMat_mul_eq_zero_iff}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.SpectralFrame.charMat_mul_self_eq_iff}
