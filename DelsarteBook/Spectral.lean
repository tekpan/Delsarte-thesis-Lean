import VersoManual
import Delsarte.AssociationScheme.Orthogonality
import Delsarte.AssociationScheme.CanonicalSpectrum
import Delsarte.AssociationScheme.ComplexSpectrum
import Delsarte.AssociationScheme.Complex.Orthogonality
open Verso.Genre Manual InlineLean
open Delsarte

#doc (Manual) "Eigenmatrices of a symmetric scheme" =>
%%%
tag := "spectral"
%%%

This chapter covers original Sections 2.2 and 2.3 for *symmetric* schemes, where
every relation is its own inverse. Then all adjacency matrices are real symmetric
and commute, so they can be diagonalized simultaneously over the reals. The
complex primitive idempotent construction and eigenmatrix inverse identities also
hold for arbitrary commutative schemes; the remaining orthogonality and Krein
results below are presently formalized for symmetric schemes.

Notation. $`X` is the finite set of points, $`A_0 = I, A_1, \dots, A_n` are the
adjacency matrices, $`v_i` are the valencies, and $`J` is the all-one matrix.

# The Bose–Mesner algebra

The linear span of the adjacency matrices is closed under multiplication, by the
intersection-number formula $`A_i A_j = \sum_k p_{ij}^k A_k`. It is a commutative
algebra of dimension $`n + 1`, the *Bose–Mesner algebra* of the scheme.

{docstring Delsarte.AssociationScheme.boseMesner}
{docstring Delsarte.AssociationScheme.boseMesner_finrank}
{docstring Delsarte.AssociationScheme.boseMesner_commute}
{docstring Delsarte.AssociationScheme.IsSymmetric}
{docstring Delsarte.AssociationScheme.boseMesner_isSymm}

# Primitive idempotents

Original Theorem 2.2 asserts that the Bose–Mesner algebra has a basis of
$`n + 1` pairwise orthogonal idempotents $`E_0, \dots, E_n` with
$`E_0 = |X|^{-1} J`. We record such a system as a structure, so that the same
theorems apply to any explicit construction (for instance the Hamming idempotents
of {ref "hamming"}[the Hamming chapter]).

{docstring Delsarte.AssociationScheme.SpectralData}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData}

For a symmetric scheme, the real system exists. The library proves this from the
scheme axioms: the adjacency matrices are simultaneously diagonalizable, the
distinct joint eigenvalue patterns index the projections onto the joint
eigenspaces, and a dimension count shows there are exactly $`n + 1` of them.

{docstring Delsarte.exists_joint_eigenbasis}
{docstring Delsarte.AssociationScheme.canonicalSpectralData}

For arbitrary commutative schemes, the Bose–Mesner algebra is closed under
conjugate transposition. The commuting Hermitian parts of its adjacency
matrices admit a common orthonormal eigenbasis over the complex numbers.
The same joint spectral interpolation gives the complex primitive idempotents,
with no relation-symmetry hypothesis.

{docstring Delsarte.AssociationScheme.exists_complex_adjacency_eigenbasis}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData}
{docstring Delsarte.AssociationScheme.complexCanonicalSpectralData}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.projection_atomic}

# The two eigenmatrices

Since the $`E_j` form a basis of the algebra, there are unique coefficients with

$$`A_i = \sum_j P_i(j) E_j, \qquad |X| E_j = \sum_i Q_j(i) A_i.`

The number $`P_i(j)` is the eigenvalue of $`A_i` on the range of $`E_j`. In
Lean, `D.P j i` is $`P_i(j)` and `D.Q i j` is $`Q_j(i)`, matching the thesis
convention in which the $`k`th column of a matrix is indexed by $`k`.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.P}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.P_expansion}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.adjacency_mul_projection}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.P_mul_Q}

Taking the $`(x, y)` entry of the second expansion gives the entry formula
(2.17): $`E_j(x, y) = Q_j(r(x, y)) / |X|`, where $`r(x, y)` is the relation
index of the pair.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.projection_apply}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.projection_apply}

# Multiplicities

The multiplicity $`\mu_j` is the trace of $`E_j`. Since $`E_j` is idempotent,
the trace equals the rank, that is, the dimension of the $`j`th eigenspace.
Reading off diagonal entries and row sums gives the principal row and column.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.multiplicity}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.multiplicity_eq_rank}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.Q_principal}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.P_principal}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.multiplicity_pos}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.multiplicity_eq_rank}

# The orthogonality relations

Compute the trace of $`A_i E_j` in two ways. On the one hand it is
$`P_i(j) \mu_j`, because $`A_i E_j = P_i(j) E_j`. On the other hand, by the
entry formula, it is $`|X|^{-1} \sum_{x, y} A_i(x,y) Q_j(r(x,y)) = v_i Q_j(i)`.
This gives the fundamental relation (2.25),

$$`\mu_j P_i(j) = v_i Q_j(i),`

and, combined with $`PQ = |X| I`, both orthogonality relations of original
Theorem 2.3.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.multiplicity_mul_P}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.orthogonality_P}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.orthogonality_Q}

Two further consequences are used later. The intersection numbers are determined
by the first eigenmatrix (2.19), and the entries of the eigenmatrices are bounded
by the principal row and column (2.29). The second fact is the Cauchy–Schwarz
inequality applied to the entry formula, using that $`E_k` is positive
semidefinite.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.P_mul_P}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.abs_Q_le}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.abs_P_le}

# Krein parameters

The Bose–Mesner algebra is also closed under the entrywise (Hadamard) product
$`\circ`, because each $`A_i` is a zero-one matrix and $`A_i \circ A_j = \delta_{ij} A_i`.
The *Krein parameters* $`q_{ij}^k` are the structure constants of this second
product in the basis of idempotents:

$$`|X| \, E_i \circ E_j = \sum_k q_{ij}^k E_k.`

Original Lemma 2.4 states that they are nonnegative. The proof is the Schur
product theorem: the Hadamard product of positive semidefinite matrices is
positive semidefinite, and $`q_{ij}^k \mu_k` is the trace of the product of
$`E_k` with such a matrix. Mathlib provides the Schur product theorem as
`Matrix.PosSemidef.hadamard`.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.krein}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.hadamard_projection}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.krein_nonneg}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.krein_zero}

*Exercise.* Show that $`q_{ij}^0 = \delta_{ij} \mu_i` and compare with
`krein_zero`.

# Nonsymmetric schemes

For a scheme that is not symmetric, the same arguments run over the complex
numbers, with transposes replaced by conjugate transposes. The primitive
idempotents are Hermitian, the eigenmatrices on an inverse relation are complex
conjugates, and the relation (2.25) becomes $`\mu_j P_i(j) = v_i \overline{Q_j(i)}`.
The orthogonality relations of original Theorem 2.3 take the form
$`P^* \Delta_\mu P = |X| \Delta_v` and $`Q^* \Delta_v Q = |X| \Delta_\mu`, and the
Krein parameters are nonnegative real numbers by the same Schur product argument.

{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.P_inverse}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.multiplicity_mul_P}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.orthogonality_P}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.orthogonality_Q}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.norm_Q_le}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.norm_P_le}
{docstring Delsarte.AssociationScheme.ComplexCanonicalSpectralData.krein_nonneg}
