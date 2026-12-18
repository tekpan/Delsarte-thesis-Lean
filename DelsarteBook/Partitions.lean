import VersoManual
import Delsarte.AssociationScheme.Converse
import Delsarte.AssociationScheme.MatrixPartitions
import Delsarte.AssociationScheme.TranslationDuality
open Verso.Genre Manual InlineLean
open Delsarte

#doc (Manual) "Algebras and partitions of orthogonal matrices" =>
%%%
tag := "partitions"
%%%

This chapter covers the converse direction of original Theorem 2.1 and the
correspondence of Section 2.6.1 between association schemes and partitions of
orthogonal matrices. Everything is over the reals, which is the setting of
symmetric schemes.

# From an algebra to a scheme

Suppose a function $`r : X \times X \to I` partitions the ordered pairs into
relations, with relation $`0` the diagonal (axiom A1) and with every relation's
inverse again a relation (axiom A2). If the adjacency matrices $`D_i` span a
commutative algebra, then $`D_i D_j = \sum_k c_k D_k`. Since the $`D_k` have
disjoint supports, the entry of the right side at $`(x, y)` is the single
coefficient $`c_{r(x, y)}`. The entry of the left side counts the points $`z`
with $`r(x, z) = i` and $`r(z, y) = j`. So that count depends only on the
relation of $`(x, y)`, which is axiom A3.

{docstring Delsarte.relAdj}
{docstring Delsarte.count_eq_of_mem_span}
{docstring Delsarte.AssociationScheme.ofAlgebra}
{docstring Delsarte.isScheme_iff_algebra}

The thesis assumes instead that the algebra consists of normal matrices, and
derives A2 from that through a basis of Hermitian matrices. That step is not
formalized here.

# Block idempotents

Let $`S : X \times X'` be a real matrix with $`S S^T = S^T S = |X| I`, and let
$`\sigma` partition the columns into blocks $`S_k`. The matrices
$`J_k = |X|^{-1} S_k S_k^T` are orthogonal idempotents summing to $`I`, and the
trace of $`J_k` is the number of columns in the block.

{docstring Delsarte.MatrixPartition.blockIdem}
{docstring Delsarte.MatrixPartition.blockIdem_mul}
{docstring Delsarte.MatrixPartition.sum_blockIdem}
{docstring Delsarte.MatrixPartition.trace_blockIdem}

The value map $`f(x, y) = (J_k(x, y))_k` sorts the pairs of points into
relations, one for each value. Each $`J_k` is constant on these relations, so it
is a combination of their adjacency matrices (original (2.37)). As the $`J_k` are
linearly independent, there are at least as many relations as blocks, which is
original Lemma 2.5.

{docstring Delsarte.MatrixPartition.value}
{docstring Delsarte.MatrixPartition.blockIdem_eq_sum}
{docstring Delsarte.MatrixPartition.card_le_card_values}

# Symmetric partitions give schemes

When there are exactly as many relations as blocks, the span of the relations'
adjacency matrices and the span of the $`J_k` have the same dimension, and one
contains the other, so they are equal. The second span is a commutative algebra
because the $`J_k` are orthogonal idempotents. The sum identity
$`\sum_k J_k(x, y) = \delta_{x, y}` (original (2.38)) separates diagonal from
off-diagonal pairs, so if $`f(x, x)` is constant, the diagonal is a single
relation. The algebra criterion of the first section then produces a scheme.
This is original Theorem 2.7, and since $`S` is real the scheme is symmetric.

{docstring Delsarte.MatrixPartition.sum_value}
{docstring Delsarte.MatrixPartition.exists_scheme}

# Schemes give symmetric partitions

Conversely, the blocks of a spectral frame of a symmetric scheme assemble into an
orthogonal matrix whose column partition is symmetric of type $`(n, n)`, and whose
relations are those of the scheme. The key facts are that the columns of $`S_k`
lie in the $`k`-th eigenspace, so different blocks are orthogonal, and that the
value map is $`f(x, y)_k = Q_k(r(x, y)) / |X|`, whose rows are distinct because
$`Q` is invertible. This is original Theorem 2.6.

{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.toMatrix}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.projection_mul_mat}
{docstring Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame.partition_of_scheme}

# Duality of translation schemes

Theorem 2.9 gives a dual for every association scheme on a finite Abelian group
that is invariant under translation. The characters are common eigenvectors:
class $`i` acts on $`\chi` by $`\lambda_i(\chi) = \sum_{u \in X_i} \chi(u)`,
and the fibres of $`\chi \mapsto (\lambda_i(\chi))_i` are the eigenspaces.

{docstring Delsarte.AssociationScheme.Translation.IsTranslationInvariant}
{docstring Delsarte.AssociationScheme.Translation.acts_relAdj}
{docstring Delsarte.AssociationScheme.Translation.natCard_range_lam}

The dual relations live on the characters, with $`\chi` and $`\psi` related
by the eigenspace containing $`\psi - \chi`. The roles exchange: evaluation at
a point $`x` is now a common eigenvector. Its eigenvalue only depends on the
relation of $`x` to $`0`, so the interpolation criterion of Lemma 6.9 applies
again.

{docstring Delsarte.AssociationScheme.Translation.dualRel}
{docstring Delsarte.AssociationScheme.Translation.acts_dualRel}
{docstring Delsarte.AssociationScheme.Translation.exists_coeff}
{docstring Delsarte.AssociationScheme.Translation.dual_isScheme}
{docstring Delsarte.AssociationScheme.Translation.dualRel_add}
{docstring Delsarte.AssociationScheme.Translation.sum_lam_mul_mu}
