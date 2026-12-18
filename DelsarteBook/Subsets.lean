import VersoManual
import Delsarte.AssociationScheme.Subsets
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
