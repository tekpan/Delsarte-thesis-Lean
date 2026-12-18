import VersoManual
import Delsarte.Bounds
import Delsarte.AssociationScheme.DesignPrograms
open Verso.Genre Manual InlineLean

#doc (Manual) "Linear programming and the clique bound" =>
%%%
tag := "linear-programming"
%%%

Weak duality is enough to check an upper-bound certificate.
The proof rearranges finite sums and compares nonnegative terms; it does not
invoke an unformalized optimization algorithm.

# The bilinear identity

{docstring Delsarte.LinearProgramming.transform}
{docstring Delsarte.LinearProgramming.dualValue}
{docstring Delsarte.LinearProgramming.pairing_identity}

The two indices have distinct roles: the row index labels a relation and the
column index labels a transformed component. The pairing identity exchanges
these two finite sums.

# Weak duality

{docstring Delsarte.LinearProgramming.weak_duality}

The theorem is stated over an ordered commutative ring. In particular, the
same checked argument applies to rational certificates and real distributions.
The proof first keeps the zeroth nonnegative term of the dual pairing.
The proof then discards every nonpositive off-diagonal term of the primal pairing.
The zeroth coefficient equals one on both sides.

This establishes weak duality. Existence of optimal programs and equality of
primal and dual optima (original Theorem 3.4) are proved, with Farkas' lemma, in
{ref "subsets"}[the chapter on outer distributions].

# Apply the certificate to an actual clique

{docstring Delsarte.AssociationScheme.IsClique}
{docstring Delsarte.AssociationScheme.innerDistribution_eq_zero_of_not_mem}
{docstring Delsarte.AssociationScheme.clique_bound}

The result combines the actual pair counts with spectral nonnegativity and
weak duality. The required spectral data and dual inequalities are visible
hypotheses of the theorem. No feasibility, eigenmatrix, or optimality assumption
is hidden in the phrase “linear-programming bound”. For codes in the Hamming
scheme the spectral data are constructed explicitly, and the bound becomes the
classical Delsarte LP bound with Krawtchouk numbers; see {ref "hamming"}[the Hamming chapter].

# The LP bound for designs

Designs are dual to cliques. If $`Y` is a $`T`-design with inner distribution
$`a`, then $`b = |Y|^{-1} a Q` is a program for the first eigenmatrix with support
outside $`T`, and its objective is $`\sum_j b_j = |X| / |Y|` (original Theorem 3.11).
Weak duality for $`P` then gives a *lower* bound on the size of a design
(original (3.29)).

{docstring Delsarte.AssociationScheme.designDistribution}
{docstring Delsarte.AssociationScheme.design_isProgram}
{docstring Delsarte.AssociationScheme.design_bound}

For the Hamming scheme $`P = Q`, so the design problem for $`T = \{1, \dots, \tau\}`
and the code problem for minimum distance $`\tau + 1` are the same linear
program; see {ref "hamming"}[the Hamming chapter] for the identification of these
designs with orthogonal arrays.
