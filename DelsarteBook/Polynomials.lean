import VersoManual
import Delsarte.Polynomial
open Verso.Genre Manual InlineLean

#doc (Manual) "Polynomial schemes and annihilators" =>
%%%
tag := "polynomials"
%%%

This chapter formalizes the input polynomial presentation and the elementary
annihilator identity. Orthogonality, recurrences, root-location theorems,
quadrature, and the tight-design rank bounds still require proofs.

# Polynomial presentations

{docstring Delsarte.PolynomialTheory.Presentation}

The presentation specifies distinct nonnegative nodes, a distinguished zero
node, and nonzero polynomials of the exact prescribed degrees. The nonzero
condition matters for the zeroth polynomial: `natDegree` alone assigns zero
to the zero polynomial as well as to nonzero constant polynomials.

The matrix argument is explicit. Constructing a presentation for the eigenmatrix
of a particular scheme is a separate obligation. Orthogonality is not silently
included among the presentation's fields.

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
