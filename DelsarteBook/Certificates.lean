import VersoManual
import Delsarte.Code.Certificates
open Verso.Genre Manual InlineLean

#doc (Manual) "Exact finite certificates" =>
%%%
tag := "certificates"
%%%

The numerical example on printed page 50 requires separating a rational LP
objective from an integer code-size bound. This chapter checks an explicit
six-by-six rational program. Identification of the matrix with the spectrum
of a constructed Johnson scheme remains part of the pending Theorem 4.6.

# Specify the matrix

{docstring Delsarte.Certificates.eberlein}
{docstring Delsarte.Certificates.multiplicity}
{docstring Delsarte.Certificates.johnsonQ}
{docstring Delsarte.Certificates.allowed}

# Check both certificates in Lean's kernel

{docstring Delsarte.Certificates.primal}
{docstring Delsarte.Certificates.dual}
{docstring Delsarte.Certificates.primal_feasible}
{docstring Delsarte.Certificates.dual_feasible}
{docstring Delsarte.Certificates.objective}
{docstring Delsarte.Certificates.johnsonQ_zero}
{docstring Delsarte.Certificates.upper_bound}
{docstring Delsarte.Certificates.objective_gt_fifteen}

The closed feasibility statements use `decide +kernel`, and the universal
upper bound uses the general weak-duality theorem. The proofs do not trust
a Python script, a floating-point optimizer, or an asserted numerical oracle.
The matrix is specified over the rationals, so the inequalities are exact.
