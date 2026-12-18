import VersoManual
import Delsarte.AssociationScheme.Distribution
open Verso.Genre Manual InlineLean
open Delsarte

#doc (Manual) "Subsets and spectral positivity" =>
%%%
tag := "distributions"
%%%

This chapter distinguishes a construction from a conditional theorem.
The inner distribution is constructed for every finite association scheme.
Spectral positivity is proved from explicitly supplied symmetric idempotents.
The existence of those idempotents for every symmetric scheme is not yet formalized.

# Characteristic vectors and subset quadratic forms

{docstring Delsarte.characteristic}
{docstring Delsarte.subsetForm}
{docstring Delsarte.subsetForm_eq_sum}
{docstring Delsarte.subsetForm_smul}
{docstring Delsarte.subsetForm_sum}

The double sum counts actual ordered pairs in the chosen subset.
It also makes linearity in the matrix argument explicit.

# Inner distributions

{docstring Delsarte.AssociationScheme.innerDistribution}
{docstring Delsarte.AssociationScheme.innerDistribution_nonneg}
{docstring Delsarte.AssociationScheme.innerDistribution_zero}
{docstring Delsarte.AssociationScheme.sum_innerDistribution}

A nonempty subset is required in the normalization theorems. The raw definition
also has a value for the empty subset, because division by zero in Lean's real
field is a total operation. The textbook does not use the empty-subset value
as a nonempty-code distribution.

# Why projections are positive

{docstring Delsarte.projection_posSemidef}

For a symmetric idempotent matrix, the matrix is equal to its transpose times
itself. Mathlib proves that a matrix of this latter form is positive
semidefinite. The idempotency hypothesis is essential and appears in the type.

{docstring Delsarte.subsetForm_nonneg_of_posSemidef}

# The spectral input is explicit

{docstring Delsarte.AssociationScheme.SpectralData}
{docstring Delsarte.AssociationScheme.spectral_subset_identity}
{docstring Delsarte.AssociationScheme.innerDistribution_transform_nonneg}
{docstring Delsarte.AssociationScheme.innerDistribution_transform_eq}
{docstring Delsarte.AssociationScheme.innerDistribution_transform_zero_iff}
{docstring Delsarte.AssociationScheme.IsDesign}
{docstring Delsarte.AssociationScheme.isDesign_iff_projection}

The final theorem is the nonnegativity part of original Theorem 3.3,
conditional on `SpectralData`. It is not a proof of the existence assertion
in original Theorem 2.2. The projection zero criterion and the design characterization (original 3.10)
are also checked from these data. The outer-distribution rank formula and
the zero criteria involving the complete eigenbasis remain pending.
