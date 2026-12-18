import VersoManual
import Delsarte.AssociationScheme.Distribution
open Verso.Genre Manual InlineLean
open Delsarte

#doc (Manual) "Subsets and spectral positivity" =>
%%%
tag := "distributions"
%%%

The inner distribution is defined for every finite association scheme.
Spectral positivity is proved here from any supplied family of symmetric
idempotents. For a symmetric scheme such a family is constructed from the scheme
axioms in {ref "spectral"}[the chapter on eigenmatrices], so the positivity
theorems below hold unconditionally in that case.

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

These theorems are the nonnegativity part of original Theorem 3.3 and the
projection characterization of designs (original Theorem 3.10), stated for any
`SpectralData`. The outer-distribution Gram identity and rank formula appear in
{ref "subsets"}[the chapter on outer distributions].
