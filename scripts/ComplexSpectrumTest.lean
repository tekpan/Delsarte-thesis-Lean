import Delsarte.AssociationScheme.ComplexSpectrum

open Delsarte Matrix

/-- The thin commutative scheme of the cyclic group of order three is not symmetric. -/
def cyclicThree : AssociationScheme (Fin 3) (Fin 3) where
  relation x y := if x = y then 0 else if y = x + 1 then 1 else 2
  nonempty_relation := by decide
  diagonal := by decide
  inverse i := if i = 0 then 0 else if i = 1 then 2 else 1
  reverse := by decide
  intersection i j k := if i + j = k then 1 else 0
  intersection_count := by decide
  intersection_comm := by decide

example : ¬ cyclicThree.IsSymmetric := by
  intro h
  have hh := h 0 1
  change (1 : Fin 3) = 2 at hh
  exact (by decide : (1 : Fin 3) ≠ 2) hh

noncomputable def cyclicThreeSpectrum : cyclicThree.ComplexCanonicalSpectralData :=
  cyclicThree.complexCanonicalSpectralData

example (i : Fin 3) : (cyclicThreeSpectrum.projection i).IsHermitian :=
  cyclicThreeSpectrum.hermitian i

example (i : Fin 3) :
    cyclicThreeSpectrum.multiplicity i = (cyclicThreeSpectrum.projection i).rank :=
  cyclicThreeSpectrum.multiplicity_eq_rank i

#print axioms Delsarte.AssociationScheme.complexCanonicalSpectralData
#print axioms Delsarte.AssociationScheme.ComplexCanonicalSpectralData.projection_atomic
#print axioms Delsarte.AssociationScheme.ComplexCanonicalSpectralData.projection_apply
#print axioms Delsarte.AssociationScheme.ComplexCanonicalSpectralData.multiplicity_eq_rank
#print axioms Delsarte.AssociationScheme.ComplexCanonicalSpectralData.Q_mul_P
#print axioms cyclicThreeSpectrum
