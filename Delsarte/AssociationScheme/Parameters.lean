module
public import Delsarte.AssociationScheme.Distribution

@[expose] public section

/-!
# Degree and external distance of a subset

Original Sections 5.2.1 and 5.3.1 attach four parameters to a subset `Y` with inner
distribution `a`. Two of them make sense in every association scheme:

* the *degree* `s`, the number of classes `i ≠ 0` with `a_i ≠ 0` (the number of
  distinct nonzero "distances" that occur in `Y`);
* the *external distance* `s'`, the number of spectral indices `k ≠ 0` with
  `(a Q)_k ≠ 0`.

The other two (minimum distance and maximum strength) need the ordering of a
polynomial scheme.
-/

namespace Delsarte
noncomputable section
open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace AssociationScheme
variable {I : Type*} [Fintype I] [DecidableEq I] [Zero I]
variable (S : AssociationScheme X I)

/-- The degree `s` of a subset: the number of classes `i ≠ 0` with `a_i ≠ 0`. -/
def degree (Y : Finset X) : ℕ :=
  (univ.filter fun i : I => i ≠ 0 ∧ S.innerDistribution Y i ≠ 0).card

/-- The external distance (dual degree) `s'` of a subset: the number of spectral
indices `k ≠ 0` with `(a Q)_k ≠ 0`. -/
def externalDistance (D : S.SpectralData) (Y : Finset X) : ℕ :=
  (univ.filter fun k : I => k ≠ 0 ∧ ∑ i, S.innerDistribution Y i * D.Q i k ≠ 0).card

end AssociationScheme
end
end Delsarte
