module
public import Delsarte.AssociationScheme.Eigenmatrices
public import Delsarte.AssociationScheme.ConstructedBounds

@[expose] public section

/-! # The design linear program with both eigenmatrices constructed -/
namespace Delsarte.AssociationScheme
open Finset
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable (S : AssociationScheme X I)

/-- The first eigenmatrix constructed from the actual primitive projection basis. -/
def firstEigenmatrix (hS : S.IsSymmetric) : Matrix I I ℝ :=
  (S.canonicalSpectralData hS).P

/-- The normalized transformed inner distribution used for the design LP. -/
def designDistribution (D : S.CanonicalSpectralData) (Y : Finset X) (j : I) : ℝ :=
  (∑ i, S.innerDistribution Y i * D.Q i j) / Y.card

/-- The normalized distribution transforms back to the nonnegative inner distribution. -/
theorem designDistribution_transform (D : S.CanonicalSpectralData) (Y : Finset X) (k : I) :
    (∑ j, S.designDistribution D Y j * D.P j k) =
      (Fintype.card X : ℝ) * S.innerDistribution Y k / Y.card := by
  simp only [designDistribution, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [D.transform_Q_P]

/-- Original Theorem 3.11: every design gives the asserted primal program and objective. -/
theorem design_isProgram (D : S.CanonicalSpectralData) (Y : Finset X) (T : Finset I)
    (hne : Y.Nonempty) (hY : S.IsDesign D.toSpectralData Y T) :
    Delsarte.LinearProgramming.IsProgram D.P (univ \ T) (S.designDistribution D Y) ∧
      (∑ j, S.designDistribution D Y j) = (Fintype.card X : ℝ) / Y.card := by
  have hw : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  constructor
  · constructor
    · simp [designDistribution, S.sum_innerDistribution Y hne, hw]
    · intro j
      exact div_nonneg (S.innerDistribution_transform_nonneg D.toSpectralData Y j)
        (Nat.cast_nonneg _)
    · intro j hj
      have hjT : j ∈ T := by simpa using hj
      unfold designDistribution
      rw [hY j hjT, zero_div]
    · intro k
      unfold Delsarte.LinearProgramming.transform
      rw [S.designDistribution_transform]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (S.innerDistribution_nonneg Y k))
        (Nat.cast_nonneg _)
  · calc
      _ = ∑ j, S.designDistribution D Y j * D.P j 0 := by simp
      _ = _ := by
        rw [S.designDistribution_transform, S.innerDistribution_zero Y hne, mul_one]

/-- The design-program theorem applies directly to the spectral system constructed
from a symmetric association scheme, with no unproved spectral existence input. -/
theorem constructed_design_isProgram (hS : S.IsSymmetric) (Y : Finset X) (T : Finset I)
    (hne : Y.Nonempty)
    (hY : S.IsDesign (S.canonicalSpectralData hS).toSpectralData Y T) :
    Delsarte.LinearProgramming.IsProgram (S.firstEigenmatrix hS) (univ \ T)
      (S.designDistribution (S.canonicalSpectralData hS) Y) ∧
    (∑ j, S.designDistribution (S.canonicalSpectralData hS) Y j) =
      (Fintype.card X : ℝ) / Y.card :=
  S.design_isProgram (S.canonicalSpectralData hS) Y T hne hY

/-- **The LP bound for designs** (original (3.29)), in dual-certificate form: if
`β_0 = 1`, `β ≥ 0` and `∑_k β_k P_k(j) ≤ 0` for every `j ∉ T`, `j ≠ 0`, then every
`T`-design satisfies `|X| / |Y| ≤ ∑_k β_k P_k(0) = ∑_k β_k v_k`. -/
theorem design_bound (D : S.CanonicalSpectralData) (Y : Finset X) (T : Finset I)
    (hne : Y.Nonempty) (hY : S.IsDesign D.toSpectralData Y T) (β : I → ℝ)
    (hβ0 : β 0 = 1) (hβ : ∀ k, 0 ≤ β k)
    (hcert : ∀ j, j ∉ T → j ≠ 0 → Delsarte.LinearProgramming.dualValue D.P β j ≤ 0) :
    (Fintype.card X : ℝ) / Y.card ≤ Delsarte.LinearProgramming.dualValue D.P β 0 := by
  obtain ⟨hprog, hg⟩ := S.design_isProgram D Y T hne hY
  rw [← hg]
  refine Delsarte.LinearProgramming.weak_duality D.P _ β (fun i => D.P_zero i)
    hprog.atZero hβ0 hβ hprog.transformed ?_
  intro j hj
  by_cases hjT : j ∈ T
  · rw [hprog.supported j (by simp [hjT]), zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos (hprog.nonnegative j) (hcert j hjT hj)

end
end Delsarte.AssociationScheme
