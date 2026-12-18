module
public import Delsarte.AssociationScheme.Distribution
public import Delsarte.LinearProgramming

@[expose] public section

/-! # The certificate form of Delsarte's clique bound -/
namespace Delsarte.AssociationScheme
open Finset
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable (S : Delsarte.AssociationScheme X I)

/-- Every pair of members has its relation index in the allowed set. -/
def IsClique (Y : Finset X) (M : Finset I) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, S.relation x y ∈ M

/-- Forbidden relation indices have zero inner-distribution entry. -/
theorem innerDistribution_eq_zero_of_not_mem (Y : Finset X) (M : Finset I)
    (hY : S.IsClique Y M) (i : I) (hi : i ∉ M) :
    S.innerDistribution Y i = 0 := by
  unfold innerDistribution
  rw [Delsarte.subsetForm_eq_sum]
  have hsum : (∑ x ∈ Y, ∑ y ∈ Y, S.adjacency ℝ i x y) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    have hr : S.relation x y ≠ i := by
      intro h
      exact hi (h ▸ hY x hx y hy)
    simp [adjacency, hr]
  rw [hsum, zero_div]

/-- Original Theorem 3.8 in dual-certificate form, with the currently required
spectral data made explicit in the type. It does not assert the still-unproved
construction of spectral data for arbitrary schemes. -/
theorem clique_bound (D : S.SpectralData) (Y : Finset X) (M : Finset I)
    (hne : Y.Nonempty) (hY : S.IsClique Y M) (β : I → ℝ)
    (hQ : ∀ i, D.Q i 0 = 1) (hβ0 : β 0 = 1) (hβ : ∀ j, 0 ≤ β j)
    (hcert : ∀ i ∈ M, i ≠ 0 → Delsarte.LinearProgramming.dualValue D.Q β i ≤ 0) :
    (Y.card : ℝ) ≤ Delsarte.LinearProgramming.dualValue D.Q β 0 := by
  have h := Delsarte.LinearProgramming.weak_duality D.Q (S.innerDistribution Y) β
    hQ (S.innerDistribution_zero Y hne) hβ0 hβ
    (fun j => S.innerDistribution_transform_nonneg D Y j) ?_
  · simpa only [S.sum_innerDistribution Y hne] using h
  · intro i hi
    by_cases him : i ∈ M
    · exact mul_nonpos_of_nonneg_of_nonpos
        (S.innerDistribution_nonneg Y i) (hcert i him hi)
    · rw [S.innerDistribution_eq_zero_of_not_mem Y M hY i him, zero_mul]

end Delsarte.AssociationScheme
