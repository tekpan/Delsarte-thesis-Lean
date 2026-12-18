module
public import Delsarte.AssociationScheme.CanonicalSpectrum
public import Delsarte.Bounds

@[expose] public section

/-! # Delsarte bounds without assumed spectral data -/
namespace Delsarte.LinearProgramming
open Finset

/-- The finite primal programs in the thesis, stated as a property of actual real vectors. -/
structure IsProgram {I : Type*} [Fintype I] [Zero I]
    (Q : Matrix I I ℝ) (M : Finset I) (a : I → ℝ) : Prop where
  /-- The normalized zeroth entry. -/
  atZero : a 0 = 1
  /-- Every distribution entry is nonnegative. -/
  nonnegative : ∀ i, 0 ≤ a i
  /-- Forbidden relation indices have no support. -/
  supported : ∀ i, i ∉ M → a i = 0
  /-- Every transformed component is nonnegative. -/
  transformed : ∀ j, 0 ≤ transform Q a j

end Delsarte.LinearProgramming

namespace Delsarte.AssociationScheme
open Finset Matrix
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable (S : AssociationScheme X I)

/-- The second eigenmatrix constructed from the scheme axioms and symmetry. -/
def secondEigenmatrix (hS : S.IsSymmetric) : Matrix I I ℝ :=
  (S.canonicalSpectralData hS).Q

/-- The actual minimal projections constructed inside the adjacency algebra. -/
def minimalProjection (hS : S.IsSymmetric) (j : I) : Matrix X X ℝ :=
  (S.canonicalSpectralData hS).projection j

/-- Delsarte positivity now holds for a symmetric scheme without assuming any spectral matrices. -/
theorem constructed_transform_nonneg (hS : S.IsSymmetric) (Y : Finset X) (j : I) :
    0 ≤ ∑ i, S.innerDistribution Y i * S.secondEigenmatrix hS i j :=
  S.innerDistribution_transform_nonneg (S.canonicalSpectralData hS).toSpectralData Y j

/-- Original Theorem 3.8: the actual inner distribution is a primal program, and
its objective is the subset cardinality. The spectral data have been constructed. -/
theorem innerDistribution_isProgram (hS : S.IsSymmetric) (Y : Finset X) (M : Finset I)
    (hne : Y.Nonempty) (hY : S.IsClique Y M) :
    Delsarte.LinearProgramming.IsProgram (S.secondEigenmatrix hS) M (S.innerDistribution Y) ∧
      (∑ i, S.innerDistribution Y i) = Y.card := by
  refine ⟨⟨S.innerDistribution_zero Y hne, S.innerDistribution_nonneg Y,
    ?_, S.constructed_transform_nonneg hS Y⟩, S.sum_innerDistribution Y hne⟩
  intro i hi
  exact S.innerDistribution_eq_zero_of_not_mem Y M hY i hi

/-- A genuine scheme-level LP certificate bound: no spectral-data existence or
principal-column identity is an additional input to this theorem. -/
theorem constructed_clique_bound (hS : S.IsSymmetric) (Y : Finset X) (M : Finset I)
    (hne : Y.Nonempty) (hY : S.IsClique Y M) (β : I → ℝ)
    (hβ0 : β 0 = 1) (hβ : ∀ j, 0 ≤ β j)
    (hcert : ∀ i ∈ M, i ≠ 0 →
      Delsarte.LinearProgramming.dualValue (S.secondEigenmatrix hS) β i ≤ 0) :
    (Y.card : ℝ) ≤ Delsarte.LinearProgramming.dualValue (S.secondEigenmatrix hS) β 0 :=
  S.clique_bound (S.canonicalSpectralData hS).toSpectralData Y M hne hY β
    (S.canonicalSpectralData hS).Q_zero hβ0 hβ hcert

/-- Original Theorem 3.10 for the constructed minimal idempotents. -/
theorem constructed_design_iff (hS : S.IsSymmetric) (Y : Finset X) (hne : Y.Nonempty)
    (T : Finset I) :
    S.IsDesign (S.canonicalSpectralData hS).toSpectralData Y T ↔
      ∀ j ∈ T, S.minimalProjection hS j *ᵥ Delsarte.characteristic Y = 0 :=
  S.isDesign_iff_projection (S.canonicalSpectralData hS).toSpectralData Y hne T

/-- The outer distribution counts actual associates of every ambient point. -/
def outerDistribution (Y : Finset X) : Matrix X I ℝ :=
  Matrix.of fun x i => ∑ y ∈ Y, S.adjacency ℝ i x y

/-- Original equation (3.7) at vector level, including the exact normalization. -/
theorem outerDistribution_mul_Q (D : S.SpectralData) (Y : Finset X) (j : I) (x : X) :
    (S.outerDistribution Y * D.Q) x j =
      (Fintype.card X : ℝ) * (D.projection j *ᵥ Delsarte.characteristic Y) x := by
  have he := congrArg (fun A : Matrix X X ℝ => ∑ y ∈ Y, A x y) (D.expansion j)
  rw [Matrix.mul_apply]
  calc
    (∑ i, S.outerDistribution Y x i * D.Q i j) =
        ∑ i, ∑ y ∈ Y, D.Q i j * S.adjacency ℝ i x y := by
      simp [outerDistribution, Finset.sum_mul, mul_comm]
    _ = ∑ y ∈ Y, ∑ i, D.Q i j * S.adjacency ℝ i x y := Finset.sum_comm
    _ = (Fintype.card X : ℝ) * ∑ y ∈ Y, D.projection j x y := by
      simpa only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum] using he.symm
    _ = _ := by
      simp [Matrix.mulVec, dotProduct, Delsarte.characteristic, mul_ite]

/-- The nonnegative transformed component vanishes exactly when the corresponding
outer-distribution transform column is zero. -/
theorem transform_zero_iff_outer (D : S.SpectralData) (Y : Finset X) (hne : Y.Nonempty)
    (j : I) : (∑ i, S.innerDistribution Y i * D.Q i j) = 0 ↔
      ∀ x, (S.outerDistribution Y * D.Q) x j = 0 := by
  let : Nonempty X := by
    obtain ⟨x, y, _⟩ := S.nonempty_relation 0
    exact ⟨x⟩
  have hv : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [S.innerDistribution_transform_zero_iff D Y hne j]
  constructor
  · intro h x
    rw [S.outerDistribution_mul_Q, h]
    simp
  · intro h
    funext x
    have hx : (Fintype.card X : ℝ) * (D.projection j *ᵥ Delsarte.characteristic Y) x = 0 := by
      rw [← S.outerDistribution_mul_Q D Y j x]
      exact h x
    exact (mul_eq_zero.mp hx).resolve_left hv

/-- The full positivity and outer-column zero criterion for symmetric schemes,
with the second eigenmatrix constructed from the combinatorial axioms. -/
theorem constructed_distribution_positivity (hS : S.IsSymmetric) (Y : Finset X)
    (hne : Y.Nonempty) (j : I) :
    (0 ≤ ∑ i, S.innerDistribution Y i * S.secondEigenmatrix hS i j) ∧
    ((∑ i, S.innerDistribution Y i * S.secondEigenmatrix hS i j) = 0 ↔
      ∀ x, (S.outerDistribution Y * S.secondEigenmatrix hS) x j = 0) :=
  ⟨S.constructed_transform_nonneg hS Y j,
    S.transform_zero_iff_outer (S.canonicalSpectralData hS).toSpectralData Y hne j⟩

end
end Delsarte.AssociationScheme
