module
public import Delsarte.AssociationScheme.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-! # Inner distributions and Delsarte positivity -/

namespace Delsarte
noncomputable section
open Finset Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The zero-one characteristic vector of a finite subset. -/
def characteristic (Y : Finset X) : X → ℝ := fun x => if x ∈ Y then 1 else 0

/-- The quadratic form of a matrix on the characteristic vector of `Y`. -/
def subsetForm (Y : Finset X) (M : Matrix X X ℝ) : ℝ :=
  characteristic Y ⬝ᵥ (M *ᵥ characteristic Y)

/-- Expanding the characteristic vector restricts both sums to actual subset members. -/
theorem subsetForm_eq_sum (Y : Finset X) (M : Matrix X X ℝ) :
    subsetForm Y M = ∑ x ∈ Y, ∑ y ∈ Y, M x y := by
  classical
  simp [subsetForm, characteristic, dotProduct, Matrix.mulVec, mul_ite, ite_mul]

/-- Scalar multiplication pulls out of the subset quadratic form. -/
theorem subsetForm_smul (Y : Finset X) (r : ℝ) (M : Matrix X X ℝ) :
    subsetForm Y (r • M) = r * subsetForm Y M := by
  simp [subsetForm_eq_sum, Finset.mul_sum]

/-- The subset quadratic form is linear in the matrix argument. -/
theorem subsetForm_sum {I : Type*} [Fintype I] (Y : Finset X) (M : I → Matrix X X ℝ) :
    subsetForm Y (∑ i, M i) = ∑ i, subsetForm Y (M i) := by
  simp only [subsetForm_eq_sum, Matrix.sum_apply]
  calc
    (∑ x ∈ Y, ∑ y ∈ Y, ∑ i, M i x y) =
        ∑ x ∈ Y, ∑ i, ∑ y ∈ Y, M i x y := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ i, ∑ x ∈ Y, ∑ y ∈ Y, M i x y := Finset.sum_comm

/-- A matrix with nonnegative entries has nonnegative subset quadratic forms. -/
theorem subsetForm_nonneg (Y : Finset X) (M : Matrix X X ℝ)
    (hM : ∀ x y, 0 ≤ M x y) : 0 ≤ subsetForm Y M := by
  rw [subsetForm_eq_sum]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hM x y

/-- A positive semidefinite matrix has a nonnegative subset quadratic form. -/
theorem subsetForm_nonneg_of_posSemidef (Y : Finset X) (M : Matrix X X ℝ)
    (hM : M.PosSemidef) : 0 ≤ subsetForm Y M := by
  simpa [subsetForm] using hM.dotProduct_mulVec_nonneg (characteristic Y)

omit [DecidableEq X] in
/-- A symmetric idempotent is positive semidefinite; no positivity field is assumed. -/
theorem projection_posSemidef (E : Matrix X X ℝ)
    (hE : E.IsSymm) (hEE : E * E = E) : E.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self E
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hE.eq, hEE] using h

namespace AssociationScheme
variable {I : Type*} [Fintype I] [DecidableEq I] [Zero I]
variable (S : AssociationScheme X I)

/-- The inner distribution, normalized by the cardinality of the subset. -/
def innerDistribution (Y : Finset X) (i : I) : ℝ :=
  subsetForm Y (S.adjacency ℝ i) / Y.card

/-- The inner distribution is nonnegative. -/
theorem innerDistribution_nonneg (Y : Finset X) (i : I) :
    0 ≤ S.innerDistribution Y i := by
  apply div_nonneg
  · exact subsetForm_nonneg Y _ (by intros; unfold adjacency; split_ifs <;> norm_num)
  · positivity

/-- Every point is its own zeroth associate; the normalized zeroth entry is one. -/
theorem innerDistribution_zero (Y : Finset X) (hY : Y.Nonempty) :
    S.innerDistribution Y 0 = 1 := by
  have hc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  simp [innerDistribution, S.adjacency_zero, subsetForm_eq_sum,
    Matrix.one_apply, hc]

/-- The sum of the inner distribution equals the size of the subset. -/
theorem sum_innerDistribution (Y : Finset X) (hY : Y.Nonempty) :
    ∑ i, S.innerDistribution Y i = Y.card := by
  have hc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  simp only [innerDistribution, subsetForm_eq_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := univ)]
  simp [adjacency, hc]

/-- Spectral input for the symmetric-scheme positivity theorem.

This is explicit input, not a construction of primitive idempotents: existence
of this data for every symmetric association scheme remains an open chapter.
The idempotency and symmetry hypotheses are used to prove positivity below.
-/
structure SpectralData where
  /-- The specified real projection matrices; existence is not postulated globally. -/
  projection : I → Matrix X X ℝ
  /-- Coefficients of the projection expansion in the adjacency matrices. -/
  Q : Matrix I I ℝ
  /-- Each specified projection is a symmetric real matrix. -/
  symmetric : ∀ j, (projection j).IsSymm
  /-- Each specified matrix is idempotent under matrix multiplication. -/
  idempotent : ∀ j, projection j * projection j = projection j
  /-- The exact normalization of the second-eigenmatrix expansion. -/
  expansion : ∀ j, (Fintype.card X : ℝ) • projection j =
    ∑ i, Q i j • S.adjacency ℝ i

/-- Applying the spectral expansion to a subset quadratic form. -/
theorem spectral_subset_identity (D : S.SpectralData) (Y : Finset X) (j : I) :
    (Fintype.card X : ℝ) * subsetForm Y (D.projection j) =
      ∑ i, D.Q i j * subsetForm Y (S.adjacency ℝ i) := by
  have h := congrArg (subsetForm Y) (D.expansion j)
  simpa only [subsetForm_smul, subsetForm_sum] using h


/-- The exact normalization in the transformed inner distribution. -/
theorem innerDistribution_transform_eq (D : S.SpectralData)
    (Y : Finset X) (j : I) :
    (∑ i, S.innerDistribution Y i * D.Q i j) =
      ((Fintype.card X : ℝ) * subsetForm Y (D.projection j)) / Y.card := by
  rw [S.spectral_subset_identity D Y j]
  simp [innerDistribution, Finset.sum_div, div_mul_eq_mul_div, mul_comm]

/-- A positive spectral component vanishes precisely when its projection
annihilates the characteristic vector. The nonempty-subset condition is explicit. -/
theorem innerDistribution_transform_zero_iff (D : S.SpectralData)
    (Y : Finset X) (hY : Y.Nonempty) (j : I) :
    (∑ i, S.innerDistribution Y i * D.Q i j) = 0 ↔
      D.projection j *ᵥ characteristic Y = 0 := by
  let : Nonempty X := by
    obtain ⟨x, y, _⟩ := S.nonempty_relation 0
    exact ⟨x⟩
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hYcard : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  rw [S.innerDistribution_transform_eq]
  have hz : subsetForm Y (D.projection j) = 0 ↔
      D.projection j *ᵥ characteristic Y = 0 := by
    simpa [subsetForm] using
      (projection_posSemidef _ (D.symmetric j) (D.idempotent j)).dotProduct_mulVec_zero_iff
        (x := characteristic Y)
  simpa [div_eq_zero_iff, mul_eq_zero, hcard, hYcard] using hz

/-- A design vanishes in the specified spectral components. -/
def IsDesign (D : S.SpectralData) (Y : Finset X) (T : Finset I) : Prop :=
  ∀ j ∈ T, (∑ i, S.innerDistribution Y i * D.Q i j) = 0

/-- Original Theorem 3.10, with the chosen spectral data explicit. -/
theorem isDesign_iff_projection (D : S.SpectralData) (Y : Finset X)
    (hY : Y.Nonempty) (T : Finset I) :
    S.IsDesign D Y T ↔ ∀ j ∈ T, D.projection j *ᵥ characteristic Y = 0 := by
  unfold IsDesign
  constructor
  · intro h j hj
    exact (S.innerDistribution_transform_zero_iff D Y hY j).mp (h j hj)
  · intro h j hj
    exact (S.innerDistribution_transform_zero_iff D Y hY j).mpr (h j hj)

/-- Original Theorem 3.3, nonnegativity part, conditional on explicit spectral data. -/
theorem innerDistribution_transform_nonneg (D : S.SpectralData)
    (Y : Finset X) (j : I) :
    0 ≤ ∑ i, S.innerDistribution Y i * D.Q i j := by
  have hpos := subsetForm_nonneg_of_posSemidef Y (D.projection j)
    (projection_posSemidef _ (D.symmetric j) (D.idempotent j))
  rw [S.innerDistribution_transform_eq]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hpos) (Nat.cast_nonneg _)

end AssociationScheme
end
end Delsarte
