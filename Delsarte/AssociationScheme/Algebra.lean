module
public import Delsarte.AssociationScheme.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Matrix.Hermitian

@[expose] public section

/-! # The Bose–Mesner algebra constructed from the combinatorial axioms -/
namespace Delsarte.AssociationScheme
open Finset Matrix
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable (S : AssociationScheme X I)

/-- The adjacency span over a field. -/
def adjacencySpan (R : Type*) [Field R] : Submodule R (Matrix X X R) :=
  Submodule.span R (Set.range (S.adjacency R))

/-- Membership in the adjacency span means an actual finite linear combination. -/
theorem mem_adjacencySpan_iff (R : Type*) [Field R] (A : Matrix X X R) :
    A ∈ S.adjacencySpan R ↔ ∃ c : I → R, ∑ i, c i • S.adjacency R i = A :=
  Submodule.mem_span_range_iff_exists_fun R

/-- Every adjacency matrix lies in the adjacency span. -/
theorem adjacency_mem_span (R : Type*) [Field R] (i : I) :
    S.adjacency R i ∈ S.adjacencySpan R :=
  Submodule.subset_span ⟨i, rfl⟩

/-- The adjacency multiplication formula proves closure of the span under products. -/
theorem mul_mem_adjacencySpan (R : Type*) [Field R] {A B : Matrix X X R}
    (hA : A ∈ S.adjacencySpan R) (hB : B ∈ S.adjacencySpan R) :
    A * B ∈ S.adjacencySpan R := by
  obtain ⟨a, rfl⟩ := (S.mem_adjacencySpan_iff R A).mp hA
  obtain ⟨b, rfl⟩ := (S.mem_adjacencySpan_iff R B).mp hB
  rw [Finset.sum_mul]
  apply Submodule.sum_mem
  intro i _
  rw [Finset.mul_sum]
  apply Submodule.sum_mem
  intro j _
  rw [smul_mul_smul_comm]
  apply Submodule.smul_mem
  rw [S.adjacency_mul]
  apply Submodule.sum_mem
  intro k _
  exact Submodule.smul_mem _ _ (S.adjacency_mem_span R k)

/-- The Bose–Mesner subalgebra, without assuming multiplication closure as a field. -/
def boseMesner (R : Type*) [Field R] : Subalgebra R (Matrix X X R) where
  carrier := S.adjacencySpan R
  zero_mem' := (S.adjacencySpan R).zero_mem
  add_mem' := (S.adjacencySpan R).add_mem
  mul_mem' := S.mul_mem_adjacencySpan R
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    apply Submodule.smul_mem
    simpa using S.adjacency_mem_span R 0

/-- The constructed subalgebra has exactly the prescribed adjacency span. -/
@[simp] theorem mem_boseMesner (R : Type*) [Field R] (A : Matrix X X R) :
    A ∈ S.boseMesner R ↔ A ∈ S.adjacencySpan R := Iff.rfl

/-- The actual unique adjacency coefficients, chosen from the proved span representation. -/
def adjacencyCoordinates (R : Type*) [Field R] (A : S.boseMesner R) : I → R :=
  Classical.choose ((S.mem_adjacencySpan_iff R A.val).mp A.property)

/-- Reconstruct an algebra element from its adjacency coefficients. -/
theorem sum_adjacencyCoordinates (R : Type*) [Field R] (A : S.boseMesner R) :
    ∑ i, S.adjacencyCoordinates R A i • S.adjacency R i = A.val :=
  Classical.choose_spec ((S.mem_adjacencySpan_iff R A.val).mp A.property)

/-- Every pair of matrices in the constructed algebra commutes. -/
theorem boseMesner_commute (R : Type*) [Field R] {A B : Matrix X X R}
    (hA : A ∈ S.boseMesner R) (hB : B ∈ S.boseMesner R) : Commute A B := by
  obtain ⟨a, rfl⟩ := (S.mem_adjacencySpan_iff R A).mp hA
  obtain ⟨b, rfl⟩ := (S.mem_adjacencySpan_iff R B).mp hB
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  exact ((S.adjacency_commute R i j).smul_left (a i)).smul_right (b j)

/-- The dimension of the adjacency algebra is the number of relation indices. -/
theorem boseMesner_finrank (R : Type*) [Field R] :
    Module.finrank R (S.boseMesner R) = Fintype.card I := by
  change Module.finrank R (Submodule.span R (Set.range (S.adjacency R))) = _
  exact finrank_span_eq_card (S.adjacency_linearIndependent_over R)

/-- The all-one matrix belongs to the constructed algebra. -/
theorem allOnes_mem_boseMesner (R : Type*) [Field R] :
    (Matrix.of fun (_ _ : X) => (1 : R)) ∈ S.boseMesner R := by
  rw [← S.sum_adjacency R]
  exact Submodule.sum_mem _ (fun i _ => S.adjacency_mem_span R i)

/-- Multiplication by the all-one matrix records the combinatorial valency. -/
theorem adjacency_mul_allOnes (R : Type*) [Field R] (i : I) :
    S.adjacency R i * (Matrix.of fun (_ _ : X) => (1 : R)) =
      (S.valency i : R) • (Matrix.of fun (_ _ : X) => (1 : R)) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.smul_apply, adjacency, Matrix.of_apply, mul_one, smul_eq_mul]
  rw [Finset.sum_boole, S.valency_count]

/-- Every algebra element has a constant row sum, with no spectral assumption. -/
theorem boseMesner_mul_allOnes (R : Type*) [Field R] {A : Matrix X X R}
    (hA : A ∈ S.boseMesner R) :
    ∃ r : R, A * (Matrix.of fun (_ _ : X) => (1 : R)) =
      r • (Matrix.of fun (_ _ : X) => (1 : R)) := by
  obtain ⟨c, rfl⟩ := (S.mem_adjacencySpan_iff R A).mp hA
  refine ⟨∑ i, c i * (S.valency i : R), ?_⟩
  simp only [Finset.sum_mul, smul_mul_assoc, S.adjacency_mul_allOnes,
    smul_smul, Finset.sum_smul]

/-- Reversing relations is the star operation on adjacency matrices. -/
theorem star_adjacency (𝕜 : Type*) [RCLike 𝕜] (i : I) :
    star (S.adjacency 𝕜 i) = S.adjacency 𝕜 (S.inverse i) := by
  rw [Matrix.star_eq_conjTranspose]
  calc
    (S.adjacency 𝕜 i)ᴴ = (S.adjacency 𝕜 i)ᵀ := by
      ext x y
      simp [adjacency, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    _ = _ := S.adjacency_transpose 𝕜 i

/-- Closure under adjoints is a theorem of the combinatorial axioms. -/
theorem star_mem_boseMesner (𝕜 : Type*) [RCLike 𝕜] {A : Matrix X X 𝕜}
    (hA : A ∈ S.boseMesner 𝕜) : star A ∈ S.boseMesner 𝕜 := by
  obtain ⟨a, rfl⟩ := (S.mem_adjacencySpan_iff 𝕜 A).mp hA
  rw [star_sum]
  apply Submodule.sum_mem (S.adjacencySpan 𝕜)
  intro i _
  rw [star_smul, S.star_adjacency]
  exact Submodule.smul_mem _ _ (S.adjacency_mem_span 𝕜 (S.inverse i))

/-- Every element of the Bose–Mesner algebra is normal, including the nonsymmetric case. -/
theorem boseMesner_normal (𝕜 : Type*) [RCLike 𝕜] {A : Matrix X X 𝕜}
    (hA : A ∈ S.boseMesner 𝕜) : IsStarNormal A := by
  constructor
  exact (S.boseMesner_commute 𝕜 (S.star_mem_boseMesner 𝕜 hA) hA).eq

/-- Symmetry of all relation classes. -/
def IsSymmetric : Prop := ∀ x y, S.relation x y = S.relation y x

/-- A symmetric scheme has symmetric adjacency matrices. -/
theorem adjacency_isSymm (hS : S.IsSymmetric) (i : I) :
    (S.adjacency ℝ i).IsSymm := by
  ext x y
  simp [adjacency, Matrix.transpose_apply, hS x y]

/-- Every real matrix in the algebra of a symmetric scheme is symmetric. -/
theorem boseMesner_isSymm (hS : S.IsSymmetric) {A : Matrix X X ℝ}
    (hA : A ∈ S.boseMesner ℝ) : A.IsSymm := by
  obtain ⟨a, rfl⟩ := (S.mem_adjacencySpan_iff ℝ A).mp hA
  show (∑ i, a i • S.adjacency ℝ i)ᵀ = _
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, (S.adjacency_isSymm hS _).eq]

end
end Delsarte.AssociationScheme
