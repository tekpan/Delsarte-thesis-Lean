module
public import Delsarte.AssociationScheme.JointSpectrum
public import Delsarte.AssociationScheme.FiniteFunctionAlgebra

@[expose] public section

/-! # The Bose–Mesner algebra as the algebra of functions on its joint spectrum -/
namespace Delsarte.AssociationScheme
open Finset Matrix
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]

/-- A common orthonormal diagonalization; existence is proved for symmetric schemes below. -/
structure JointDiagonalization (S : AssociationScheme X I) where
  /-- The actual orthonormal basis. -/
  basis : OrthonormalBasis X ℝ (EuclideanSpace ℝ X)
  /-- The eigenvalue of each adjacency matrix on each basis vector. -/
  eigenvalue : I → X → ℝ
  /-- The checked common-eigenvector identity. -/
  eigenvector : ∀ i x,
    (S.adjacency ℝ i).toEuclideanLin (basis x) = eigenvalue i x • basis x

/-- Construct the common diagonalization from the scheme axioms and symmetry. -/
def jointDiagonalization (S : AssociationScheme X I) (hS : S.IsSymmetric) :
    S.JointDiagonalization :=
  let b := (S.exists_adjacency_eigenbasis hS).choose
  let h := (S.exists_adjacency_eigenbasis hS).choose_spec
  ⟨b, h.choose, h.choose_spec⟩

namespace JointDiagonalization
variable {S : AssociationScheme X I} (D : S.JointDiagonalization)

/-- Change from standard coordinates to the common orthonormal eigenbasis. -/
def matrixEquiv : Matrix X X ℝ ≃ₐ[ℝ] Matrix X X ℝ :=
  (Matrix.toLpLinAlgEquiv 2).trans (LinearMap.toMatrixAlgEquiv D.basis.toBasis)

/-- The common eigenvector equations give actual diagonal adjacency matrices. -/
theorem matrixEquiv_adjacency (i : I) :
    D.matrixEquiv (S.adjacency ℝ i) = Matrix.diagonal (D.eigenvalue i) := by
  ext x y
  change (LinearMap.toMatrix D.basis.toBasis D.basis.toBasis
    (S.adjacency ℝ i).toEuclideanLin) x y = _
  rw [LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [D.eigenvector]
  by_cases hxy : x = y <;> simp [hxy]

/-- Every matrix in the adjacency span becomes diagonal, with its explicit eigenvalue sum. -/
theorem matrixEquiv_span {A : Matrix X X ℝ} (hA : A ∈ S.boseMesner ℝ) :
    ∃ f : X → ℝ, D.matrixEquiv A = Matrix.diagonal f := by
  obtain ⟨c, rfl⟩ := (S.mem_adjacencySpan_iff ℝ A).mp hA
  refine ⟨fun x => ∑ i, c i * D.eigenvalue i x, ?_⟩
  simp only [map_sum, map_smul, D.matrixEquiv_adjacency]
  ext x y
  simp [Matrix.sum_apply, Matrix.diagonal_apply]

/-- The eigenvalue homomorphism on the entire constructed Bose–Mesner algebra. -/
def eigenHom : S.boseMesner ℝ →ₐ[ℝ] (X → ℝ) where
  toFun A := (D.matrixEquiv A.val).diag
  map_zero' := by ext x; simp [Matrix.diag]
  map_one' := by ext x; simp
  map_mul' A B := by
    obtain ⟨a, ha⟩ := D.matrixEquiv_span A.property
    obtain ⟨b, hb⟩ := D.matrixEquiv_span B.property
    ext x
    simp [map_mul, ha, hb, Matrix.diag]
  map_add' A B := by ext x; simp [Matrix.diag]
  commutes' r := by ext x; simp [Matrix.diag, Algebra.algebraMap_eq_smul_one]

/-- The diagonal representation loses no matrix information. -/
theorem eigenHom_injective : Function.Injective D.eigenHom := by
  intro A B h
  apply Subtype.ext
  apply D.matrixEquiv.injective
  obtain ⟨a, ha⟩ := D.matrixEquiv_span A.property
  obtain ⟨b, hb⟩ := D.matrixEquiv_span B.property
  rw [ha, hb]
  congr 1
  simpa [eigenHom, ha, hb] using h

/-- The eigenvalue function of an adjacency generator. -/
@[simp] theorem eigenHom_adjacency (i : I) :
    D.eigenHom ⟨S.adjacency ℝ i, S.adjacency_mem_span ℝ i⟩ = D.eigenvalue i := by
  simp [eigenHom, D.matrixEquiv_adjacency]

/-- A joint spectral index records the entire tuple of adjacency eigenvalues. -/
def JointIndex := Set.range (fun x : X => fun i : I => D.eigenvalue i x)

noncomputable instance : Fintype D.JointIndex :=
  (Set.finite_range (fun x : X => fun i : I => D.eigenvalue i x)).fintype

/-- The joint-eigenvalue class of a basis vector. -/
def jointClass (x : X) : D.JointIndex := ⟨fun i => D.eigenvalue i x, ⟨x, rfl⟩⟩

/-- Every joint spectral index occurs among the basis vectors. -/
theorem jointClass_surjective : Function.Surjective D.jointClass := by
  rintro ⟨f, ⟨x, rfl⟩⟩
  exact ⟨x, rfl⟩

/-- Equal joint classes have equal eigenvalues for every adjacency generator. -/
theorem jointClass_eq_iff (x y : X) :
    D.jointClass x = D.jointClass y ↔ ∀ i, D.eigenvalue i x = D.eigenvalue i y := by
  simp [jointClass, Subtype.ext_iff, funext_iff]

/-- All algebra eigenvalue functions are constant within a joint class. -/
theorem eigenHom_constant (A : S.boseMesner ℝ) (x y : X)
    (hxy : D.jointClass x = D.jointClass y) : D.eigenHom A x = D.eigenHom A y := by
  obtain ⟨c, hc⟩ := (S.mem_adjacencySpan_iff ℝ A.val).mp A.property
  have hmatrix : A = ∑ i, c i • (⟨S.adjacency ℝ i,
      S.adjacency_mem_span ℝ i⟩ : S.boseMesner ℝ) := by
    apply Subtype.ext
    simpa using hc.symm
  rw [hmatrix]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, D.eigenHom_adjacency]
  apply Finset.sum_congr rfl
  intro i _
  rw [(D.jointClass_eq_iff x y).mp hxy i]

/-- The image is the full algebra of functions constant on joint classes. -/
theorem eigenHom_range : D.eigenHom.range =
    FiniteFunctionAlgebra.blockAlgebra (R := ℝ) D.jointClass := by
  apply FiniteFunctionAlgebra.eq_blockAlgebra D.jointClass D.jointClass_surjective
  · rintro f ⟨A, rfl⟩
    exact D.eigenHom_constant A
  · intro x y hxy
    have h : ∃ i, D.eigenvalue i x ≠ D.eigenvalue i y := by
      by_contra! heq
      exact hxy ((D.jointClass_eq_iff x y).mpr heq)
    obtain ⟨i, hi⟩ := h
    refine ⟨D.eigenvalue i, ?_, hi⟩
    exact ⟨⟨S.adjacency ℝ i, S.adjacency_mem_span ℝ i⟩, D.eigenHom_adjacency i⟩

/-- Eigenvalue evaluation at one representative of each joint class. -/
def coordinateHom : S.boseMesner ℝ →ₐ[ℝ] (D.JointIndex → ℝ) :=
  (FiniteFunctionAlgebra.blockEquiv D.jointClass D.jointClass_surjective).toAlgHom.comp
    ((Subalgebra.equivOfEq _ _ D.eigenHom_range).toAlgHom.comp D.eigenHom.rangeRestrict)

/-- The coordinate homomorphism is injective. -/
theorem coordinateHom_injective : Function.Injective D.coordinateHom := by
  intro A B h
  apply D.eigenHom_injective
  funext x
  let r := FiniteFunctionAlgebra.representative D.jointClass D.jointClass_surjective
  have hr : D.jointClass (r (D.jointClass x)) = D.jointClass x :=
    FiniteFunctionAlgebra.representative_spec _ _ _
  calc
    D.eigenHom A x = D.eigenHom A (r (D.jointClass x)) := D.eigenHom_constant A x _ hr.symm
    _ = D.eigenHom B (r (D.jointClass x)) := congrFun h (D.jointClass x)
    _ = D.eigenHom B x := D.eigenHom_constant B _ x hr

/-- Finite exact interpolation proves that every function on the joint spectrum occurs. -/
theorem coordinateHom_surjective : Function.Surjective D.coordinateHom := by
  intro f
  let e := FiniteFunctionAlgebra.blockEquiv (R := ℝ) D.jointClass D.jointClass_surjective
  let t := Subalgebra.equivOfEq _ _ D.eigenHom_range
  let g := t.symm (e.symm f)
  obtain ⟨A, hA⟩ := D.eigenHom.rangeRestrict_surjective g
  refine ⟨A, ?_⟩
  change e (t (D.eigenHom.rangeRestrict A)) = f
  rw [hA]
  simp [g]

/-- The full algebra is isomorphic to functions on its finite joint spectrum. -/
def coordinateEquiv : S.boseMesner ℝ ≃ₐ[ℝ] (D.JointIndex → ℝ) :=
  AlgEquiv.ofBijective D.coordinateHom ⟨D.coordinateHom_injective, D.coordinateHom_surjective⟩

/-- The number of joint spectral blocks is proved equal to the number of relations. -/
theorem card_jointIndex : Fintype.card D.JointIndex = Fintype.card I := by
  have h : Module.finrank ℝ (S.boseMesner ℝ) = Fintype.card D.JointIndex := by
    simpa using D.coordinateEquiv.toLinearEquiv.finrank_eq
  rw [S.boseMesner_finrank] at h
  exact h.symm

end JointDiagonalization
end
end Delsarte.AssociationScheme
