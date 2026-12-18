module
public import Delsarte.AssociationScheme.Algebra
public import Delsarte.AssociationScheme.FiniteFunctionAlgebra
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Star.PartialIsometry
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection

@[expose] public section
open scoped ComplexOrder

/-!
# Complex spectral data for commutative association schemes (Theorem 2.2)

The construction uses the commuting Hermitian parts of the adjacency matrices
and the same finite interpolation as the symmetric case. It preserves the real API.

AI contributor: 6.3Astra adapted the existing real spectral construction to
complex commutative schemes and added the nonsymmetric cyclic group example.
-/
namespace Delsarte
open Matrix Module.End
noncomputable section

/-- Commuting complex Hermitian matrices have an actual common orthonormal eigenbasis. -/
theorem exists_joint_hermitian_eigenbasis {X I : Type*} [Fintype X] [DecidableEq X]
    (A : I → Matrix X X ℂ) (hsym : ∀ i, (A i).IsHermitian)
    (hcomm : ∀ i j, Commute (A i) (A j)) :
    ∃ b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X),
      ∃ μ : I → X → ℂ, ∀ i x,
        (A i).toEuclideanLin (b x) = μ i x • b x := by
  classical
  let T : I → Module.End ℂ (EuclideanSpace ℂ X) := fun i => (A i).toEuclideanLin
  have ht : ∀ i, (T i).IsSymmetric := fun i =>
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (hsym i)
  have hc : Pairwise (fun i j => Commute (T i) (T j)) := by
    intro i j _
    change (Matrix.toLpLinAlgEquiv 2) (A i) * (Matrix.toLpLinAlgEquiv 2) (A j) =
      (Matrix.toLpLinAlgEquiv 2) (A j) * (Matrix.toLpLinAlgEquiv 2) (A i)
    rw [← map_mul, ← map_mul, (hcomm i j).eq]
  let V (χ : I → ℂ) := ⨅ i, eigenspace (T i) (χ i)
  have hi : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute ht hc
  have ho := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ht
  let J := {χ : I → ℂ // V χ ≠ ⊥}
  let : Fintype J := hi.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hi' : DirectSum.IsInternal (fun χ : J => V χ.val) :=
    DirectSum.isInternal_ne_bot_iff.mpr hi
  have ho' : OrthogonalFamily ℂ (fun χ : J => V χ.val)
      (fun χ => (V χ.val).subtypeₗᵢ) := by
    intro a b hab
    exact ho (Subtype.val_injective.ne hab)
  let hdim : Module.finrank ℂ (EuclideanSpace ℂ X) = Fintype.card X :=
    finrank_euclideanSpace
  let b₀ := hi'.subordinateOrthonormalBasis hdim ho'
  let c : Fin (Fintype.card X) → J :=
    fun x => hi'.subordinateOrthonormalBasisIndex hdim x ho'
  refine ⟨b₀.reindex (Fintype.equivFin X).symm,
    fun i x => (c (Fintype.equivFin X x)).val i, ?_⟩
  intro i x
  have hm := hi'.subordinateOrthonormalBasis_subordinate hdim (Fintype.equivFin X x) ho'
  have he := (Submodule.mem_iInf _).mp hm i
  simpa [T, V, b₀, c, OrthonormalBasis.reindex_apply] using
    (Module.End.mem_eigenspace_iff.mp he)


namespace AssociationScheme
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]

/-- Commutative schemes need not be symmetric, but their complex adjacency
matrices have a common orthonormal eigenbasis. -/
theorem exists_complex_adjacency_eigenbasis (S : AssociationScheme X I) :
    ∃ b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X),
      ∃ μ : I → X → ℂ, ∀ i x,
        (S.adjacency ℂ i).toEuclideanLin (b x) = μ i x • b x := by
  classical
  let H : I ⊕ I → Matrix X X ℂ := Sum.elim
    (fun i => S.adjacency ℂ i + star (S.adjacency ℂ i))
    (fun i => Complex.I • (S.adjacency ℂ i - star (S.adjacency ℂ i)))
  have hH (a : I ⊕ I) : (H a).IsHermitian := by
    change star (H a) = H a
    cases a with
    | inl i => simp [H, add_comm]
    | inr i =>
      simp only [H, Sum.elim_inr, star_smul, star_sub, star_star]
      rw [show star Complex.I = -Complex.I from Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have hmem (a : I ⊕ I) : H a ∈ S.boseMesner ℂ := by
    cases a with
    | inl i =>
      exact (S.boseMesner ℂ).add_mem (S.adjacency_mem_span ℂ i)
        (S.star_mem_boseMesner ℂ (S.adjacency_mem_span ℂ i))
    | inr i =>
      exact (S.adjacencySpan ℂ).smul_mem _ ((S.adjacencySpan ℂ).sub_mem
        (S.adjacency_mem_span ℂ i) (S.star_mem_boseMesner ℂ (S.adjacency_mem_span ℂ i)))
  obtain ⟨b, μ, hμ⟩ := exists_joint_hermitian_eigenbasis H hH
    (fun a c => S.boseMesner_commute ℂ (hmem a) (hmem c))
  have hsplit (i : I) : S.adjacency ℂ i =
      (2 : ℂ)⁻¹ • (H (.inl i) - Complex.I • H (.inr i)) := by
    simp only [H, Sum.elim_inl, Sum.elim_inr, smul_smul, Complex.I_mul_I,
      neg_one_smul, sub_neg_eq_add]
    module
  refine ⟨b, fun i x => (2 : ℂ)⁻¹ * (μ (.inl i) x - Complex.I * μ (.inr i) x), ?_⟩
  intro i x
  conv_lhs => rw [hsplit i]
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, hμ,
    smul_smul]
  rw [← sub_smul, smul_smul]

end AssociationScheme
end
end Delsarte

namespace Delsarte.AssociationScheme
open Finset Matrix
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]

/-- A common orthonormal diagonalization; existence is proved for commutative schemes below. -/
structure ComplexJointDiagonalization (S : AssociationScheme X I) where
  /-- The actual orthonormal basis. -/
  basis : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)
  /-- The eigenvalue of each adjacency matrix on each basis vector. -/
  eigenvalue : I → X → ℂ
  /-- The checked common-eigenvector identity. -/
  eigenvector : ∀ i x,
    (S.adjacency ℂ i).toEuclideanLin (basis x) = eigenvalue i x • basis x

/-- Construct the common diagonalization from the scheme axioms. -/
def complexJointDiagonalization (S : AssociationScheme X I) :
    S.ComplexJointDiagonalization :=
  let b := (S.exists_complex_adjacency_eigenbasis).choose
  let h := (S.exists_complex_adjacency_eigenbasis).choose_spec
  ⟨b, h.choose, h.choose_spec⟩

namespace ComplexJointDiagonalization
variable {S : AssociationScheme X I} (D : S.ComplexJointDiagonalization)

/-- Change from standard coordinates to the common orthonormal eigenbasis. -/
def matrixEquiv : Matrix X X ℂ ≃ₐ[ℂ] Matrix X X ℂ :=
  (Matrix.toLpLinAlgEquiv 2).trans (LinearMap.toMatrixAlgEquiv D.basis.toBasis)

/-- The common eigenvector equations give actual diagonal adjacency matrices. -/
theorem matrixEquiv_adjacency (i : I) :
    D.matrixEquiv (S.adjacency ℂ i) = Matrix.diagonal (D.eigenvalue i) := by
  ext x y
  change (LinearMap.toMatrix D.basis.toBasis D.basis.toBasis
    (S.adjacency ℂ i).toEuclideanLin) x y = _
  rw [LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [D.eigenvector]
  by_cases hxy : x = y <;> simp [hxy]

/-- Every matrix in the adjacency span becomes diagonal, with its explicit eigenvalue sum. -/
theorem matrixEquiv_span {A : Matrix X X ℂ} (hA : A ∈ S.boseMesner ℂ) :
    ∃ f : X → ℂ, D.matrixEquiv A = Matrix.diagonal f := by
  obtain ⟨c, rfl⟩ := (S.mem_adjacencySpan_iff ℂ A).mp hA
  refine ⟨fun x => ∑ i, c i * D.eigenvalue i x, ?_⟩
  simp only [map_sum, map_smul, D.matrixEquiv_adjacency]
  ext x y
  simp [Matrix.sum_apply, Matrix.diagonal_apply]

/-- The eigenvalue homomorphism on the entire constructed Bose–Mesner algebra. -/
def eigenHom : S.boseMesner ℂ →ₐ[ℂ] (X → ℂ) where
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
    D.eigenHom ⟨S.adjacency ℂ i, S.adjacency_mem_span ℂ i⟩ = D.eigenvalue i := by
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
theorem eigenHom_constant (A : S.boseMesner ℂ) (x y : X)
    (hxy : D.jointClass x = D.jointClass y) : D.eigenHom A x = D.eigenHom A y := by
  obtain ⟨c, hc⟩ := (S.mem_adjacencySpan_iff ℂ A.val).mp A.property
  have hmatrix : A = ∑ i, c i • (⟨S.adjacency ℂ i,
      S.adjacency_mem_span ℂ i⟩ : S.boseMesner ℂ) := by
    apply Subtype.ext
    simpa using hc.symm
  rw [hmatrix]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, D.eigenHom_adjacency]
  apply Finset.sum_congr rfl
  intro i _
  rw [(D.jointClass_eq_iff x y).mp hxy i]

/-- The image is the full algebra of functions constant on joint classes. -/
theorem eigenHom_range : D.eigenHom.range =
    FiniteFunctionAlgebra.blockAlgebra (R := ℂ) D.jointClass := by
  apply FiniteFunctionAlgebra.eq_blockAlgebra D.jointClass D.jointClass_surjective
  · rintro f ⟨A, rfl⟩
    exact D.eigenHom_constant A
  · intro x y hxy
    have h : ∃ i, D.eigenvalue i x ≠ D.eigenvalue i y := by
      by_contra! heq
      exact hxy ((D.jointClass_eq_iff x y).mpr heq)
    obtain ⟨i, hi⟩ := h
    refine ⟨D.eigenvalue i, ?_, hi⟩
    exact ⟨⟨S.adjacency ℂ i, S.adjacency_mem_span ℂ i⟩, D.eigenHom_adjacency i⟩

/-- Eigenvalue evaluation at one representative of each joint class. -/
def coordinateHom : S.boseMesner ℂ →ₐ[ℂ] (D.JointIndex → ℂ) :=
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
  let e := FiniteFunctionAlgebra.blockEquiv (R := ℂ) D.jointClass D.jointClass_surjective
  let t := Subalgebra.equivOfEq _ _ D.eigenHom_range
  let g := t.symm (e.symm f)
  obtain ⟨A, hA⟩ := D.eigenHom.rangeRestrict_surjective g
  refine ⟨A, ?_⟩
  change e (t (D.eigenHom.rangeRestrict A)) = f
  rw [hA]
  simp [g]

/-- The full algebra is isomorphic to functions on its finite joint spectrum. -/
def coordinateEquiv : S.boseMesner ℂ ≃ₐ[ℂ] (D.JointIndex → ℂ) :=
  AlgEquiv.ofBijective D.coordinateHom ⟨D.coordinateHom_injective, D.coordinateHom_surjective⟩

/-- The number of joint spectral blocks is proved equal to the number of relations. -/
theorem card_jointIndex : Fintype.card D.JointIndex = Fintype.card I := by
  have h : Module.finrank ℂ (S.boseMesner ℂ) = Fintype.card D.JointIndex := by
    simpa using D.coordinateEquiv.toLinearEquiv.finrank_eq
  rw [S.boseMesner_finrank] at h
  exact h.symm

end ComplexJointDiagonalization
end
end Delsarte.AssociationScheme

namespace Delsarte.AssociationScheme
open Finset Matrix
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I}

namespace ComplexJointDiagonalization
variable (D : S.ComplexJointDiagonalization)
local instance : DecidableEq D.JointIndex := Classical.decEq _

/-- Pull back a single coordinate indicator through the proved spectral algebra isomorphism. -/
def projector (k : D.JointIndex) : S.boseMesner ℂ :=
  D.coordinateEquiv.symm (Pi.single k 1)

/-- The joint spectral coordinates of a constructed projector are exactly a single indicator. -/
@[simp] theorem coordinate_projector (k : D.JointIndex) :
    D.coordinateEquiv (D.projector k) = Pi.single k 1 :=
  D.coordinateEquiv.apply_symm_apply _

/-- Every constructed projector is a nonzero algebra element. -/
theorem projector_ne_zero (k : D.JointIndex) : D.projector k ≠ 0 := by
  intro h
  have he := congrArg (fun A : S.boseMesner ℂ => D.coordinateEquiv A k) h
  simp at he

/-- Every constructed projector is idempotent. -/
theorem projector_idempotent (k : D.JointIndex) : D.projector k * D.projector k = D.projector k := by
  apply D.coordinateEquiv.injective
  ext l
  simp [Pi.single_apply]

/-- Distinct constructed projectors are orthogonal under multiplication. -/
theorem projector_mul_eq_zero (k l : D.JointIndex) (hkl : k ≠ l) :
    D.projector k * D.projector l = 0 := by
  apply D.coordinateEquiv.injective
  ext m
  by_cases hmk : m = k <;> by_cases hml : m = l <;>
    simp_all

/-- The constructed projectors sum to the identity element. -/
theorem sum_projector : ∑ k, D.projector k = 1 := by
  apply D.coordinateEquiv.injective
  ext l
  simp [Finset.sum_apply, Pi.single_apply]

/-- Spectral-coordinate expansion of every element in the actual Bose–Mesner algebra. -/
theorem projector_expansion (A : S.boseMesner ℂ) :
    ∑ k, D.coordinateEquiv A k • D.projector k = A := by
  apply D.coordinateEquiv.injective
  ext l
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]

/-- The constructed projections are linearly independent in the algebra. -/
theorem projector_linearIndependent : LinearIndependent ℂ D.projector := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h := congrArg (fun A : S.boseMesner ℂ => D.coordinateEquiv A k) hc
  simpa [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul] using h

/-- A constructed projector is primitive: no nontrivial idempotent lies under it. -/
theorem projector_atomic (k : D.JointIndex) (A : S.boseMesner ℂ)
    (hA : A * A = A) (hAk : A * D.projector k = A) : A = 0 ∨ A = D.projector k := by
  have hm (l : D.JointIndex) := congrArg
    (fun B : S.boseMesner ℂ => D.coordinateEquiv B l) hAk
  have hid : (D.coordinateEquiv A k) ^ 2 = D.coordinateEquiv A k := by
    simpa [pow_two] using congrArg
      (fun B : S.boseMesner ℂ => D.coordinateEquiv B k) hA
  rcases eq_zero_or_one_of_sq_eq_self hid with hk | hk
  · left
    apply D.coordinateEquiv.injective
    ext l
    by_cases hl : l = k
    · simpa [hl] using hk
    · simpa [Pi.single_apply, hl, eq_comm] using (hm l).symm
  · right
    apply D.coordinateEquiv.injective
    ext l
    by_cases hl : l = k
    · simp [hl, hk]
    · simpa [Pi.single_apply, hl, eq_comm] using (hm l).symm

/-- The principal projector is forced by regularity and the all-one matrix, not chosen axiomatically. -/
theorem exists_principal_projector : ∃ k : D.JointIndex,
    (Fintype.card X : ℂ) • (D.projector k).val = (Matrix.of fun (_ _ : X) => (1 : ℂ)) := by
  let : Nonempty X := by
    obtain ⟨x, y, _⟩ := S.nonempty_relation 0
    exact ⟨x⟩
  let J : S.boseMesner ℂ := ⟨(Matrix.of fun (_ _ : X) => (1 : ℂ)), S.allOnes_mem_boseMesner ℂ⟩
  let f := D.coordinateEquiv J
  have hJ : J ≠ 0 := by
    intro h
    have he := congrArg (fun A : S.boseMesner ℂ => A.val (Classical.ofNonempty) (Classical.ofNonempty)) h
    simp [J, Matrix.of_apply] at he
  obtain ⟨k, hk⟩ : ∃ k, f k ≠ 0 := by
    by_contra! hz
    apply hJ
    apply D.coordinateEquiv.injective
    ext k
    simpa [f] using hz k
  obtain ⟨r, hr⟩ := S.boseMesner_mul_allOnes ℂ (D.projector k).property
  have hr' : D.projector k * J = r • J := Subtype.ext hr
  have hek := congrArg (fun A : S.boseMesner ℂ => D.coordinateEquiv A k) hr'
  have hr1 : r = 1 := by
    apply mul_right_cancel₀ hk
    simpa [f] using hek.symm
  have hsupport (l : D.JointIndex) (hl : l ≠ k) : f l = 0 := by
    have he := congrArg (fun A : S.boseMesner ℂ => D.coordinateEquiv A l) hr'
    simpa [f, hr1, Pi.single_apply, hl, eq_comm] using he.symm
  have hJmul : J * J = (Fintype.card X : ℂ) • J := by
    apply Subtype.ext
    ext x y
    simp [J, Matrix.mul_apply, Matrix.of_apply]
  have hfk : f k = (Fintype.card X : ℂ) := by
    have he := congrArg (fun A : S.boseMesner ℂ => D.coordinateEquiv A k) hJmul
    apply mul_right_cancel₀ hk
    simpa [f] using he
  have heq : (Fintype.card X : ℂ) • D.projector k = J := by
    apply D.coordinateEquiv.injective
    ext l
    by_cases hl : l = k
    · simp [hl, ← hfk, f]
    · simpa [Pi.single_apply, hl, eq_comm, f] using (hsupport l hl).symm
  exact ⟨k, congrArg Subtype.val heq⟩

end ComplexJointDiagonalization
end
end Delsarte.AssociationScheme

namespace Delsarte.AssociationScheme
open Finset Matrix
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable (S : AssociationScheme X I)

/-- A full primitive projection system, with normalization and spanning proved explicitly. -/
structure ComplexCanonicalSpectralData where
  /-- Primitive projections in the complex Bose–Mesner algebra. -/
  projection : I → Matrix X X ℂ
  /-- The second eigenmatrix, relation index first. -/
  Q : Matrix I I ℂ
  /-- Each projection is Hermitian. -/
  hermitian : ∀ i, (projection i).IsHermitian
  /-- Each projection is idempotent. -/
  idempotent : ∀ i, projection i * projection i = projection i
  /-- Expansion of each scaled projection in adjacency matrices. -/
  expansion : ∀ i, (Fintype.card X : ℂ) • projection i = ∑ j, Q j i • S.adjacency ℂ j
  /-- The zeroth projection is the normalized all-one matrix. -/
  principal : (Fintype.card X : ℂ) • projection 0 = Matrix.of (fun _ _ => 1)
  /-- Every projection is nonzero. -/
  nonzero : ∀ i, projection i ≠ 0
  /-- Different projection ranges are orthogonal. -/
  orthogonal : ∀ i j, i ≠ j → projection i * projection j = 0
  /-- The projection ranges exhaust the vertex space. -/
  complete : ∑ i, projection i = 1
  /-- The projections form a linearly independent family. -/
  independent : LinearIndependent ℂ projection
  /-- The projections span the actual adjacency algebra. -/
  spanning : ∀ A ∈ S.boseMesner ℂ, ∃ c : I → ℂ, ∑ i, c i • projection i = A

/-- Construct every field of the primitive spectral system from the combinatorial
scheme axioms. No diagonalization or projection is an input. -/
def complexCanonicalSpectralData : S.ComplexCanonicalSpectralData := by
  classical
  let D := S.complexJointDiagonalization
  let k₀ := Classical.choose D.exists_principal_projector
  have hk₀ := Classical.choose_spec D.exists_principal_projector
  let e₀ : I ≃ D.JointIndex := Fintype.equivOfCardEq D.card_jointIndex.symm
  let e := e₀.trans (Equiv.swap (e₀ 0) k₀)
  have he₀ : e 0 = k₀ := by simp [e]
  let E (i : I) : Matrix X X ℂ := (D.projector (e i)).val
  let Q (j i : I) : ℂ := S.adjacencyCoordinates ℂ
    ((Fintype.card X : ℂ) • D.projector (e i)) j
  have hEid (i : I) : E i * E i = E i :=
    congrArg Subtype.val (D.projector_idempotent (e i))
  have hEind : LinearIndependent ℂ E := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hz : (∑ j, c j • D.projector (e j)) = 0 := by
      apply Subtype.ext
      simpa [E] using hc
    have he := congrArg (fun A : S.boseMesner ℂ => D.coordinateEquiv A (e i)) hz
    simpa [Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, e.injective.eq_iff] using he
  refine {
    projection := E
    Q := Q
    hermitian := fun i =>
      (show IsIdempotentElem (E i) from hEid i).isSelfAdjoint_iff_isStarNormal.mpr
        (S.boseMesner_normal ℂ (D.projector (e i)).property)
    idempotent := hEid
    expansion := ?_
    principal := ?_
    nonzero := ?_
    orthogonal := ?_
    complete := ?_
    independent := hEind
    spanning := ?_
  }
  · intro i
    exact (S.sum_adjacencyCoordinates ℂ ((Fintype.card X : ℂ) • D.projector (e i))).symm
  · simpa [E, he₀] using hk₀
  · intro i h
    apply D.projector_ne_zero (e i)
    exact Subtype.ext h
  · intro i j hij
    exact congrArg Subtype.val (D.projector_mul_eq_zero (e i) (e j) (e.injective.ne hij))
  · have he : ∑ i, D.projector (e i) = ∑ k, D.projector k :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hh := he.trans D.sum_projector
    simpa [E] using congrArg Subtype.val hh
  · intro A hA
    let A' : S.boseMesner ℂ := ⟨A, hA⟩
    refine ⟨fun i => D.coordinateEquiv A' (e i), ?_⟩
    have he : (∑ i, D.coordinateEquiv A' (e i) • D.projector (e i)) =
        ∑ k, D.coordinateEquiv A' k • D.projector k :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hh := he.trans (D.projector_expansion A')
    simpa [E, A'] using congrArg Subtype.val hh

namespace ComplexCanonicalSpectralData
variable {S} (D : S.ComplexCanonicalSpectralData)

/-- The principal column of the constructed second eigenmatrix is all ones. -/
@[simp] theorem Q_zero (i : I) : D.Q i 0 = 1 := by
  obtain ⟨x, y, hxy⟩ := S.nonempty_relation i
  have h : Matrix.of (fun (_ _ : X) => (1 : ℂ)) =
      ∑ j, D.Q j 0 • S.adjacency ℂ j := D.principal.symm.trans (D.expansion 0)
  have he := congrArg (fun A : Matrix X X ℂ => A x y) h
  simpa [Matrix.sum_apply, Matrix.of_apply, adjacency, hxy] using he.symm

/-- Every constructed spectral projection belongs to the proved adjacency algebra. -/
theorem projection_mem (i : I) : D.projection i ∈ S.boseMesner ℂ := by
  let : Nonempty X := by
    obtain ⟨x, y, _⟩ := S.nonempty_relation 0
    exact ⟨x⟩
  have hv : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hmem : (Fintype.card X : ℂ) • D.projection i ∈ S.adjacencySpan ℂ := by
    rw [D.expansion]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (S.adjacency_mem_span ℂ j)
  have h := (S.adjacencySpan ℂ).smul_mem (Fintype.card X : ℂ)⁻¹ hmem
  simpa [smul_smul, hv] using h

/-- Every canonical projection is primitive in the actual Bose–Mesner algebra. -/
theorem projection_atomic (i : I) (A : Matrix X X ℂ) (hA : A ∈ S.boseMesner ℂ)
    (hid : A * A = A) (hAi : A * D.projection i = A) :
    A = 0 ∨ A = D.projection i := by
  obtain ⟨c, hc⟩ := D.spanning A hA
  have hprod : (∑ j, c j • D.projection j) * D.projection i = c i • D.projection i := by
    rw [Finset.sum_mul]
    rw [Finset.sum_eq_single i]
    · rw [smul_mul_assoc, D.idempotent]
    · intro j _ hji
      rw [smul_mul_assoc, D.orthogonal j i hji, smul_zero]
    · simp
  have hcol : c i • D.projection i = A := by rw [← hprod, hc, hAi]
  have hcoef : (c i * c i) • D.projection i = c i • D.projection i := by
    simpa only [← hcol, smul_mul_smul_comm, D.idempotent] using hid
  have hsquare : (c i) ^ 2 = c i := by
    simpa [pow_two] using D.independent.smul_left_injective i hcoef
  rcases eq_zero_or_one_of_sq_eq_self hsquare with hzero | hone
  · left
    simpa [hzero] using hcol.symm
  · right
    simpa [hone] using hcol.symm

end ComplexCanonicalSpectralData
end
end Delsarte.AssociationScheme

namespace Delsarte.AssociationScheme
open Finset Matrix
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I}

namespace ComplexCanonicalSpectralData
variable (D : S.ComplexCanonicalSpectralData)

/-- The first eigenmatrix is the actual expansion of adjacency matrices in primitive projections. -/
def P : Matrix I I ℂ := Matrix.of fun j i =>
  Classical.choose (D.spanning (S.adjacency ℂ i) (S.adjacency_mem_span ℂ i)) j

/-- The first-eigenmatrix expansion, with the thesis's row and column convention. -/
theorem P_expansion (i : I) : ∑ j, D.P j i • D.projection j = S.adjacency ℂ i :=
  Classical.choose_spec (D.spanning (S.adjacency ℂ i) (S.adjacency_mem_span ℂ i))

/-- Linear independence of primitive projections gives uniqueness of every expansion. -/
theorem projection_coefficients_eq (c d : I → ℂ)
    (h : (∑ j, c j • D.projection j) = ∑ j, d j • D.projection j) : c = d := by
  have hi := D.independent
  rw [Fintype.linearIndependent_iff] at hi
  have hz : (∑ j, (c j - d j) • D.projection j) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  funext j
  exact sub_eq_zero.mp (hi (fun j => c j - d j) hz j)

/-- The second and first eigenmatrices are inverses up to the ambient cardinality. -/
theorem P_mul_Q : D.P * D.Q = (Fintype.card X : ℂ) • (1 : Matrix I I ℂ) := by
  ext k j
  have hsum : (∑ l, (∑ i, D.P l i * D.Q i j) • D.projection l) =
      (Fintype.card X : ℂ) • D.projection j := by
    calc
      _ = ∑ i, D.Q i j • (∑ l, D.P l i • D.projection l) := by
        simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        rw [mul_comm]
      _ = ∑ i, D.Q i j • S.adjacency ℂ i := by simp_rw [D.P_expansion]
      _ = _ := (D.expansion j).symm
  have hc := D.projection_coefficients_eq (fun l => ∑ i, D.P l i * D.Q i j)
    (fun l => if l = j then (Fintype.card X : ℂ) else 0) (by simpa using hsum)
  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using congrFun hc k

/-- The inverse identity also holds in the opposite order. -/
theorem Q_mul_P : D.Q * D.P = (Fintype.card X : ℂ) • (1 : Matrix I I ℂ) := by
  let : Nonempty X := by
    obtain ⟨x, y, _⟩ := S.nonempty_relation 0
    exact ⟨x⟩
  have hv : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hleft : ((Fintype.card X : ℂ)⁻¹ • D.P) * D.Q = 1 := by
    rw [smul_mul_assoc, D.P_mul_Q, smul_smul]
    simp [hv]
  have hright := (mul_eq_one_comm).mp hleft
  calc
    D.Q * D.P = (Fintype.card X : ℂ) •
        ((Fintype.card X : ℂ)⁻¹ • (D.Q * D.P)) := by simp [smul_smul, hv]
    _ = (Fintype.card X : ℂ) • (D.Q * ((Fintype.card X : ℂ)⁻¹ • D.P)) := by
      rw [mul_smul_comm]
    _ = _ := by rw [hright]

/-- The principal adjacency matrix has eigenvalue one on every projection range. -/
@[simp] theorem P_zero (j : I) : D.P j 0 = 1 := by
  have h : (∑ k, D.P k 0 • D.projection k) = ∑ k, (1 : ℂ) • D.projection k := by
    simpa [D.complete] using D.P_expansion 0
  exact congrFun (D.projection_coefficients_eq _ _ h) j

/-- An adjacency matrix acts by its corresponding eigenvalue on each projection range. -/
theorem adjacency_mul_projection (i j : I) :
    S.adjacency ℂ i * D.projection j = D.P j i • D.projection j := by
  rw [← D.P_expansion i, Finset.sum_mul, Finset.sum_eq_single j]
  · rw [smul_mul_assoc, D.idempotent]
  · intro k _ hkj
    rw [smul_mul_assoc, D.orthogonal k j hkj, smul_zero]
  · simp

/-- Applying the second and then first eigenmatrix recovers the original vector,
with the ambient-cardinality normalization. -/
theorem transform_Q_P (a : I → ℂ) (k : I) :
    (∑ j, (∑ i, a i * D.Q i j) * D.P j k) = (Fintype.card X : ℂ) * a k := by
  calc
    _ = ∑ i, a i * (∑ j, D.Q i j * D.P j k) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      change (∑ i, a i * (D.Q * D.P) i k) = _
      rw [D.Q_mul_P]
      simp [Matrix.smul_apply, Matrix.one_apply, mul_ite, mul_comm]

end ComplexCanonicalSpectralData
end
end Delsarte.AssociationScheme

namespace Delsarte.AssociationScheme
open Finset Matrix
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I}

/-- Nonemptiness of the diagonal relation makes the number of points nonzero. -/
theorem card_ne_zero_complex (S : AssociationScheme X I) : (Fintype.card X : ℂ) ≠ 0 := by
  let : Nonempty X := by
    obtain ⟨x, _, _⟩ := S.nonempty_relation 0
    exact ⟨x⟩
  exact_mod_cast Fintype.card_ne_zero

namespace ComplexCanonicalSpectralData
variable (D : S.ComplexCanonicalSpectralData)

/-- Original (2.17): each entry of a primitive idempotent is determined by the
relation between its two points. -/
theorem projection_apply (j : I) (x y : X) :
    D.projection j x y = D.Q (S.relation x y) j / Fintype.card X := by
  have h := congrFun (congrFun (D.expansion j) x) y
  have hs : (∑ i, D.Q i j • S.adjacency ℂ i) x y = D.Q (S.relation x y) j := by
    rw [Matrix.sum_apply]
    simp [adjacency]
  rw [hs, Matrix.smul_apply, smul_eq_mul] at h
  rw [eq_div_iff S.card_ne_zero_complex, mul_comm, h]

/-- Multiplicity, represented by the complex trace (proved to be a natural number). -/
def multiplicity (j : I) : ℂ := (D.projection j).trace

/-- Original (2.18): the multiplicity is the rank of the primitive idempotent. -/
theorem multiplicity_eq_rank (j : I) : D.multiplicity j = (D.projection j).rank := by
  let f := (D.projection j).mulVecLin
  have hf : IsIdempotentElem f := by
    change f * f = f
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, D.idempotent]
  have ht := (LinearMap.IsIdempotentElem.isProj_range f hf).trace
  rw [Matrix.trace_mulVecLin_eq] at ht
  rw [multiplicity, ht, ← Matrix.finrank_range_mulVecLin]

/-- Each complex primitive projection is positive semidefinite. -/
theorem projection_posSemidef (j : I) : (D.projection j).PosSemidef := by
  simpa only [(D.hermitian j).eq, D.idempotent j] using
    Matrix.posSemidef_conjTranspose_mul_self (D.projection j)

/-- Nonzero primitive projections have positive rank, hence positive integral trace. -/
theorem multiplicity_rank_pos (j : I) : 0 < (D.projection j).rank := by
  by_contra! h
  have hr : (D.projection j).rank = 0 := Nat.eq_zero_of_le_zero h
  rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at hr
  exact D.nonzero j (Matrix.mulVecLin_injective (hr.trans Matrix.mulVecLin_zero.symm))

/-- Original (2.18): the zeroth column of `P` is the valency vector. -/
theorem P_principal (i : I) : D.P 0 i = S.valency i := by
  let : Nonempty X := by
    obtain ⟨x, _, _⟩ := S.nonempty_relation 0
    exact ⟨x⟩
  let x : X := Classical.ofNonempty
  have h := D.adjacency_mul_projection i 0
  have hJ : S.adjacency ℂ i * ((Fintype.card X : ℂ) • D.projection 0) =
      D.P 0 i • ((Fintype.card X : ℂ) • D.projection 0) := by
    rw [mul_smul_comm, h, smul_comm]
  rw [D.principal, S.adjacency_mul_allOnes] at hJ
  have he := congrArg (fun A : Matrix X X ℂ => A x x) hJ
  simpa using he.symm


/-- The second eigenmatrix's zeroth row consists of multiplicities. -/
theorem Q_principal (j : I) : D.Q 0 j = D.multiplicity j := by
  have hdiag (x : X) : S.relation x x = 0 := (S.diagonal x x).2 rfl
  simp only [multiplicity, Matrix.trace, Matrix.diag, D.projection_apply, hdiag,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [S.card_ne_zero_complex]

end ComplexCanonicalSpectralData
end
end Delsarte.AssociationScheme
