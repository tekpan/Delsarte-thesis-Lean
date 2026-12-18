module
public import Delsarte.AssociationScheme.Algebra
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-! # Common orthonormal eigenbases, obtained from mathlib's joint spectral theorem -/
namespace Delsarte
open Matrix Module.End
noncomputable section

/-- Commuting real symmetric matrices have an actual common orthonormal eigenbasis. -/
theorem exists_joint_eigenbasis {X I : Type*} [Fintype X] [DecidableEq X]
    (A : I → Matrix X X ℝ) (hsym : ∀ i, (A i).IsSymm)
    (hcomm : ∀ i j, Commute (A i) (A j)) :
    ∃ b : OrthonormalBasis X ℝ (EuclideanSpace ℝ X),
      ∃ μ : I → X → ℝ, ∀ i x,
        (A i).toEuclideanLin (b x) = μ i x • b x := by
  classical
  let T : I → Module.End ℝ (EuclideanSpace ℝ X) := fun i => (A i).toEuclideanLin
  have ht : ∀ i, (T i).IsSymmetric := fun i =>
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr (hsym i))
  have hc : Pairwise (fun i j => Commute (T i) (T j)) := by
    intro i j _
    change (Matrix.toLpLinAlgEquiv 2) (A i) * (Matrix.toLpLinAlgEquiv 2) (A j) =
      (Matrix.toLpLinAlgEquiv 2) (A j) * (Matrix.toLpLinAlgEquiv 2) (A i)
    rw [← map_mul, ← map_mul, (hcomm i j).eq]
  let V (χ : I → ℝ) := ⨅ i, eigenspace (T i) (χ i)
  have hi : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute ht hc
  have ho := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ht
  let J := {χ : I → ℝ // V χ ≠ ⊥}
  let : Fintype J := hi.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hi' : DirectSum.IsInternal (fun χ : J => V χ.val) :=
    DirectSum.isInternal_ne_bot_iff.mpr hi
  have ho' : OrthogonalFamily ℝ (fun χ : J => V χ.val)
      (fun χ => (V χ.val).subtypeₗᵢ) := by
    intro a b hab
    exact ho (Subtype.val_injective.ne hab)
  let hdim : Module.finrank ℝ (EuclideanSpace ℝ X) = Fintype.card X :=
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

/-- The common eigenbasis is constructed from a symmetric scheme, not assumed as data. -/
theorem exists_adjacency_eigenbasis (S : AssociationScheme X I) (hS : S.IsSymmetric) :
    ∃ b : OrthonormalBasis X ℝ (EuclideanSpace ℝ X),
      ∃ μ : I → X → ℝ, ∀ i x,
        (S.adjacency ℝ i).toEuclideanLin (b x) = μ i x • b x :=
  exists_joint_eigenbasis (S.adjacency ℝ) (S.adjacency_isSymm hS)
    (S.adjacency_commute ℝ)

end AssociationScheme
end
end Delsarte
