module
public import Delsarte.AssociationScheme.PrimitiveIdempotents

@[expose] public section

/-! # Spectral data constructed from symmetric association schemes -/
namespace Delsarte.AssociationScheme
open Finset Matrix
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable (S : AssociationScheme X I)

/-- A full primitive projection system, with normalization and spanning proved explicitly. -/
structure CanonicalSpectralData extends S.SpectralData where
  /-- The zeroth projection is the normalized all-one matrix. -/
  principal : (Fintype.card X : ℝ) • projection 0 = Matrix.of (fun _ _ => 1)
  /-- Every projection is nonzero. -/
  nonzero : ∀ i, projection i ≠ 0
  /-- Different projection ranges are orthogonal. -/
  orthogonal : ∀ i j, i ≠ j → projection i * projection j = 0
  /-- The projection ranges exhaust the vertex space. -/
  complete : ∑ i, projection i = 1
  /-- The projections form a linearly independent family. -/
  independent : LinearIndependent ℝ projection
  /-- The projections span the actual adjacency algebra. -/
  spanning : ∀ A ∈ S.boseMesner ℝ, ∃ c : I → ℝ, ∑ i, c i • projection i = A

/-- Construct every field of the primitive spectral system from the combinatorial
scheme axioms and relation symmetry. No diagonalization or projection is an input. -/
def canonicalSpectralData (hS : S.IsSymmetric) : S.CanonicalSpectralData := by
  classical
  let D := S.jointDiagonalization hS
  let k₀ := Classical.choose D.exists_principal_projector
  have hk₀ := Classical.choose_spec D.exists_principal_projector
  let e₀ : I ≃ D.JointIndex := Fintype.equivOfCardEq D.card_jointIndex.symm
  let e := e₀.trans (Equiv.swap (e₀ 0) k₀)
  have he₀ : e 0 = k₀ := by simp [e]
  let E (i : I) : Matrix X X ℝ := (D.projector (e i)).val
  let Q (j i : I) : ℝ := S.adjacencyCoordinates ℝ
    ((Fintype.card X : ℝ) • D.projector (e i)) j
  have hEid (i : I) : E i * E i = E i :=
    congrArg Subtype.val (D.projector_idempotent (e i))
  have hEind : LinearIndependent ℝ E := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hz : (∑ j, c j • D.projector (e j)) = 0 := by
      apply Subtype.ext
      simpa [E] using hc
    have he := congrArg (fun A : S.boseMesner ℝ => D.coordinateEquiv A (e i)) hz
    simpa [Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, e.injective.eq_iff] using he
  refine {
    projection := E
    Q := Q
    symmetric := fun i => S.boseMesner_isSymm hS (D.projector (e i)).property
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
    exact (S.sum_adjacencyCoordinates ℝ ((Fintype.card X : ℝ) • D.projector (e i))).symm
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
    let A' : S.boseMesner ℝ := ⟨A, hA⟩
    refine ⟨fun i => D.coordinateEquiv A' (e i), ?_⟩
    have he : (∑ i, D.coordinateEquiv A' (e i) • D.projector (e i)) =
        ∑ k, D.coordinateEquiv A' k • D.projector k :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hh := he.trans (D.projector_expansion A')
    simpa [E, A'] using congrArg Subtype.val hh

namespace CanonicalSpectralData
variable {S} (D : S.CanonicalSpectralData)

/-- The principal column of the constructed second eigenmatrix is all ones. -/
@[simp] theorem Q_zero (i : I) : D.Q i 0 = 1 := by
  obtain ⟨x, y, hxy⟩ := S.nonempty_relation i
  have h : Matrix.of (fun (_ _ : X) => (1 : ℝ)) =
      ∑ j, D.Q j 0 • S.adjacency ℝ j := D.principal.symm.trans (D.expansion 0)
  have he := congrArg (fun A : Matrix X X ℝ => A x y) h
  simpa [Matrix.sum_apply, Matrix.of_apply, adjacency, hxy] using he.symm

/-- Every constructed spectral projection belongs to the proved adjacency algebra. -/
theorem projection_mem (i : I) : D.projection i ∈ S.boseMesner ℝ := by
  let : Nonempty X := by
    obtain ⟨x, y, _⟩ := S.nonempty_relation 0
    exact ⟨x⟩
  have hv : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hmem : (Fintype.card X : ℝ) • D.projection i ∈ S.adjacencySpan ℝ := by
    rw [D.expansion]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (S.adjacency_mem_span ℝ j)
  have h := (S.adjacencySpan ℝ).smul_mem (Fintype.card X : ℝ)⁻¹ hmem
  simpa [smul_smul, hv] using h

/-- Every canonical projection is primitive in the actual Bose–Mesner algebra. -/
theorem projection_atomic (i : I) (A : Matrix X X ℝ) (hA : A ∈ S.boseMesner ℝ)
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

end CanonicalSpectralData
end
end Delsarte.AssociationScheme
