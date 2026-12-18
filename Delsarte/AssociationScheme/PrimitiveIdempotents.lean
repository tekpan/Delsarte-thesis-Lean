module
public import Delsarte.AssociationScheme.SpectralAlgebra
public import Delsarte.AssociationScheme.Distribution

@[expose] public section

/-! # Primitive projections constructed inside the Bose–Mesner algebra -/
namespace Delsarte.AssociationScheme
open Finset Matrix
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I}

namespace JointDiagonalization
variable (D : S.JointDiagonalization)
local instance : DecidableEq D.JointIndex := Classical.decEq _

/-- Pull back a single coordinate indicator through the proved spectral algebra isomorphism. -/
def projector (k : D.JointIndex) : S.boseMesner ℝ :=
  D.coordinateEquiv.symm (Pi.single k 1)

/-- The joint spectral coordinates of a constructed projector are exactly a single indicator. -/
@[simp] theorem coordinate_projector (k : D.JointIndex) :
    D.coordinateEquiv (D.projector k) = Pi.single k 1 :=
  D.coordinateEquiv.apply_symm_apply _

/-- Every constructed projector is a nonzero algebra element. -/
theorem projector_ne_zero (k : D.JointIndex) : D.projector k ≠ 0 := by
  intro h
  have he := congrArg (fun A : S.boseMesner ℝ => D.coordinateEquiv A k) h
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
theorem projector_expansion (A : S.boseMesner ℝ) :
    ∑ k, D.coordinateEquiv A k • D.projector k = A := by
  apply D.coordinateEquiv.injective
  ext l
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]

/-- The constructed projections are linearly independent in the algebra. -/
theorem projector_linearIndependent : LinearIndependent ℝ D.projector := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h := congrArg (fun A : S.boseMesner ℝ => D.coordinateEquiv A k) hc
  simpa [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul] using h

/-- A constructed projector is primitive: no nontrivial idempotent lies under it. -/
theorem projector_atomic (k : D.JointIndex) (A : S.boseMesner ℝ)
    (hA : A * A = A) (hAk : A * D.projector k = A) : A = 0 ∨ A = D.projector k := by
  have hm (l : D.JointIndex) := congrArg
    (fun B : S.boseMesner ℝ => D.coordinateEquiv B l) hAk
  have hid : (D.coordinateEquiv A k) ^ 2 = D.coordinateEquiv A k := by
    simpa [pow_two] using congrArg
      (fun B : S.boseMesner ℝ => D.coordinateEquiv B k) hA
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
    (Fintype.card X : ℝ) • (D.projector k).val = (Matrix.of fun (_ _ : X) => (1 : ℝ)) := by
  let : Nonempty X := by
    obtain ⟨x, y, _⟩ := S.nonempty_relation 0
    exact ⟨x⟩
  let J : S.boseMesner ℝ := ⟨(Matrix.of fun (_ _ : X) => (1 : ℝ)), S.allOnes_mem_boseMesner ℝ⟩
  let f := D.coordinateEquiv J
  have hJ : J ≠ 0 := by
    intro h
    have he := congrArg (fun A : S.boseMesner ℝ => A.val (Classical.ofNonempty) (Classical.ofNonempty)) h
    simp [J, Matrix.of_apply] at he
  obtain ⟨k, hk⟩ : ∃ k, f k ≠ 0 := by
    by_contra! hz
    apply hJ
    apply D.coordinateEquiv.injective
    ext k
    simpa [f] using hz k
  obtain ⟨r, hr⟩ := S.boseMesner_mul_allOnes ℝ (D.projector k).property
  have hr' : D.projector k * J = r • J := Subtype.ext hr
  have hek := congrArg (fun A : S.boseMesner ℝ => D.coordinateEquiv A k) hr'
  have hr1 : r = 1 := by
    apply mul_right_cancel₀ hk
    simpa [f] using hek.symm
  have hsupport (l : D.JointIndex) (hl : l ≠ k) : f l = 0 := by
    have he := congrArg (fun A : S.boseMesner ℝ => D.coordinateEquiv A l) hr'
    simpa [f, hr1, Pi.single_apply, hl, eq_comm] using he.symm
  have hJmul : J * J = (Fintype.card X : ℝ) • J := by
    apply Subtype.ext
    ext x y
    simp [J, Matrix.mul_apply, Matrix.of_apply]
  have hfk : f k = (Fintype.card X : ℝ) := by
    have he := congrArg (fun A : S.boseMesner ℝ => D.coordinateEquiv A k) hJmul
    apply mul_right_cancel₀ hk
    simpa [f] using he
  have heq : (Fintype.card X : ℝ) • D.projector k = J := by
    apply D.coordinateEquiv.injective
    ext l
    by_cases hl : l = k
    · simp [hl, ← hfk, f]
    · simpa [Pi.single_apply, hl, eq_comm, f] using (hsupport l hl).symm
  exact ⟨k, congrArg Subtype.val heq⟩

end JointDiagonalization
end
end Delsarte.AssociationScheme
