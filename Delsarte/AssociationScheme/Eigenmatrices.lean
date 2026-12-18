module
public import Delsarte.AssociationScheme.CanonicalSpectrum

@[expose] public section

/-! # The two eigenmatrix expansions and their inverse identities -/
namespace Delsarte.AssociationScheme
open Finset Matrix
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I}

namespace CanonicalSpectralData
variable (D : S.CanonicalSpectralData)

/-- The first eigenmatrix is the actual expansion of adjacency matrices in primitive projections. -/
def P : Matrix I I ℝ := Matrix.of fun j i =>
  Classical.choose (D.spanning (S.adjacency ℝ i) (S.adjacency_mem_span ℝ i)) j

/-- The first-eigenmatrix expansion, with the thesis's row and column convention. -/
theorem P_expansion (i : I) : ∑ j, D.P j i • D.projection j = S.adjacency ℝ i :=
  Classical.choose_spec (D.spanning (S.adjacency ℝ i) (S.adjacency_mem_span ℝ i))

/-- Linear independence of primitive projections gives uniqueness of every expansion. -/
theorem projection_coefficients_eq (c d : I → ℝ)
    (h : (∑ j, c j • D.projection j) = ∑ j, d j • D.projection j) : c = d := by
  have hi := D.independent
  rw [Fintype.linearIndependent_iff] at hi
  have hz : (∑ j, (c j - d j) • D.projection j) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  funext j
  exact sub_eq_zero.mp (hi (fun j => c j - d j) hz j)

/-- The second and first eigenmatrices are inverses up to the ambient cardinality. -/
theorem P_mul_Q : D.P * D.Q = (Fintype.card X : ℝ) • (1 : Matrix I I ℝ) := by
  ext k j
  have hsum : (∑ l, (∑ i, D.P l i * D.Q i j) • D.projection l) =
      (Fintype.card X : ℝ) • D.projection j := by
    calc
      _ = ∑ i, D.Q i j • (∑ l, D.P l i • D.projection l) := by
        simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        rw [mul_comm]
      _ = ∑ i, D.Q i j • S.adjacency ℝ i := by simp_rw [D.P_expansion]
      _ = _ := (D.expansion j).symm
  have hc := D.projection_coefficients_eq (fun l => ∑ i, D.P l i * D.Q i j)
    (fun l => if l = j then (Fintype.card X : ℝ) else 0) (by simpa using hsum)
  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using congrFun hc k

/-- The inverse identity also holds in the opposite order. -/
theorem Q_mul_P : D.Q * D.P = (Fintype.card X : ℝ) • (1 : Matrix I I ℝ) := by
  let : Nonempty X := by
    obtain ⟨x, y, _⟩ := S.nonempty_relation 0
    exact ⟨x⟩
  have hv : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hleft : ((Fintype.card X : ℝ)⁻¹ • D.P) * D.Q = 1 := by
    rw [smul_mul_assoc, D.P_mul_Q, smul_smul]
    simp [hv]
  have hright := (mul_eq_one_comm).mp hleft
  calc
    D.Q * D.P = (Fintype.card X : ℝ) •
        ((Fintype.card X : ℝ)⁻¹ • (D.Q * D.P)) := by simp [smul_smul, hv]
    _ = (Fintype.card X : ℝ) • (D.Q * ((Fintype.card X : ℝ)⁻¹ • D.P)) := by
      rw [mul_smul_comm]
    _ = _ := by rw [hright]

/-- The principal adjacency matrix has eigenvalue one on every projection range. -/
@[simp] theorem P_zero (j : I) : D.P j 0 = 1 := by
  have h : (∑ k, D.P k 0 • D.projection k) = ∑ k, (1 : ℝ) • D.projection k := by
    simpa [D.complete] using D.P_expansion 0
  exact congrFun (D.projection_coefficients_eq _ _ h) j

/-- An adjacency matrix acts by its corresponding eigenvalue on each projection range. -/
theorem adjacency_mul_projection (i j : I) :
    S.adjacency ℝ i * D.projection j = D.P j i • D.projection j := by
  rw [← D.P_expansion i, Finset.sum_mul, Finset.sum_eq_single j]
  · rw [smul_mul_assoc, D.idempotent]
  · intro k _ hkj
    rw [smul_mul_assoc, D.orthogonal k j hkj, smul_zero]
  · simp

/-- Applying the second and then first eigenmatrix recovers the original vector,
with the ambient-cardinality normalization. -/
theorem transform_Q_P (a : I → ℝ) (k : I) :
    (∑ j, (∑ i, a i * D.Q i j) * D.P j k) = (Fintype.card X : ℝ) * a k := by
  calc
    _ = ∑ i, a i * (∑ j, D.Q i j * D.P j k) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      change (∑ i, a i * (D.Q * D.P) i k) = _
      rw [D.Q_mul_P]
      simp [Matrix.smul_apply, Matrix.one_apply, mul_ite, mul_comm]

end CanonicalSpectralData
end
end Delsarte.AssociationScheme
