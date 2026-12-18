module
public import Delsarte.AssociationScheme.Eigenmatrices
public import Delsarte.AssociationScheme.Distribution
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

/-!
# Multiplicities, orthogonality relations and Krein parameters

This file proves the numerical identities of original Section 2.3 for a complete
system of primitive idempotents (`CanonicalSpectralData`):

* the entry formula `E_j(x,y) = Q_j(r(x,y)) / |X|` (original (2.17));
* `P_i(0) = v_i` and `Q_j(0) = μ_j = tr E_j = rank E_j` (original (2.18));
* the identity `μ_j P_i(j) = v_i Q_j(i)` (original (2.25)) and the two
  orthogonality relations of original Theorem 2.3;
* the eigenvalue form of the intersection numbers (original (2.19));
* the bounds `|P_i(k)| ≤ v_i` and `|Q_k(i)| ≤ μ_k` (original (2.29));
* nonnegativity of the Krein parameters (original Lemma 2.4).
-/

namespace Delsarte.AssociationScheme
open Finset Matrix
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I}

/-- An association scheme has at least one point. -/
theorem nonempty_points (S : AssociationScheme X I) : Nonempty X := by
  obtain ⟨x, _, _⟩ := S.nonempty_relation 0
  exact ⟨x⟩

/-- The cardinality of the point set is a nonzero real number. -/
theorem card_ne_zero_real (S : AssociationScheme X I) : (Fintype.card X : ℝ) ≠ 0 := by
  have := S.nonempty_points
  exact_mod_cast Fintype.card_ne_zero

/-- The cardinality of the point set is a positive real number. -/
theorem card_pos_real (S : AssociationScheme X I) : (0 : ℝ) < Fintype.card X := by
  have := S.nonempty_points
  exact_mod_cast Fintype.card_pos

/-- Every relation has positive valency, because every relation class is nonempty. -/
theorem valency_pos (S : AssociationScheme X I) (i : I) : 0 < S.valency i := by
  obtain ⟨x, y, h⟩ := S.nonempty_relation i
  rw [← S.valency_count i x]
  exact Finset.card_pos.mpr ⟨y, by simp [h]⟩

/-- The relation of a point with itself is the diagonal relation `0`. -/
@[simp] theorem relation_self (S : AssociationScheme X I) (x : X) : S.relation x x = 0 :=
  (S.diagonal x x).2 rfl

/-- The number of ordered pairs in relation `i` is `|X| v_i`. -/
theorem sum_adjacency_entries (S : AssociationScheme X I) (i : I) :
    ∑ x, ∑ y, S.adjacency ℝ i x y = (Fintype.card X : ℝ) * S.valency i := by
  have h (x : X) : ∑ y, S.adjacency ℝ i x y = S.valency i := by
    simp only [adjacency]
    rw [Finset.sum_boole, S.valency_count]
  simp [h]

namespace CanonicalSpectralData
variable (D : S.CanonicalSpectralData)

/-- Original (2.17): each entry of a primitive idempotent is determined by the
relation between its two points. -/
theorem projection_apply (j : I) (x y : X) :
    D.projection j x y = D.Q (S.relation x y) j / Fintype.card X := by
  have h := congrFun (congrFun (D.expansion j) x) y
  have hs : (∑ i, D.Q i j • S.adjacency ℝ i) x y = D.Q (S.relation x y) j := by
    rw [Matrix.sum_apply]
    simp [adjacency]
  rw [hs, Matrix.smul_apply, smul_eq_mul] at h
  rw [eq_div_iff S.card_ne_zero_real, mul_comm, h]

/-- Transposition does not change a primitive idempotent. -/
theorem projection_symm (j : I) (x y : X) : D.projection j y x = D.projection j x y := by
  have h := congrArg (fun A : Matrix X X ℝ => A x y) (D.symmetric j).eq
  simpa [Matrix.transpose_apply] using h

/-- A diagonal entry of a primitive idempotent is a sum of squares of its row. -/
theorem projection_diag_eq_sum_sq (j : I) (x : X) :
    D.projection j x x = ∑ y, D.projection j x y ^ 2 := by
  have h := congrArg (fun A : Matrix X X ℝ => A x x) (D.idempotent j)
  simp only [Matrix.mul_apply] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro y _
  rw [D.projection_symm j y x, pow_two]

/-- The primitive idempotents are positive semidefinite. -/
theorem projection_posSemidef (j : I) : (D.projection j).PosSemidef :=
  Delsarte.projection_posSemidef _ (D.symmetric j) (D.idempotent j)

/-- The multiplicity `μ_j`, defined as the trace of the primitive idempotent. -/
def multiplicity (j : I) : ℝ := (D.projection j).trace

/-- Original (2.18): the zeroth row of `Q` is the multiplicity vector. -/
theorem Q_principal (j : I) : D.Q 0 j = D.multiplicity j := by
  simp only [multiplicity, Matrix.trace, Matrix.diag, D.projection_apply, relation_self,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [S.card_ne_zero_real]

/-- Multiplicities are positive. -/
theorem multiplicity_pos (j : I) : 0 < D.multiplicity j := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, D.projection j x y ≠ 0 := by
    by_contra! h
    exact D.nonzero j (Matrix.ext h)
  unfold multiplicity Matrix.trace
  simp only [Matrix.diag, D.projection_diag_eq_sum_sq]
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun x => ∑ y, D.projection j x y ^ 2)
    (fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _) (Finset.mem_univ x))
  exact lt_of_lt_of_le (by positivity)
    (Finset.single_le_sum (f := fun y => D.projection j x y ^ 2)
      (fun y _ => sq_nonneg _) (Finset.mem_univ y))

/-- The multiplicity of the principal idempotent is one. -/
@[simp] theorem multiplicity_zero : D.multiplicity 0 = 1 := by
  rw [← D.Q_principal, D.Q_zero]

/-- Original (2.18): the multiplicity is the rank of the primitive idempotent. -/
theorem multiplicity_eq_rank (j : I) : D.multiplicity j = (D.projection j).rank := by
  let f := (D.projection j).mulVecLin
  have hf : IsIdempotentElem f := by
    change f * f = f
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, D.idempotent]
  have ht := (LinearMap.IsIdempotentElem.isProj_range f hf).trace
  rw [Matrix.trace_mulVecLin_eq] at ht
  rw [multiplicity, ht, ← Matrix.finrank_range_mulVecLin]

/-- Original (2.18): the zeroth column of `P` is the valency vector. -/
theorem P_principal (i : I) : D.P 0 i = S.valency i := by
  have := S.nonempty_points
  let x : X := Classical.ofNonempty
  have h := D.adjacency_mul_projection i 0
  have hJ : S.adjacency ℝ i * ((Fintype.card X : ℝ) • D.projection 0) =
      D.P 0 i • ((Fintype.card X : ℝ) • D.projection 0) := by
    rw [mul_smul_comm, h, smul_comm]
  rw [D.principal, S.adjacency_mul_allOnes] at hJ
  have he := congrArg (fun A : Matrix X X ℝ => A x x) hJ
  simpa using he.symm

/-- Original (2.25): `μ_j P_i(j) = v_i Q_j(i)`, proved by computing a trace in two ways. -/
theorem multiplicity_mul_P (i j : I) :
    D.multiplicity j * D.P j i = S.valency i * D.Q i j := by
  have h₁ : (S.adjacency ℝ i * D.projection j).trace = D.P j i * D.multiplicity j := by
    rw [D.adjacency_mul_projection, Matrix.trace_smul, smul_eq_mul, multiplicity]
  have h₂ : (S.adjacency ℝ i * D.projection j).trace = S.valency i * D.Q i j := by
    have hrow (x : X) : ∑ y, S.adjacency ℝ i x y * D.projection j y x =
        S.valency i * D.Q i j / Fintype.card X := by
      calc
        _ = ∑ y, if S.relation x y = i then D.Q i j / Fintype.card X else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          rw [D.projection_symm, D.projection_apply]
          by_cases h : S.relation x y = i <;> simp [adjacency, h]
        _ = _ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            S.valency_count, nsmul_eq_mul, mul_div_assoc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hrow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp [S.card_ne_zero_real]
  rw [mul_comm, ← h₁, h₂]

/-- The ratio form of original (2.25). -/
theorem Q_div_multiplicity (i j : I) :
    D.Q i j / D.multiplicity j = D.P j i / S.valency i := by
  have hm := (D.multiplicity_pos j).ne'
  have hv : (S.valency i : ℝ) ≠ 0 := by exact_mod_cast (S.valency_pos i).ne'
  rw [div_eq_div_iff hm hv]
  linarith [D.multiplicity_mul_P i j]

/-- Original Theorem 2.3, first relation (2.21): `Pᵀ Δ_μ P = |X| Δ_v`. -/
theorem orthogonality_P :
    D.Pᵀ * Matrix.diagonal D.multiplicity * D.P =
      (Fintype.card X : ℝ) • Matrix.diagonal (fun i => (S.valency i : ℝ)) := by
  ext i k
  have hQP := congrArg (fun A : Matrix I I ℝ => A i k) D.Q_mul_P
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hQP
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul]
  calc
    (∑ j, D.P j i * D.multiplicity j * D.P j k) =
        ∑ j, S.valency i * (D.Q i j * D.P j k) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm (D.P j i), D.multiplicity_mul_P]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, hQP]
      by_cases h : i = k <;> simp [h, mul_comm]

/-- Original Theorem 2.3, second relation (2.22): `Qᵀ Δ_v Q = |X| Δ_μ`. -/
theorem orthogonality_Q :
    D.Qᵀ * Matrix.diagonal (fun i => (S.valency i : ℝ)) * D.Q =
      (Fintype.card X : ℝ) • Matrix.diagonal D.multiplicity := by
  ext j l
  have hPQ := congrArg (fun A : Matrix I I ℝ => A j l) D.P_mul_Q
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hPQ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul]
  calc
    (∑ i, D.Q i j * (S.valency i : ℝ) * D.Q i l) =
        ∑ i, D.multiplicity j * (D.P j i * D.Q i l) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, D.multiplicity_mul_P]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, hPQ]
      by_cases h : j = l <;> simp [h, mul_comm]

/-- Original (2.25) in matrix form: `Pᵀ Δ_μ = Δ_v Q`. -/
theorem P_transpose_mul_diagonal :
    D.Pᵀ * Matrix.diagonal D.multiplicity =
      Matrix.diagonal (fun i => (S.valency i : ℝ)) * D.Q := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  rw [mul_comm, D.multiplicity_mul_P]

/-- The vector form of original (2.22), used for the clique–coclique bound. -/
theorem sum_Q_mul_Q_div (i l : I) :
    ∑ k, D.Q i k * D.Q l k / D.multiplicity k =
      if i = l then (Fintype.card X : ℝ) / S.valency i else 0 := by
  have hQP := congrArg (fun A : Matrix I I ℝ => A l i) D.Q_mul_P
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hQP
  have hv : (S.valency i : ℝ) ≠ 0 := by exact_mod_cast (S.valency_pos i).ne'
  calc
    (∑ k, D.Q i k * D.Q l k / D.multiplicity k) =
        (∑ k, D.Q l k * D.P k i) / S.valency i := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_comm (D.Q i k), mul_div_assoc, D.Q_div_multiplicity, mul_div_assoc]
    _ = _ := by
      rw [hQP]
      by_cases h : i = l
      · subst h; simp
      · have h' : ¬l = i := Ne.symm h
        simp [h, h']

/-- Original (2.19): the intersection numbers in terms of eigenvalues. -/
theorem P_mul_P (u i j : I) :
    D.P u i * D.P u j = ∑ k, (S.intersection i j k : ℝ) * D.P u k := by
  have h₁ : S.adjacency ℝ i * S.adjacency ℝ j * D.projection u =
      (D.P u i * D.P u j) • D.projection u := by
    rw [mul_assoc, D.adjacency_mul_projection, mul_smul_comm, D.adjacency_mul_projection,
      smul_smul, mul_comm]
  have h₂ : S.adjacency ℝ i * S.adjacency ℝ j * D.projection u =
      (∑ k, (S.intersection i j k : ℝ) * D.P u k) • D.projection u := by
    rw [S.adjacency_mul, Finset.sum_mul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_mul_assoc, D.adjacency_mul_projection, smul_smul]
  rw [h₁] at h₂
  have h₃ := sub_eq_zero.mpr h₂
  rw [← sub_smul] at h₃
  exact sub_eq_zero.mp ((smul_eq_zero.mp h₃).resolve_right (D.nonzero u))

/-- Original (2.29), second part: `|Q_k(i)| ≤ μ_k`, from positive semidefiniteness. -/
theorem abs_Q_le (i k : I) : |D.Q i k| ≤ D.multiplicity k := by
  obtain ⟨x, y, hxy⟩ := S.nonempty_relation i
  have hdiag (z : X) : D.projection k z z = D.multiplicity k / Fintype.card X := by
    rw [D.projection_apply, relation_self, D.Q_principal]
  have hcs : (D.projection k x y) ^ 2 ≤
      D.projection k x x * D.projection k y y := by
    have h := congrArg (fun A : Matrix X X ℝ => A x y) (D.idempotent k)
    simp only [Matrix.mul_apply] at h
    rw [← h, D.projection_diag_eq_sum_sq, D.projection_diag_eq_sum_sq]
    have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun z => D.projection k x z) (fun z => D.projection k z y)
    calc
      _ ≤ _ := hs
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro z _
        rw [D.projection_symm]
  rw [hdiag, hdiag, D.projection_apply, hxy] at hcs
  have hm := (D.multiplicity_pos k).le
  have hsq : (D.Q i k) ^ 2 ≤ (D.multiplicity k) ^ 2 := by
    have hc := S.card_ne_zero_real
    have hc2 : (0 : ℝ) ≤ (Fintype.card X : ℝ) ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_left hcs hc2
    have e1 : (Fintype.card X : ℝ) ^ 2 * (D.Q i k / Fintype.card X) ^ 2 = (D.Q i k) ^ 2 := by
      field_simp
    have e2 : (Fintype.card X : ℝ) ^ 2 * (D.multiplicity k / Fintype.card X *
        (D.multiplicity k / Fintype.card X)) = (D.multiplicity k) ^ 2 := by
      field_simp
    linarith
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hm] at h

/-- Original (2.29), first part: `|P_i(k)| ≤ v_i`. -/
theorem abs_P_le (i k : I) : |D.P k i| ≤ S.valency i := by
  have hm := D.multiplicity_pos k
  have hv : (0 : ℝ) < S.valency i := by exact_mod_cast S.valency_pos i
  have h := D.multiplicity_mul_P i k
  have hP : D.P k i = S.valency i * D.Q i k / D.multiplicity k := by
    rw [eq_div_iff hm.ne', ← h, mul_comm]
  rw [hP, abs_div, abs_mul, abs_of_pos hv, abs_of_pos hm, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (D.abs_Q_le i k) hv.le

/-! ## Krein parameters -/

/-- The Krein parameters `q_{i,j}^{(k)}`, defined from the eigenmatrices. -/
def krein (i j k : I) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ u, D.P k u * D.Q u i * D.Q u j

/-- Original (2.26): the Krein parameters are the structure constants for the
entrywise product of the columns of `Q`. -/
theorem Q_mul_Q (u i j : I) :
    D.Q u i * D.Q u j = ∑ k, D.krein i j k * D.Q u k := by
  have hQP := D.Q_mul_P
  calc
    D.Q u i * D.Q u j =
        (Fintype.card X : ℝ)⁻¹ * ∑ w, (D.Q * D.P) u w * (D.Q w i * D.Q w j) := by
      rw [hQP]
      simp [Matrix.smul_apply, Matrix.one_apply, S.card_ne_zero_real]
    _ = _ := by
      simp only [krein, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro w _
      ring

/-- The Krein parameters are symmetric in their two lower indices. -/
theorem krein_comm (i j k : I) : D.krein i j k = D.krein j i k := by
  simp only [krein]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- The entrywise product of two primitive idempotents expands in primitive
idempotents with the Krein parameters as coefficients. -/
theorem hadamard_projection (i j : I) :
    D.projection i ⊙ D.projection j =
      (Fintype.card X : ℝ)⁻¹ • ∑ k, D.krein i j k • D.projection k := by
  ext x y
  simp only [Matrix.hadamard_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    D.projection_apply]
  have h := D.Q_mul_Q (S.relation x y) i j
  have hc := S.card_ne_zero_real
  have hs : (∑ k, D.krein i j k * (D.Q (S.relation x y) k / Fintype.card X)) =
      (∑ k, D.krein i j k * D.Q (S.relation x y) k) / Fintype.card X := by
    rw [Finset.sum_div]
    simp only [mul_div_assoc]
  rw [hs, ← h]
  field_simp

/-- Original Lemma 2.4: the Krein parameters are nonnegative. -/
theorem krein_nonneg (i j k : I) : 0 ≤ D.krein i j k := by
  have hM : (D.projection i ⊙ D.projection j).PosSemidef :=
    (D.projection_posSemidef i).hadamard (D.projection_posSemidef j)
  have hMk : D.projection k * (D.projection i ⊙ D.projection j) * D.projection k =
      ((Fintype.card X : ℝ)⁻¹ * D.krein i j k) • D.projection k := by
    rw [D.hadamard_projection, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_eq_single k]
    · rw [mul_smul_comm, smul_mul_assoc, D.idempotent, D.idempotent, smul_smul]
    · intro l _ hlk
      rw [mul_smul_comm, D.orthogonal k l (Ne.symm hlk), smul_zero, zero_mul]
    · simp
  have hpsd := hM.mul_mul_conjTranspose_same (D.projection k)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, (D.symmetric k).eq, hMk] at hpsd
  have ht := hpsd.trace_nonneg
  rw [Matrix.trace_smul, smul_eq_mul] at ht
  have hm : 0 < (D.projection k).trace := D.multiplicity_pos k
  have hc := S.card_pos_real
  have hpos : 0 ≤ (Fintype.card X : ℝ)⁻¹ * D.krein i j k := by
    by_contra hneg
    have : ((Fintype.card X : ℝ)⁻¹ * D.krein i j k) * (D.projection k).trace < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hm
    linarith
  exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using hpos) (inv_pos.mpr hc)

/-- Original (2.27): `q_{i,j}^{(0)} = μ_i δ_{i,j}`. -/
theorem krein_zero (i j : I) :
    D.krein i j 0 = if i = j then D.multiplicity i else 0 := by
  have h := congrArg (fun A : Matrix I I ℝ => A i j) D.orthogonality_Q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply,
    smul_eq_mul] at h
  simp only [krein, D.P_principal]
  have hc := S.card_ne_zero_real
  calc
    (Fintype.card X : ℝ)⁻¹ * ∑ u, (S.valency u : ℝ) * D.Q u i * D.Q u j =
        (Fintype.card X : ℝ)⁻¹ * ∑ u, D.Q u i * (S.valency u : ℝ) * D.Q u j := by
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by
      rw [h]
      by_cases hij : i = j <;> simp [hij, hc]

end CanonicalSpectralData
end
end Delsarte.AssociationScheme
