module
public import Delsarte.AssociationScheme.ComplexSpectrum
public import Delsarte.AssociationScheme.Orthogonality

@[expose] public section

/-!
# Eigenmatrices of an arbitrary scheme (original Theorems 2.3 and Lemma 2.4)

For a complete complex system of primitive idempotents (`ComplexCanonicalSpectralData`),
this file proves, with no symmetry assumption:

* the entry formula `E_j(x,y) = Q_j(r(x,y)) / |X|` (original (2.17));
* `μ_j = tr E_j` is a positive real number;
* conjugation rules `P_j(i') = conj P_j(i)` and `Q_j(i') = conj Q_j(i)` for the
  inverse relation `i'`;
* `μ_j P_j(i) = v_i conj Q_j(i)` (the complex form of original (2.25));
* the orthogonality relations in conjugate-transpose form,
  `Pᴴ Δ_μ P = |X| Δ_v` and `Qᴴ Δ_v Q = |X| Δ_μ` (original Theorem 2.3);
* the eigenvalue form of the intersection numbers (original (2.19)) and the bounds
  `‖P_i(k)‖ ≤ v_i`, `‖Q_k(i)‖ ≤ μ_k` (original (2.29));
* the Krein parameters are nonnegative real numbers (original Lemma 2.4).

Indices follow the real files: `P j i` is `P_i(j)` and `Q i j` is `Q_j(i)`.
-/

namespace Delsarte.AssociationScheme
open Finset Matrix
open scoped ComplexOrder
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I}

/-- The inverse relation has the same valency. -/
theorem valency_inverse (S : AssociationScheme X I) (i : I) :
    S.valency (S.inverse i) = S.valency i := by
  have := S.nonempty_points
  have hc : 0 < Fintype.card X := Fintype.card_pos
  have h1 := S.sum_adjacency_entries i
  have h2 := S.sum_adjacency_entries (S.inverse i)
  have ht : ∑ x, ∑ y, S.adjacency ℝ (S.inverse i) x y = ∑ x, ∑ y, S.adjacency ℝ i x y := by
    rw [← S.adjacency_transpose ℝ i]
    simp only [Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [ht, h1] at h2
  have hc' : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  exact_mod_cast (mul_left_cancel₀ hc' h2).symm

namespace ComplexCanonicalSpectralData
variable (D : S.ComplexCanonicalSpectralData)

/-- Hermitian symmetry of a primitive idempotent, entrywise. -/
theorem projection_swap (j : I) (x y : X) :
    D.projection j y x = star (D.projection j x y) := by
  have h := congrArg (fun A : Matrix X X ℂ => A y x) (D.hermitian j).eq
  simpa [Matrix.conjTranspose_apply] using h.symm

/-- The second eigenmatrix on the inverse relation is the complex conjugate. -/
theorem Q_inverse (i j : I) : D.Q (S.inverse i) j = star (D.Q i j) := by
  obtain ⟨x, y, hxy⟩ := S.nonempty_relation i
  have h := D.projection_swap j x y
  rw [D.projection_apply, D.projection_apply, S.reverse, hxy] at h
  have hc := S.card_ne_zero_complex
  have hs : star (Fintype.card X : ℂ) = Fintype.card X := by simp
  rw [star_div₀, hs] at h
  exact (div_left_inj₀ hc).mp h

/-- Primitive idempotents commute with every matrix of the algebra. -/
theorem commute_projection {A : Matrix X X ℂ} (hA : A ∈ S.boseMesner ℂ) (j : I) :
    Commute A (D.projection j) :=
  S.boseMesner_commute ℂ hA (D.projection_mem j)

/-- The first eigenmatrix on the inverse relation is the complex conjugate. -/
theorem P_inverse (j i : I) : D.P j (S.inverse i) = star (D.P j i) := by
  have h1 := D.adjacency_mul_projection (S.inverse i) j
  have h2 := congrArg Matrix.conjTranspose (D.adjacency_mul_projection i j)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, (D.hermitian j).eq,
    ← Matrix.star_eq_conjTranspose, S.star_adjacency,
    ← (D.commute_projection (S.adjacency_mem_span ℂ (S.inverse i)) j).eq, h1] at h2
  have h3 := sub_eq_zero.mpr h2
  rw [← sub_smul] at h3
  exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right (D.nonzero j))

/-- A diagonal entry of a primitive idempotent is the squared norm of its row. -/
theorem projection_diag_eq (j : I) (x : X) :
    D.projection j x x = ((∑ y, ‖D.projection j x y‖ ^ 2 : ℝ) : ℂ) := by
  have h := congrArg (fun A : Matrix X X ℂ => A x x) (D.idempotent j)
  simp only [Matrix.mul_apply] at h
  rw [← h]
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [D.projection_swap j x y, Complex.star_def, Complex.mul_conj']

/-- The multiplicity as a real number: `μ_j = ∑_{x,y} |E_j(x,y)|²`. -/
def realMultiplicity (j : I) : ℝ := ∑ x, ∑ y, ‖D.projection j x y‖ ^ 2

/-- The (complex) multiplicity `tr E_j` is the real number `realMultiplicity j`. -/
theorem multiplicity_eq_real (j : I) : D.multiplicity j = D.realMultiplicity j := by
  simp only [multiplicity, Matrix.trace, Matrix.diag, D.projection_diag_eq, realMultiplicity]
  push_cast
  rfl

theorem realMultiplicity_pos (j : I) : 0 < D.realMultiplicity j := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, D.projection j x y ≠ 0 := by
    by_contra! h
    exact D.nonzero j (Matrix.ext h)
  unfold realMultiplicity
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun x => ∑ y, ‖D.projection j x y‖ ^ 2)
    (fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _) (Finset.mem_univ x))
  exact lt_of_lt_of_le (by positivity)
    (Finset.single_le_sum (f := fun y => ‖D.projection j x y‖ ^ 2)
      (fun y _ => sq_nonneg _) (Finset.mem_univ y))

/-- The real multiplicity is the rank. -/
theorem realMultiplicity_eq_rank (j : I) : D.realMultiplicity j = (D.projection j).rank := by
  have h := (D.multiplicity_eq_real j).symm.trans (D.multiplicity_eq_rank j)
  exact_mod_cast h

@[simp] theorem multiplicity_zero : D.multiplicity 0 = 1 := by
  rw [← D.Q_principal, D.Q_zero]

/-- The complex form of original (2.25): `μ_j P_i(j) = v_i conj Q_j(i)`. -/
theorem multiplicity_mul_P (i j : I) :
    D.multiplicity j * D.P j i = S.valency i * star (D.Q i j) := by
  have h₁ : (S.adjacency ℂ i * D.projection j).trace = D.P j i * D.multiplicity j := by
    rw [D.adjacency_mul_projection, Matrix.trace_smul, smul_eq_mul, multiplicity]
  have h₂ : (S.adjacency ℂ i * D.projection j).trace = S.valency i * star (D.Q i j) := by
    have hrow (x : X) : ∑ y, S.adjacency ℂ i x y * D.projection j y x =
        S.valency i * star (D.Q i j) / Fintype.card X := by
      calc
        _ = ∑ y, if S.relation x y = i then star (D.Q i j) / Fintype.card X else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          rw [D.projection_swap, D.projection_apply]
          by_cases h : S.relation x y = i
          · simp [adjacency, h, star_div₀]
          · simp [adjacency, h]
        _ = _ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            S.valency_count, nsmul_eq_mul, mul_div_assoc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hrow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp [S.card_ne_zero_complex]
  rw [mul_comm, ← h₁, h₂]

/-- **Original Theorem 2.3, first relation, general form:** `Pᴴ Δ_μ P = |X| Δ_v`. -/
theorem orthogonality_P :
    D.Pᴴ * Matrix.diagonal D.multiplicity * D.P =
      (Fintype.card X : ℂ) • Matrix.diagonal (fun i => (S.valency i : ℂ)) := by
  ext i k
  have hQP := congrArg (fun A : Matrix I I ℂ => A k i) D.Q_mul_P
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hQP
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul]
  calc
    (∑ j, star (D.P j i) * D.multiplicity j * D.P j k) =
        ∑ j, (S.valency k : ℂ) * star (D.Q k j * D.P j i) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, D.multiplicity_mul_P, star_mul]
      ring
    _ = (S.valency k : ℂ) * star (∑ j, D.Q k j * D.P j i) := by
      rw [star_sum, Finset.mul_sum]
    _ = _ := by
      rw [hQP]
      by_cases h : i = k
      · subst h; simp [mul_comm]
      · have h' : ¬k = i := Ne.symm h
        simp [h, h']

/-- **Original Theorem 2.3, second relation, general form:** `Qᴴ Δ_v Q = |X| Δ_μ`. -/
theorem orthogonality_Q :
    D.Qᴴ * Matrix.diagonal (fun i => (S.valency i : ℂ)) * D.Q =
      (Fintype.card X : ℂ) • Matrix.diagonal D.multiplicity := by
  ext j l
  have hPQ := congrArg (fun A : Matrix I I ℂ => A j l) D.P_mul_Q
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hPQ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul]
  calc
    (∑ i, star (D.Q i j) * (S.valency i : ℂ) * D.Q i l) =
        ∑ i, D.multiplicity j * (D.P j i * D.Q i l) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, D.multiplicity_mul_P]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, hPQ]
      by_cases h : j = l <;> simp [h, mul_comm]

/-- Original (2.19): the intersection numbers in terms of eigenvalues. -/
theorem P_mul_P (u i j : I) :
    D.P u i * D.P u j = ∑ k, (S.intersection i j k : ℂ) * D.P u k := by
  have h₁ : S.adjacency ℂ i * S.adjacency ℂ j * D.projection u =
      (D.P u i * D.P u j) • D.projection u := by
    rw [mul_assoc, D.adjacency_mul_projection, mul_smul_comm, D.adjacency_mul_projection,
      smul_smul, mul_comm]
  have h₂ : S.adjacency ℂ i * S.adjacency ℂ j * D.projection u =
      (∑ k, (S.intersection i j k : ℂ) * D.P u k) • D.projection u := by
    rw [S.adjacency_mul, Finset.sum_mul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_mul_assoc, D.adjacency_mul_projection, smul_smul]
  rw [h₁] at h₂
  have h₃ := sub_eq_zero.mpr h₂
  rw [← sub_smul] at h₃
  exact sub_eq_zero.mp ((smul_eq_zero.mp h₃).resolve_right (D.nonzero u))

/-- Original (2.29), second part, general form: `‖Q_k(i)‖ ≤ μ_k`. -/
theorem norm_Q_le (i k : I) : ‖D.Q i k‖ ≤ D.realMultiplicity k := by
  obtain ⟨x, y, hxy⟩ := S.nonempty_relation i
  have hc : (0 : ℝ) < Fintype.card X := S.card_pos_real
  have hdiag (z : X) : ∑ w, ‖D.projection k z w‖ ^ 2 = D.realMultiplicity k / Fintype.card X := by
    have h := D.projection_diag_eq k z
    rw [D.projection_apply, relation_self, D.Q_principal, D.multiplicity_eq_real] at h
    have h' := h.symm
    exact_mod_cast h'
  -- Cauchy–Schwarz for `E(x,y) = ∑_z E(x,z) E(z,y)`.
  have hentry : D.projection k x y = ∑ z, D.projection k x z * D.projection k z y := by
    have h := congrArg (fun A : Matrix X X ℂ => A x y) (D.idempotent k)
    simpa [Matrix.mul_apply] using h.symm
  have hcs : ‖D.projection k x y‖ ^ 2 ≤
      (∑ z, ‖D.projection k x z‖ ^ 2) * ∑ z, ‖D.projection k y z‖ ^ 2 := by
    have h1 : ‖D.projection k x y‖ ≤ ∑ z, ‖D.projection k x z‖ * ‖D.projection k y z‖ := by
      rw [hentry]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro z _
      rw [norm_mul, D.projection_swap k y z, norm_star]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun z => ‖D.projection k x z‖) (fun z => ‖D.projection k y z‖)
    calc
      _ ≤ (∑ z, ‖D.projection k x z‖ * ‖D.projection k y z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
  rw [hdiag, hdiag, D.projection_apply, hxy, norm_div] at hcs
  have hm := (D.realMultiplicity_pos k).le
  have hn : ‖(Fintype.card X : ℂ)‖ = Fintype.card X := by simp
  rw [hn] at hcs
  have hsq : ‖D.Q i k‖ ^ 2 ≤ (D.realMultiplicity k) ^ 2 := by
    have e1 : (‖D.Q i k‖ / Fintype.card X) ^ 2 = ‖D.Q i k‖ ^ 2 / (Fintype.card X) ^ 2 := by
      rw [div_pow]
    have e2 : D.realMultiplicity k / Fintype.card X * (D.realMultiplicity k / Fintype.card X) =
        (D.realMultiplicity k) ^ 2 / (Fintype.card X) ^ 2 := by ring
    rw [e1, e2] at hcs
    exact (div_le_div_iff_of_pos_right (by positivity)).mp hcs
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hm (by norm_num)).mp hsq

/-- Original (2.29), first part, general form: `‖P_i(k)‖ ≤ v_i`. -/
theorem norm_P_le (i k : I) : ‖D.P k i‖ ≤ S.valency i := by
  have hm := D.realMultiplicity_pos k
  have h := congrArg norm (D.multiplicity_mul_P i k)
  rw [D.multiplicity_eq_real] at h
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hm.le,
    Complex.norm_natCast] at h
  have hb : D.realMultiplicity k * ‖D.P k i‖ ≤ D.realMultiplicity k * S.valency i := by
    rw [h, mul_comm (D.realMultiplicity k)]
    exact mul_le_mul_of_nonneg_left (D.norm_Q_le i k) (by positivity)
  exact le_of_mul_le_mul_left hb hm

/-! ## Krein parameters -/

/-- The Krein parameters `q_{i,j}^{(k)}`. -/
def krein (i j k : I) : ℂ :=
  (Fintype.card X : ℂ)⁻¹ * ∑ u, D.P k u * D.Q u i * D.Q u j

/-- Original (2.26): the Krein parameters are the structure constants for the
entrywise product of the columns of `Q`. -/
theorem Q_mul_Q (u i j : I) :
    D.Q u i * D.Q u j = ∑ k, D.krein i j k * D.Q u k := by
  have hQP := D.Q_mul_P
  calc
    D.Q u i * D.Q u j =
        (Fintype.card X : ℂ)⁻¹ * ∑ w, (D.Q * D.P) u w * (D.Q w i * D.Q w j) := by
      rw [hQP]
      simp [Matrix.smul_apply, Matrix.one_apply, S.card_ne_zero_complex]
    _ = _ := by
      simp only [krein, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro w _
      ring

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
      (Fintype.card X : ℂ)⁻¹ • ∑ k, D.krein i j k • D.projection k := by
  ext x y
  simp only [Matrix.hadamard_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    D.projection_apply]
  have h := D.Q_mul_Q (S.relation x y) i j
  have hc := S.card_ne_zero_complex
  have hs : (∑ k, D.krein i j k * (D.Q (S.relation x y) k / Fintype.card X)) =
      (∑ k, D.krein i j k * D.Q (S.relation x y) k) / Fintype.card X := by
    rw [Finset.sum_div]
    simp only [mul_div_assoc]
  rw [hs, ← h]
  field_simp

/-- **Original Lemma 2.4, general form:** the Krein parameters of any scheme are
nonnegative real numbers. -/
theorem krein_nonneg (i j k : I) : 0 ≤ D.krein i j k := by
  have hM : (D.projection i ⊙ D.projection j).PosSemidef :=
    (D.projection_posSemidef i).hadamard (D.projection_posSemidef j)
  have hMk : D.projection k * (D.projection i ⊙ D.projection j) * D.projection k =
      ((Fintype.card X : ℂ)⁻¹ * D.krein i j k) • D.projection k := by
    rw [D.hadamard_projection, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_eq_single k]
    · rw [mul_smul_comm, smul_mul_assoc, D.idempotent, D.idempotent, smul_smul]
    · intro l _ hlk
      rw [mul_smul_comm, D.orthogonal k l (Ne.symm hlk), smul_zero, zero_mul]
    · simp
  have hpsd := hM.mul_mul_conjTranspose_same (D.projection k)
  rw [(D.hermitian k).eq, hMk] at hpsd
  have ht := hpsd.trace_nonneg
  rw [Matrix.trace_smul, smul_eq_mul] at ht
  change 0 ≤ _ * D.multiplicity k at ht
  rw [D.multiplicity_eq_real] at ht
  have hm := D.realMultiplicity_pos k
  have hc := S.card_pos_real
  set c := D.krein i j k
  have hinv : (Fintype.card X : ℂ)⁻¹ = ((Fintype.card X : ℝ)⁻¹ : ℝ) := by push_cast; rfl
  rw [hinv, Complex.nonneg_iff] at ht
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_zero, add_zero, zero_add] at ht
  obtain ⟨hre, him⟩ := ht
  have hcinv : 0 < (Fintype.card X : ℝ)⁻¹ := inv_pos.mpr hc
  rw [Complex.nonneg_iff]
  constructor
  · have : 0 ≤ (Fintype.card X : ℝ)⁻¹ * c.re * D.realMultiplicity k := hre
    have h2 : 0 ≤ (Fintype.card X : ℝ)⁻¹ * c.re := nonneg_of_mul_nonneg_left this hm
    exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using h2) hcinv
  · have h1 : (Fintype.card X : ℝ)⁻¹ * c.im * D.realMultiplicity k = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hcinv.ne'
      · exact h.symm
    · exact absurd h hm.ne'

end ComplexCanonicalSpectralData
end
end Delsarte.AssociationScheme
