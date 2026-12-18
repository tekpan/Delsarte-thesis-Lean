module
public import Delsarte.AssociationScheme.Complex.MatrixPartitions
public import Delsarte.AssociationScheme.Complex.Subsets

@[expose] public section

/-!
# Characteristic matrices for every commutative scheme

Theorems 3.13–3.15 without symmetry. A complex spectral frame gives blocks `S_k` with
`S_k S_kᴴ = |X| E_k` and `S_kᴴ S_k = |X| I`. The characteristic matrix `H_k` of a
subset `Y` is the restriction of `S_k` to the rows in `Y`.

The entrywise product `E_i ⊙ E_jᵀ = E_i ⊙ conj E_j` is positive semidefinite, so its
coefficients in the basis `E_k` are nonnegative: these are the Hermitian Krein
parameters `q*_{i,j}^{(k)} = |X|⁻¹ Σ_u P_k(u) Q_i(u) conj Q_j(u)`. For a symmetric
scheme they are the ordinary Krein parameters, and `q*_{i,j}^{(0)} = δ_{ij} μ_i`
always holds. With them:

* Theorem 3.13: `H_k H_kᴴ = Σ_i Q_k(i) (D_i|Y)`;
* Lemma 3.14: `‖H_iᴴ H_j‖² = |Y| Σ_k q*_{i,j}^{(k)} (aQ)_k`;
* Theorem 3.15: `H_iᴴ H_j = δ_{ij} |Y| I` if and only if
  `q*_{i,j}^{(k)} (aQ)_k = 0` for all `k ≠ 0`.
-/

open Finset Matrix ComplexOrder

namespace Delsarte.AssociationScheme.ComplexCanonicalSpectralData
variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I} (D : S.ComplexCanonicalSpectralData)

noncomputable section

/-- The Hermitian Krein parameters `q*_{i,j}^{(k)} = |X|⁻¹ Σ_u P_k(u) Q_i(u) conj Q_j(u)`. -/
def kreinStar (i j k : I) : ℂ :=
  (Fintype.card X : ℂ)⁻¹ * ∑ u, D.P k u * D.Q u i * star (D.Q u j)

/-- `Q_i(u) conj Q_j(u) = Σ_k q*_{i,j}^{(k)} Q_k(u)`. -/
theorem Q_mul_star_Q (u i j : I) :
    D.Q u i * star (D.Q u j) = ∑ k, D.kreinStar i j k * D.Q u k := by
  have hQP := D.Q_mul_P
  calc
    D.Q u i * star (D.Q u j) =
        (Fintype.card X : ℂ)⁻¹ * ∑ w, (D.Q * D.P) u w * (D.Q w i * star (D.Q w j)) := by
      rw [hQP]
      simp [Matrix.smul_apply, Matrix.one_apply, S.card_ne_zero_complex]
    _ = _ := by
      simp only [kreinStar, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro w _
      ring

/-- `E_i ⊙ E_jᵀ = |X|⁻¹ Σ_k q*_{i,j}^{(k)} E_k`. -/
theorem hadamard_projection_transpose (i j : I) :
    D.projection i ⊙ (D.projection j)ᵀ =
      (Fintype.card X : ℂ)⁻¹ • ∑ k, D.kreinStar i j k • D.projection k := by
  ext x y
  simp only [Matrix.hadamard_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, D.projection_apply]
  rw [S.reverse x y, D.Q_inverse]
  have h := D.Q_mul_star_Q (S.relation x y) i j
  have hc := S.card_ne_zero_complex
  have hs : (∑ k, D.kreinStar i j k * (D.Q (S.relation x y) k / Fintype.card X)) =
      (∑ k, D.kreinStar i j k * D.Q (S.relation x y) k) / Fintype.card X := by
    rw [Finset.sum_div]
    simp only [mul_div_assoc]
  rw [hs, ← h]
  field_simp

/-- A coefficient `c` with `E_k M E_k = |X|⁻¹ c E_k` for a positive semidefinite `M`
is a nonnegative real number. -/
theorem nonneg_of_compress {M : Matrix X X ℂ} (hM : M.PosSemidef) (k : I) (c : ℂ)
    (hMk : D.projection k * M * D.projection k = ((Fintype.card X : ℂ)⁻¹ * c) •
      D.projection k) : 0 ≤ c := by
  have hpsd := hM.mul_mul_conjTranspose_same (D.projection k)
  rw [(D.hermitian k).eq, hMk] at hpsd
  have ht := hpsd.trace_nonneg
  rw [Matrix.trace_smul, smul_eq_mul] at ht
  change 0 ≤ _ * D.multiplicity k at ht
  rw [D.multiplicity_eq_real] at ht
  have hm := D.realMultiplicity_pos k
  have hc := S.card_pos_real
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

/-- The Hermitian Krein parameters are nonnegative real numbers. -/
theorem kreinStar_nonneg (i j k : I) : 0 ≤ D.kreinStar i j k := by
  have hM : (D.projection i ⊙ (D.projection j)ᵀ).PosSemidef :=
    (D.projection_posSemidef i).hadamard (D.projection_posSemidef j).transpose
  refine D.nonneg_of_compress hM k _ ?_
  rw [D.hadamard_projection_transpose, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_eq_single k]
  · rw [mul_smul_comm, smul_mul_assoc, D.idempotent, D.idempotent, smul_smul]
  · intro l _ hlk
    rw [mul_smul_comm, D.orthogonal k l (Ne.symm hlk), smul_zero, zero_mul]
  · simp

/-- `q*_{i,j}^{(0)} = δ_{ij} μ_i`. -/
theorem kreinStar_zero (i j : I) :
    D.kreinStar i j 0 = if i = j then D.multiplicity i else 0 := by
  have h := congrArg (fun A : Matrix I I ℂ => A j i) D.orthogonality_Q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply,
    smul_eq_mul] at h
  have hc := S.card_ne_zero_complex
  simp only [kreinStar, D.P_principal]
  have hs : ∑ u, (S.valency u : ℂ) * D.Q u i * star (D.Q u j) =
      ∑ u, star (D.Q u j) * (S.valency u : ℂ) * D.Q u i :=
    Finset.sum_congr rfl fun u _ => by ring
  rw [hs, h]
  by_cases hij : i = j
  · subst hij; simp [hc]
  · simp [hij, Ne.symm hij]

namespace SpectralFrame
variable {D} {C : I → Type*} [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
variable (F : D.SpectralFrame C)

/-- The complex characteristic matrix `H_k` of `Y`: the rows of `S_k` indexed by `Y`. -/
def charMat (Y : Finset X) (k : I) : Matrix Y (C k) ℂ := fun y c => F.mat k y.1 c

omit [DecidableEq X] [Fintype I] [DecidableEq I] [Zero I] in
/-- The restriction `M|Y` of a matrix to `Y × Y`. -/
def restrict (Y : Finset X) (M : Matrix X X ℂ) : Matrix Y Y ℂ := fun y z => M y.1 z.1

/-- `H_k H_kᴴ` is the restriction of `|X| E_k` to `Y × Y`. -/
theorem charMat_mul_conjTranspose_eq (Y : Finset X) (k : I) :
    F.charMat Y k * (F.charMat Y k)ᴴ =
      restrict Y ((Fintype.card X : ℂ) • D.projection k) := by
  ext y z
  have h := congrFun (congrFun (F.factor k) y.1) z.1
  simpa [charMat, restrict, Matrix.mul_apply] using h

/-- **Original Theorem 3.13 for every commutative scheme.**
`H_k H_kᴴ = Σ_i Q_k(i) (D_i|Y)`. -/
theorem charMat_mul_conjTranspose (Y : Finset X) (k : I) :
    F.charMat Y k * (F.charMat Y k)ᴴ = ∑ i, D.Q i k • restrict Y (S.adjacency ℂ i) := by
  rw [F.charMat_mul_conjTranspose_eq, D.expansion]
  ext y z
  simp [restrict, Matrix.sum_apply]

omit [DecidableEq X] [DecidableEq I] [Zero I] [∀ k, DecidableEq (C k)] in
/-- The squared Frobenius norm of a complex matrix is `tr(Mᴴ M)`. -/
theorem sum_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    ((∑ a, ∑ b, ‖M a b‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.conj_mul']
  rfl

/-- **Original Lemma 3.14 for every commutative scheme.**
`‖H_iᴴ H_j‖² = |Y| Σ_k q*_{i,j}^{(k)} (aQ)_k`. -/
theorem norm_sq_charMat_mul (Y : Finset X) (hY : Y.Nonempty) (i j : I) :
    ((∑ a, ∑ b, ‖((F.charMat Y i)ᴴ * F.charMat Y j) a b‖ ^ 2 : ℝ) : ℂ) =
      Y.card * ∑ k, D.kreinStar i j k * D.ctransform Y k := by
  have hYc : (Y.card : ℂ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  have hX := S.card_ne_zero_complex
  rw [sum_norm_sq_eq_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have htr : ((F.charMat Y j)ᴴ * F.charMat Y i * ((F.charMat Y i)ᴴ * F.charMat Y j)).trace
      = ((F.charMat Y i * (F.charMat Y i)ᴴ) * (F.charMat Y j * (F.charMat Y j)ᴴ)).trace := by
    calc ((F.charMat Y j)ᴴ * F.charMat Y i * ((F.charMat Y i)ᴴ * F.charMat Y j)).trace
        = ((F.charMat Y j)ᴴ * (F.charMat Y i * (F.charMat Y i)ᴴ * F.charMat Y j)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (F.charMat Y i * (F.charMat Y i)ᴴ * F.charMat Y j * (F.charMat Y j)ᴴ).trace := by
          rw [Matrix.trace_mul_comm]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [htr, F.charMat_mul_conjTranspose_eq, F.charMat_mul_conjTranspose_eq]
  have hhad : (restrict Y ((Fintype.card X : ℂ) • D.projection i) *
      restrict Y ((Fintype.card X : ℂ) • D.projection j)).trace =
      (Fintype.card X : ℂ) ^ 2 *
        (star (cChar Y) ⬝ᵥ ((D.projection i ⊙ (D.projection j)ᵀ) *ᵥ cChar Y)) := by
    rw [cform_eq_sum]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, restrict, Matrix.smul_apply,
      smul_eq_mul, Matrix.hadamard_apply, Matrix.transpose_apply, Finset.mul_sum]
    rw [← Finset.sum_coe_sort Y]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_coe_sort Y]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [hhad, D.hadamard_projection_transpose]
  simp only [Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum,
    smul_eq_mul, D.cform_projection Y hY, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

/-- The number of columns of `S_k` is the multiplicity `μ_k`. -/
theorem card_col (F : D.SpectralFrame C) (k : I) : (Fintype.card (C k) : ℂ) = D.multiplicity k := by
  have h1 := congrArg Matrix.trace (F.orth k)
  have h2 := congrArg Matrix.trace (F.factor k)
  rw [Matrix.trace_mul_comm, h2, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    at h1
  have hX := S.card_ne_zero_complex
  simp only [smul_eq_mul] at h1
  exact (mul_left_cancel₀ hX h1).symm

/-- `tr(H_kᴴ H_k) = |Y| μ_k`. -/
theorem trace_charMat (Y : Finset X) (k : I) :
    ((F.charMat Y k)ᴴ * F.charMat Y k).trace = Y.card * D.multiplicity k := by
  rw [Matrix.trace_mul_comm, F.charMat_mul_conjTranspose_eq]
  simp only [Matrix.trace, Matrix.diag, restrict, Matrix.smul_apply, smul_eq_mul,
    D.projection_apply, relation_self, D.Q_principal]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  field_simp [S.card_ne_zero_complex]

omit [DecidableEq X] [Fintype I] [DecidableEq I] [Zero I] [∀ k, DecidableEq (C k)] in
/-- A complex matrix with vanishing Frobenius norm is zero. -/
theorem eq_zero_of_sum_norm_sq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ)
    (h : ∑ a, ∑ b, ‖M a b‖ ^ 2 = 0) : M = 0 := by
  ext a b
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
    Finset.sum_nonneg fun b _ => sq_nonneg ‖M a b‖)).mp h a (Finset.mem_univ a)
  have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg ‖M a b‖)).mp ha b
    (Finset.mem_univ b)
  simpa using hb

omit [DecidableEq X] [Fintype I] [DecidableEq I] [Zero I] [∀ k, DecidableEq (C k)] in
/-- Expanding `‖M - c I‖²` for a real scalar `c`. -/
theorem sum_norm_sq_sub_smul_one {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ)
    (c : ℝ) :
    ∑ a, ∑ b, ‖(M - (c : ℂ) • (1 : Matrix m m ℂ)) a b‖ ^ 2 =
      ∑ a, ∑ b, ‖M a b‖ ^ 2 - 2 * c * M.trace.re + c ^ 2 * Fintype.card m := by
  have hrow : ∀ a, ∑ b, ‖(M - (c : ℂ) • (1 : Matrix m m ℂ)) a b‖ ^ 2 =
      ∑ b, ‖M a b‖ ^ 2 - 2 * c * (M a a).re + c ^ 2 := by
    intro a
    have hb : ∀ b, ‖(M - (c : ℂ) • (1 : Matrix m m ℂ)) a b‖ ^ 2 =
        ‖M a b‖ ^ 2 - (if a = b then 2 * c * (M a b).re - c ^ 2 else 0) := by
      intro b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Complex.sq_norm, Complex.normSq_apply]
      split_ifs
      · simp; ring
      · simp
    simp only [hb, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Matrix.trace, Matrix.diag, Complex.re_sum,
    ← Finset.mul_sum]
  ring

omit [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [∀ k, DecidableEq (C k)] in
/-- Split off the index `0` from a sum. -/
theorem sum_split_zero (f : I → ℂ) [Fintype I] [DecidableEq I] :
    ∑ k, f k = f 0 + ∑ k ∈ univ.erase 0, f k :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm

/-- **Original Theorem 3.15, case `i ≠ j`, for every commutative scheme.** For a
nonempty subset `Y`, `q*_{i,j}^{(k)} (aQ)_k = 0` for every `k ≠ 0` if and only if
`H_iᴴ H_j = 0`. -/
theorem charMat_mul_eq_zero_iff (Y : Finset X) (hY : Y.Nonempty) {i j : I} (hij : i ≠ j) :
    (∀ k, k ≠ 0 → D.kreinStar i j k * D.ctransform Y k = 0) ↔
      (F.charMat Y i)ᴴ * F.charMat Y j = 0 := by
  have hYc : (Y.card : ℂ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  have hN := F.norm_sq_charMat_mul Y hY i j
  rw [sum_split_zero (fun k => D.kreinStar i j k * D.ctransform Y k),
    D.kreinStar_zero, ite_eq_right_of_eq_false _ _ (eq_false hij), zero_mul, zero_add] at hN
  have hnn : ∀ k ∈ univ.erase (0 : I), 0 ≤ D.kreinStar i j k * D.ctransform Y k :=
    fun k _ => mul_nonneg (D.kreinStar_nonneg i j k) (D.transform_nonneg Y k)
  constructor
  · intro h
    have hR : ∑ k ∈ univ.erase (0 : I), D.kreinStar i j k * D.ctransform Y k = 0 :=
      Finset.sum_eq_zero fun k hk => h k (Finset.ne_of_mem_erase hk)
    rw [hR, mul_zero] at hN
    exact eq_zero_of_sum_norm_sq _ (by exact_mod_cast hN)
  · intro h k hk
    rw [h] at hN
    simp only [Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, Complex.ofReal_zero] at hN
    have hR := (mul_eq_zero.mp hN.symm).resolve_left hYc
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hR k (Finset.mem_erase.mpr ⟨hk,
      Finset.mem_univ k⟩)

/-- **Original Theorem 3.15, case `i = j`, for every commutative scheme.** For a
nonempty subset `Y`, `q*_{i,i}^{(k)} (aQ)_k = 0` for every `k ≠ 0` if and only if
`H_iᴴ H_i = |Y| I`. -/
theorem charMat_mul_self_eq_iff (Y : Finset X) (hY : Y.Nonempty) (i : I) :
    (∀ k, k ≠ 0 → D.kreinStar i i k * D.ctransform Y k = 0) ↔
      (F.charMat Y i)ᴴ * F.charMat Y i = (Y.card : ℂ) • (1 : Matrix (C i) (C i) ℂ) := by
  have hYc : (Y.card : ℂ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  have hN := F.norm_sq_charMat_mul Y hY i i
  rw [sum_split_zero (fun k => D.kreinStar i i k * D.ctransform Y k),
    D.kreinStar_zero, ite_eq_left_of_eq_true _ _ (eq_true rfl), D.ctransform_zero Y hY] at hN
  have hnn : ∀ k ∈ univ.erase (0 : I), 0 ≤ D.kreinStar i i k * D.ctransform Y k :=
    fun k _ => mul_nonneg (D.kreinStar_nonneg i i k) (D.transform_nonneg Y k)
  set R := ∑ k ∈ univ.erase (0 : I), D.kreinStar i i k * D.ctransform Y k
  set M := (F.charMat Y i)ᴴ * F.charMat Y i
  have hdev := sum_norm_sq_sub_smul_one M (Y.card : ℝ)
  have htr : M.trace = ((Y.card * D.realMultiplicity i : ℝ) : ℂ) := by
    rw [F.trace_charMat, D.multiplicity_eq_real]; push_cast; rfl
  have hcol : (Fintype.card (C i) : ℂ) = D.realMultiplicity i := by
    rw [F.card_col, D.multiplicity_eq_real]
  have hcol' : (Fintype.card (C i) : ℝ) = D.realMultiplicity i := by exact_mod_cast hcol
  rw [htr, Complex.ofReal_re, hcol'] at hdev
  have hdev' : ((∑ a, ∑ b, ‖(M - ((Y.card : ℝ) : ℂ) • (1 : Matrix (C i) (C i) ℂ)) a b‖ ^ 2
      : ℝ) : ℂ) = Y.card * R := by
    rw [D.multiplicity_eq_real] at hN
    rw [hdev]; push_cast at hN ⊢; rw [hN]; ring
  have hcast : ((Y.card : ℝ) : ℂ) = (Y.card : ℂ) := by push_cast; rfl
  rw [hcast] at hdev'
  constructor
  · intro h
    have hR : R = 0 := Finset.sum_eq_zero fun k hk => h k (Finset.ne_of_mem_erase hk)
    rw [hR, mul_zero] at hdev'
    exact sub_eq_zero.mp (eq_zero_of_sum_norm_sq _ (by exact_mod_cast hdev'))
  · intro h k hk
    rw [h, sub_self] at hdev'
    simp only [Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, Complex.ofReal_zero] at hdev'
    have hR := (mul_eq_zero.mp hdev'.symm).resolve_left hYc
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hR k (Finset.mem_erase.mpr ⟨hk,
      Finset.mem_univ k⟩)

end SpectralFrame
end
end Delsarte.AssociationScheme.ComplexCanonicalSpectralData
