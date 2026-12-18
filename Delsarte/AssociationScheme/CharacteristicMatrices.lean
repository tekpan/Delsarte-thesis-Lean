module
public import Delsarte.AssociationScheme.Subsets
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-!
# Characteristic matrices of a subset (original Section 3.5)

For a symmetric association scheme with primitive idempotents `E_k`, a *spectral
frame* is a family of real matrices `S_k : X × C_k` with
`S_k S_kᵀ = |X| E_k` and `S_kᵀ S_k = |X| I`. Its columns are an orthogonal basis of
the `k`-th eigenspace, normalized to squared length `|X|`; together they form the
orthogonal matrix `S` of the thesis. Every complete spectral system admits a frame
(`exists_spectralFrame`, from the spectral theorem).

The *characteristic matrices* of a subset `Y` are the restrictions
`H_k = S_k|_{Y × C_k}`. We prove:

* original Theorem 3.12: `Y` is a `T`-design iff `H_kᵀ H_0 = 0` for `k ∈ T`, where
  `H_0` is the all-one vector;
* original Theorem 3.13: `H_k H_kᵀ = ∑_i Q_k(i) (D_i|Y)`;
* original Lemma 3.14: `‖H_iᵀ H_j‖² = |Y| ∑_k q_{i,j}^{(k)} (aQ)_k`;
* original Theorem 3.15: `q_{i,j}^{(k)} (aQ)_k = 0` for all `k ≥ 1` iff
  `H_iᵀ H_j = δ_{i,j} |Y| I`.

All schemes here are symmetric, so the conjugations in the thesis disappear.
-/

namespace Delsarte.AssociationScheme
open Finset Matrix
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I}

/-- A real symmetric idempotent matrix factors as `B Bᵀ` with orthonormal columns. -/
theorem exists_orthonormal_factor (E : Matrix X X ℝ) (hE : E.IsSymm) (hEE : E * E = E) :
    ∃ (C : Type u_1) (_ : Fintype C) (_ : DecidableEq C) (B : Matrix X C ℝ),
      B * Bᵀ = E ∧ Bᵀ * B = 1 := by
  classical
  have hH : E.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hE.eq
  set U : Matrix X X ℝ := (hH.eigenvectorUnitary : Matrix X X ℝ) with hU
  set ev := hH.eigenvalues with hev
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : Uᵀ * U = 1 := by
    rw [← hstar]; exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU' : U * Uᵀ = 1 := by
    rw [← hstar]; exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : E = U * Matrix.diagonal ev * Uᵀ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [← hstar]
    convert h using 3
    ext a b
    simp [hev, Matrix.diagonal_apply]
  have hD : Matrix.diagonal ev = Uᵀ * E * U := by
    rw [hspec]
    simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
  have hDD : Matrix.diagonal ev * Matrix.diagonal ev = Matrix.diagonal ev := by
    rw [hD]
    calc Uᵀ * E * U * (Uᵀ * E * U) = Uᵀ * E * (U * Uᵀ) * E * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᵀ * E * U := by rw [hUU', Matrix.mul_one, Matrix.mul_assoc Uᵀ E E, hEE]
  have hev01 : ∀ j, ev j = 0 ∨ ev j = 1 := by
    intro j
    have h := congrFun (congrFun hDD j) j
    simp only [diagonal_mul_diagonal, diagonal_apply_eq] at h
    have h' : ev j * (ev j - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by linarith)
  refine ⟨{j : X // ev j = 1}, inferInstance, inferInstance,
    U.submatrix id Subtype.val, ?_, ?_⟩
  · ext x y
    conv_rhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.transpose_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [← Finset.sum_subtype (Finset.univ.filter fun j => ev j = 1) (by simp)
      (fun j => U x j * U y j)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hev01 j with h | h <;> simp [h]
  · ext a b
    have h := congrFun (congrFun hUU a.1) b.1
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id, h,
      Matrix.one_apply, Subtype.ext_iff]

namespace CanonicalSpectralData
variable (D : S.CanonicalSpectralData)

/-- A spectral frame: matrices `S_k` with `S_k S_kᵀ = |X| E_k` and
`S_kᵀ S_k = |X| I`. -/
structure SpectralFrame (C : I → Type*) [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    where
  /-- The block `S_k` of the orthogonal matrix `S`. -/
  mat : ∀ k, Matrix X (C k) ℝ
  /-- `S_k S_kᵀ = |X| E_k` (original (2.9)). -/
  factor : ∀ k, mat k * (mat k)ᵀ = (Fintype.card X : ℝ) • D.projection k
  /-- The columns are orthogonal with squared length `|X|`. -/
  orth : ∀ k, (mat k)ᵀ * mat k = (Fintype.card X : ℝ) • (1 : Matrix (C k) (C k) ℝ)

/-- Every complete spectral system admits a spectral frame. -/
theorem exists_spectralFrame :
    ∃ (C : I → Type u_1) (_ : ∀ k, Fintype (C k)) (_ : ∀ k, DecidableEq (C k)),
      Nonempty (D.SpectralFrame C) := by
  have h := fun k => exists_orthonormal_factor (D.projection k) (D.symmetric k)
    (D.idempotent k)
  choose C hF hDec B hB1 hB2 using h
  let := hF
  let := hDec
  have hc : (0 : ℝ) ≤ Fintype.card X := by positivity
  refine ⟨C, hF, hDec, ⟨SpectralFrame.mk (fun k => Real.sqrt (Fintype.card X) • B k)
    ?_ ?_⟩⟩
  · intro k
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hc, hB1]
  · intro k
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hc, hB2]

variable {D} {C : I → Type*} [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
variable (F : D.SpectralFrame C)

namespace SpectralFrame

/-- The characteristic matrix `H_k` of `Y`: the restriction of `S_k` to `Y × C_k`. -/
def charMat (Y : Finset X) (k : I) : Matrix Y (C k) ℝ := fun y c => F.mat k y.1 c

/-- The restriction `M|Y` of a matrix to `Y × Y`. -/
def restrict (Y : Finset X) (M : Matrix X X ℝ) : Matrix Y Y ℝ := fun y z => M y.1 z.1

/-- `H_k H_kᵀ` is the restriction of `|X| E_k` to `Y × Y` (original (2.9)). -/
theorem charMat_mul_transpose_eq (Y : Finset X) (k : I) :
    F.charMat Y k * (F.charMat Y k)ᵀ =
      restrict Y ((Fintype.card X : ℝ) • D.projection k) := by
  ext y z
  have h := congrFun (congrFun (F.factor k) y.1) z.1
  simpa [charMat, restrict, Matrix.mul_apply] using h

/-- **Original Theorem 3.13.** `H_k H_kᵀ = ∑_i Q_k(i) (D_i|Y)`. -/
theorem charMat_mul_transpose (Y : Finset X) (k : I) :
    F.charMat Y k * (F.charMat Y k)ᵀ = ∑ i, D.Q i k • restrict Y (S.adjacency ℝ i) := by
  rw [F.charMat_mul_transpose_eq, D.expansion]
  ext y z
  simp [restrict, Matrix.sum_apply]

omit [DecidableEq I] [Zero I] [∀ k, DecidableEq (C k)] in
/-- Summing a restricted matrix is the subset form. -/
theorem sum_restrict (Y : Finset X) (M : Matrix X X ℝ) :
    ∑ y : Y, ∑ z : Y, restrict Y M y z = subsetForm Y M := by
  rw [subsetForm_eq_sum]
  simp only [restrict]
  rw [← Finset.sum_coe_sort Y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_coe_sort Y]

/-- The squared length of `H_kᵀ 1` is `|X|` times the subset form of `E_k`. -/
theorem norm_sq_charMat_transpose_one (Y : Finset X) (k : I) :
    ∑ c, ((F.charMat Y k)ᵀ *ᵥ fun _ => (1 : ℝ)) c ^ 2 =
      (Fintype.card X : ℝ) * subsetForm Y (D.projection k) := by
  have h := congrArg (fun M : Matrix Y Y ℝ => ∑ y, ∑ z, M y z)
    (F.charMat_mul_transpose_eq Y k)
  simp only [sum_restrict] at h
  rw [subsetForm_smul] at h
  rw [← h]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Matrix.mul_apply,
    sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]

/-- **Original Theorem 3.12.** A nonempty `Y` is a `T`-design if and only if
`H_kᵀ H_0 = 0` for every `k ∈ T`, where `H_0` is the all-one vector on `Y`. -/
theorem isDesign_iff_charMat (Y : Finset X) (hY : Y.Nonempty) (T : Finset I) :
    S.IsDesign D.toSpectralData Y T ↔
      ∀ k ∈ T, (F.charMat Y k)ᵀ *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  have hX := S.card_ne_zero_real
  unfold IsDesign
  refine forall₂_congr fun k _ => ?_
  rw [S.innerDistribution_transform_eq]
  have h := F.norm_sq_charMat_transpose_one Y k
  constructor
  · intro h0
    have hs : subsetForm Y (D.projection k) = 0 := by
      rcases div_eq_zero_iff.mp h0 with h' | h'
      · rcases mul_eq_zero.mp h' with h' | h'
        · exact absurd h' hX
        · exact h'
      · exact absurd h' hYc
    rw [hs, mul_zero] at h
    funext c
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg _)).mp h c
      (Finset.mem_univ c)
    simpa using this
  · intro h0
    rw [h0] at h
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at h
    rw [← h]
    simp

/-- The Frobenius norm squared of a real matrix is `tr(Mᵀ M)`. -/
theorem sum_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ∑ a, ∑ b, M a b ^ 2 = (Mᵀ * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

/-- **Original Lemma 3.14.** `‖H_iᵀ H_j‖² = |Y| ∑_k q_{i,j}^{(k)} (aQ)_k`. -/
theorem norm_sq_charMat_mul (Y : Finset X) (hY : Y.Nonempty) (i j : I) :
    ∑ a, ∑ b, ((F.charMat Y i)ᵀ * F.charMat Y j) a b ^ 2 =
      Y.card * ∑ k, D.krein i j k *
        ∑ u, S.innerDistribution Y u * D.Q u k := by
  have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  have hX := S.card_ne_zero_real
  rw [sum_sq_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose]
  have htr : ((F.charMat Y j)ᵀ * F.charMat Y i * ((F.charMat Y i)ᵀ * F.charMat Y j)).trace
      = ((F.charMat Y i * (F.charMat Y i)ᵀ) * (F.charMat Y j * (F.charMat Y j)ᵀ)).trace := by
    calc ((F.charMat Y j)ᵀ * F.charMat Y i * ((F.charMat Y i)ᵀ * F.charMat Y j)).trace
        = ((F.charMat Y j)ᵀ * (F.charMat Y i * (F.charMat Y i)ᵀ * F.charMat Y j)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (F.charMat Y i * (F.charMat Y i)ᵀ * F.charMat Y j * (F.charMat Y j)ᵀ).trace := by
          rw [Matrix.trace_mul_comm]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [htr, F.charMat_mul_transpose_eq, F.charMat_mul_transpose_eq]
  -- the trace is the subset form of the entrywise product
  have hhad : (restrict Y ((Fintype.card X : ℝ) • D.projection i) *
      restrict Y ((Fintype.card X : ℝ) • D.projection j)).trace =
      (Fintype.card X : ℝ) ^ 2 * subsetForm Y (D.projection i ⊙ D.projection j) := by
    rw [← sum_restrict]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, restrict, Matrix.smul_apply,
      smul_eq_mul, Matrix.hadamard_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [(D.symmetric j).apply z.1 y.1]
    ring
  rw [hhad, D.hadamard_projection, subsetForm_smul, subsetForm_sum]
  simp only [subsetForm_smul]
  have ht : ∀ k, subsetForm Y (D.projection k) =
      (Y.card : ℝ) / Fintype.card X * ∑ u, S.innerDistribution Y u * D.Q u k := by
    intro k
    rw [S.innerDistribution_transform_eq]
    field_simp
  simp only [ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

/-- The number of columns of `S_k` is the multiplicity `μ_k`. -/
theorem card_col (F : D.SpectralFrame C) (k : I) : (Fintype.card (C k) : ℝ) = D.multiplicity k := by
  have h1 := congrArg Matrix.trace (F.orth k)
  have h2 := congrArg Matrix.trace (F.factor k)
  rw [Matrix.trace_mul_comm, h2, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    at h1
  have hX := S.card_ne_zero_real
  simp only [smul_eq_mul] at h1
  exact (mul_left_cancel₀ hX h1).symm

/-- `tr(H_kᵀ H_k) = |Y| μ_k`. -/
theorem trace_charMat (Y : Finset X) (k : I) :
    ((F.charMat Y k)ᵀ * F.charMat Y k).trace = Y.card * D.multiplicity k := by
  rw [Matrix.trace_mul_comm, F.charMat_mul_transpose_eq]
  simp only [Matrix.trace, Matrix.diag, restrict, Matrix.smul_apply, smul_eq_mul,
    D.projection_apply, relation_self, D.Q_principal]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  field_simp [S.card_ne_zero_real]

omit [DecidableEq X] in
/-- A real matrix with vanishing Frobenius norm is zero. -/
theorem eq_zero_of_sum_sq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (h : ∑ a, ∑ b, M a b ^ 2 = 0) : M = 0 := by
  ext a b
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
    Finset.sum_nonneg fun b _ => sq_nonneg (M a b))).mp h a (Finset.mem_univ a)
  have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (M a b))).mp ha b
    (Finset.mem_univ b)
  simpa using hb

omit [DecidableEq X] in
/-- Expanding `‖M - c I‖²`. -/
theorem sum_sq_sub_smul_one {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℝ)
    (c : ℝ) :
    ∑ a, ∑ b, (M - c • (1 : Matrix m m ℝ)) a b ^ 2 =
      ∑ a, ∑ b, M a b ^ 2 - 2 * c * M.trace + c ^ 2 * Fintype.card m := by
  have hrow : ∀ a, ∑ b, (M - c • (1 : Matrix m m ℝ)) a b ^ 2 =
      ∑ b, M a b ^ 2 - 2 * c * M a a + c ^ 2 := by
    intro a
    have hb : ∀ b, (M - c • (1 : Matrix m m ℝ)) a b ^ 2 =
        M a b ^ 2 - (if a = b then 2 * c * M a b - c ^ 2 else 0) := by
      intro b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    simp only [hb, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Matrix.trace, Matrix.diag, ← Finset.mul_sum]
  ring

omit [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] in
/-- Split off the index `0` from a sum. -/
theorem sum_split_zero (f : I → ℝ) [Fintype I] [DecidableEq I] :
    ∑ k, f k = f 0 + ∑ k ∈ univ.erase 0, f k :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm

/-- **Original Theorem 3.15, case `i ≠ j`.** For a nonempty subset `Y`,
`q_{i,j}^{(k)} (aQ)_k = 0` for every `k ≠ 0` if and only if `H_iᵀ H_j = 0`. -/
theorem charMat_mul_eq_zero_iff (Y : Finset X) (hY : Y.Nonempty) {i j : I} (hij : i ≠ j) :
    (∀ k, k ≠ 0 → D.krein i j k * ∑ u, S.innerDistribution Y u * D.Q u k = 0) ↔
      (F.charMat Y i)ᵀ * F.charMat Y j = 0 := by
  have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  have hN := F.norm_sq_charMat_mul Y hY i j
  rw [sum_split_zero (fun k => D.krein i j k * ∑ u, S.innerDistribution Y u * D.Q u k),
    D.krein_zero, ite_eq_right_of_eq_false _ _ (eq_false hij), zero_mul, zero_add] at hN
  have hnn : ∀ k ∈ univ.erase (0 : I),
      0 ≤ D.krein i j k * ∑ u, S.innerDistribution Y u * D.Q u k := fun k _ =>
    mul_nonneg (D.krein_nonneg i j k) (S.innerDistribution_transform_nonneg _ Y k)
  constructor
  · intro h
    have hR : ∑ k ∈ univ.erase (0 : I),
        D.krein i j k * ∑ u, S.innerDistribution Y u * D.Q u k = 0 :=
      Finset.sum_eq_zero fun k hk => h k (Finset.ne_of_mem_erase hk)
    rw [hR, mul_zero] at hN
    exact eq_zero_of_sum_sq _ hN
  · intro h k hk
    rw [h] at hN
    simp only [Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hN
    have hR := (mul_eq_zero.mp hN.symm).resolve_left hYc
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hR k (Finset.mem_erase.mpr ⟨hk,
      Finset.mem_univ k⟩)

/-- **Original Theorem 3.15, case `i = j`.** For a nonempty subset `Y`,
`q_{i,i}^{(k)} (aQ)_k = 0` for every `k ≠ 0` if and only if `H_iᵀ H_i = |Y| I`. -/
theorem charMat_mul_self_eq_iff (Y : Finset X) (hY : Y.Nonempty) (i : I) :
    (∀ k, k ≠ 0 → D.krein i i k * ∑ u, S.innerDistribution Y u * D.Q u k = 0) ↔
      (F.charMat Y i)ᵀ * F.charMat Y i = (Y.card : ℝ) • (1 : Matrix (C i) (C i) ℝ) := by
  have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  have hN := F.norm_sq_charMat_mul Y hY i i
  have h0 : ∑ u, S.innerDistribution Y u * D.Q u 0 = Y.card := D.transform_zero Y hY
  rw [sum_split_zero (fun k => D.krein i i k * ∑ u, S.innerDistribution Y u * D.Q u k),
    D.krein_zero, ite_eq_left_of_eq_true _ _ (eq_true rfl), h0] at hN
  have hnn : ∀ k ∈ univ.erase (0 : I),
      0 ≤ D.krein i i k * ∑ u, S.innerDistribution Y u * D.Q u k := fun k _ =>
    mul_nonneg (D.krein_nonneg i i k) (S.innerDistribution_transform_nonneg _ Y k)
  set R := ∑ k ∈ univ.erase (0 : I), D.krein i i k * ∑ u, S.innerDistribution Y u * D.Q u k
  have hdev := sum_sq_sub_smul_one ((F.charMat Y i)ᵀ * F.charMat Y i) (Y.card : ℝ)
  rw [hN, F.trace_charMat, F.card_col] at hdev
  have hdev' : ∑ a, ∑ b, ((F.charMat Y i)ᵀ * F.charMat Y i -
      (Y.card : ℝ) • (1 : Matrix (C i) (C i) ℝ)) a b ^ 2 = Y.card * R := by
    rw [hdev]; ring
  constructor
  · intro h
    have hR : R = 0 := Finset.sum_eq_zero fun k hk => h k (Finset.ne_of_mem_erase hk)
    rw [hR, mul_zero] at hdev'
    exact sub_eq_zero.mp (eq_zero_of_sum_sq _ hdev')
  · intro h k hk
    rw [h, sub_self] at hdev'
    simp only [Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hdev'
    have hR := (mul_eq_zero.mp hdev'.symm).resolve_left hYc
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hR k (Finset.mem_erase.mpr ⟨hk,
      Finset.mem_univ k⟩)

end SpectralFrame
end CanonicalSpectralData
end
end Delsarte.AssociationScheme
