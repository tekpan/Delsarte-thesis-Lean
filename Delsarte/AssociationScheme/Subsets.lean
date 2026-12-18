module
public import Delsarte.AssociationScheme.Orthogonality
public import Delsarte.AssociationScheme.ConstructedBounds

@[expose] public section

/-!
# Subsets of association schemes: Chapter 3 of the thesis

For a complete system of primitive idempotents we prove:

* original Theorem 3.1: `Bᵀ B = |X|⁻¹ |Y| Pᵀ Δ_{aQ} P` for the outer distribution `B`;
* original Corollary 3.2: `rank B` is the number of nonzero components of `aQ`;
* original identity (3.7): `‖B Q_k‖² = |X| |Y| (aQ)_k`;
* original Lemma 3.5: boundedness of the programs of `(Q, M)` and `(P, M)`;
* original Theorem 3.7 (Elias): averaging a clique over crowns;
* original Theorem 3.9: the clique–coclique bound `|Y| |Z| ≤ |X|`.
-/

namespace Delsarte.AssociationScheme
open Finset Matrix
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I}

/-- The diagonal relation has valency one. -/
@[simp] theorem valency_zero (S : AssociationScheme X I) : S.valency 0 = 1 := by
  have := S.nonempty_points
  let x : X := Classical.ofNonempty
  rw [← S.valency_count 0 x]
  rw [Finset.card_eq_one]
  exact ⟨x, by ext y; simp [S.diagonal, eq_comm]⟩

namespace CanonicalSpectralData
variable (D : S.CanonicalSpectralData)

include D in
/-- With a complete system of symmetric primitive idempotents, every adjacency
matrix is symmetric. -/
theorem adjacency_transpose_eq (i : I) : (S.adjacency ℝ i)ᵀ = S.adjacency ℝ i := by
  rw [← D.P_expansion i, Matrix.transpose_sum]
  simp only [Matrix.transpose_smul, (D.symmetric _).eq]

/-- The spectral decomposition of a product of two adjacency matrices. -/
theorem adjacency_mul_adjacency (i k : I) :
    S.adjacency ℝ i * S.adjacency ℝ k = ∑ u, (D.P u i * D.P u k) • D.projection u := by
  conv_lhs => rw [← D.P_expansion k]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_smul_comm, D.adjacency_mul_projection, smul_smul, mul_comm]

/-- The subset quadratic form of a primitive idempotent, in terms of the
transformed inner distribution (original (3.8)). -/
theorem subsetForm_projection (Y : Finset X) (u : I) :
    subsetForm Y (D.projection u) =
      (Y.card : ℝ) / Fintype.card X *
        Delsarte.LinearProgramming.transform D.Q (S.innerDistribution Y) u := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp [subsetForm_eq_sum]
  have hc := S.card_ne_zero_real
  have hy : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  unfold Delsarte.LinearProgramming.transform
  rw [S.innerDistribution_transform_eq D.toSpectralData Y u]
  field_simp

include D in
/-- The `(i, k)` entry of `Bᵀ B` is the subset form of `D_i D_k`. -/
theorem outer_gram_apply (Y : Finset X) (i k : I) :
    ((S.outerDistribution Y)ᵀ * S.outerDistribution Y) i k =
      subsetForm Y (S.adjacency ℝ i * S.adjacency ℝ k) := by
  have hB (j : I) (x : X) :
      S.outerDistribution Y x j = (S.adjacency ℝ j *ᵥ characteristic Y) x := by
    simp [outerDistribution, Matrix.mulVec, dotProduct, characteristic, mul_ite]
  have h : ((S.outerDistribution Y)ᵀ * S.outerDistribution Y) i k =
      (S.adjacency ℝ i *ᵥ characteristic Y) ⬝ᵥ (S.adjacency ℝ k *ᵥ characteristic Y) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hB, dotProduct]
  rw [h, subsetForm, ← Matrix.mulVec_mulVec]
  conv_rhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    D.adjacency_transpose_eq]

/-- Original Theorem 3.1: `Bᵀ B = |X|⁻¹ |Y| Pᵀ Δ_{aQ} P`. -/
theorem outer_gram (Y : Finset X) :
    (S.outerDistribution Y)ᵀ * S.outerDistribution Y =
      ((Y.card : ℝ) / Fintype.card X) •
        (D.Pᵀ * Matrix.diagonal
          (Delsarte.LinearProgramming.transform D.Q (S.innerDistribution Y)) * D.P) := by
  ext i k
  rw [D.outer_gram_apply, D.adjacency_mul_adjacency, subsetForm_sum]
  simp only [subsetForm_smul, D.subsetForm_projection, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- The first eigenmatrix is invertible. -/
theorem isUnit_det_P : IsUnit D.P.det := by
  have hc := S.card_ne_zero_real
  apply Matrix.isUnit_det_of_right_inverse (B := (Fintype.card X : ℝ)⁻¹ • D.Q)
  rw [Matrix.mul_smul, D.P_mul_Q, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Original Corollary 3.2: the rank of the outer distribution matrix is the
number of nonzero components of the transformed inner distribution. -/
theorem rank_outerDistribution (Y : Finset X) (hY : Y.Nonempty) :
    (S.outerDistribution Y).rank =
      Fintype.card {k // Delsarte.LinearProgramming.transform D.Q
        (S.innerDistribution Y) k ≠ 0} := by
  classical
  have hc := S.card_ne_zero_real
  have hy : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  have hPt : IsUnit D.Pᵀ.det := by rw [Matrix.det_transpose]; exact D.isUnit_det_P
  rw [← Matrix.rank_transpose_mul_self, D.outer_gram,
    Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (div_ne_zero hy hc)),
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ D.isUnit_det_P,
    Matrix.rank_mul_eq_right_of_det_mem_nonZeroDivisors _ _ hPt.mem_nonZeroDivisors,
    Matrix.rank_diagonal]

/-- Original identity (3.7): `‖B Q_k‖² = |X| |Y| (aQ)_k`. -/
theorem norm_sq_outer_mul_Q (Y : Finset X) (k : I) :
    ∑ x, ((S.outerDistribution Y * D.Q) x k) ^ 2 =
      (Fintype.card X : ℝ) * Y.card *
        Delsarte.LinearProgramming.transform D.Q (S.innerDistribution Y) k := by
  have hc := S.card_ne_zero_real
  simp only [S.outerDistribution_mul_Q D.toSpectralData, mul_pow]
  rw [← Finset.mul_sum]
  have hform : ∑ x, (D.projection k *ᵥ characteristic Y) x ^ 2 = subsetForm Y (D.projection k) := by
    have h : subsetForm Y (D.projection k) =
        characteristic Y ⬝ᵥ ((D.projection k * D.projection k) *ᵥ characteristic Y) := by
      rw [D.idempotent]; rfl
    rw [h, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, (D.symmetric k).eq]
    simp [dotProduct, pow_two]
  change (Fintype.card X : ℝ) ^ 2 * ∑ x, (D.projection k *ᵥ characteristic Y) x ^ 2 = _
  rw [hform, D.subsetForm_projection]
  field_simp

/-- The column sums of `Q`: `∑_k Q_k(j) = |X| δ_{j,0}`. -/
theorem sum_Q_row (j : I) : ∑ k, D.Q j k = if j = 0 then (Fintype.card X : ℝ) else 0 := by
  have h := congrArg (fun A : Matrix I I ℝ => A j 0) D.Q_mul_P
  simp only [Matrix.mul_apply, D.P_zero, mul_one, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at h
  rw [h]
  split_ifs <;> simp

/-- The row sums of `P`: `∑_k P_k(j) = |X| δ_{j,0}`. -/
theorem sum_P_row (j : I) : ∑ k, D.P j k = if j = 0 then (Fintype.card X : ℝ) else 0 := by
  have h := congrArg (fun A : Matrix I I ℝ => A j 0) D.P_mul_Q
  simp only [Matrix.mul_apply, D.Q_zero, mul_one, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at h
  rw [h]
  split_ifs <;> simp

/-- Original Lemma 3.5, second part: every program of `(Q, M)` satisfies `b_i ≤ v_i`. -/
theorem program_Q_le_valency (b : I → ℝ) (hb0 : b 0 = 1)
    (hb : ∀ k, 0 ≤ Delsarte.LinearProgramming.transform D.Q b k) (i : I) :
    b i ≤ S.valency i := by
  have hid : ∑ k, ((S.valency i : ℝ) - D.P k i) *
      Delsarte.LinearProgramming.transform D.Q b k =
      (Fintype.card X : ℝ) * (S.valency i * b 0 - b i) := by
    have h1 : ∑ k, Delsarte.LinearProgramming.transform D.Q b k =
        (Fintype.card X : ℝ) * b 0 := by
      simp only [Delsarte.LinearProgramming.transform]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, D.sum_Q_row]
      simp [mul_ite, mul_comm]
    have h2 : ∑ k, D.P k i * Delsarte.LinearProgramming.transform D.Q b k =
        (Fintype.card X : ℝ) * b i := by
      have hQP := D.Q_mul_P
      simp only [Delsarte.LinearProgramming.transform, Finset.mul_sum]
      rw [Finset.sum_comm]
      have (j : I) : ∑ k, D.P k i * (b j * D.Q j k) = b j * (D.Q * D.P) j i := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      simp_rw [this, hQP]
      simp [Matrix.smul_apply, Matrix.one_apply, mul_comm]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
    ring
  have hnn : 0 ≤ ∑ k, ((S.valency i : ℝ) - D.P k i) *
      Delsarte.LinearProgramming.transform D.Q b k := by
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg _ (hb k)
    have := D.abs_P_le i k
    linarith [le_abs_self (D.P k i)]
  rw [hid, hb0, mul_one] at hnn
  have hc := S.card_pos_real
  nlinarith

/-- Original Lemma 3.5, first part: every program of `(P, M)` satisfies `b_i ≤ μ_i`. -/
theorem program_P_le_multiplicity (b : I → ℝ) (hb0 : b 0 = 1)
    (hb : ∀ k, 0 ≤ Delsarte.LinearProgramming.transform D.P b k) (i : I) :
    b i ≤ D.multiplicity i := by
  have hid : ∑ k, (D.multiplicity i - D.Q k i) *
      Delsarte.LinearProgramming.transform D.P b k =
      (Fintype.card X : ℝ) * (D.multiplicity i * b 0 - b i) := by
    have h1 : ∑ k, Delsarte.LinearProgramming.transform D.P b k =
        (Fintype.card X : ℝ) * b 0 := by
      simp only [Delsarte.LinearProgramming.transform]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, D.sum_P_row]
      simp [mul_ite, mul_comm]
    have h2 : ∑ k, D.Q k i * Delsarte.LinearProgramming.transform D.P b k =
        (Fintype.card X : ℝ) * b i := by
      have hPQ := D.P_mul_Q
      simp only [Delsarte.LinearProgramming.transform, Finset.mul_sum]
      rw [Finset.sum_comm]
      have (j : I) : ∑ k, D.Q k i * (b j * D.P j k) = b j * (D.P * D.Q) j i := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      simp_rw [this, hPQ]
      simp [Matrix.smul_apply, Matrix.one_apply, mul_comm]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
    ring
  have hnn : 0 ≤ ∑ k, (D.multiplicity i - D.Q k i) *
      Delsarte.LinearProgramming.transform D.P b k := by
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg _ (hb k)
    have := D.abs_Q_le k i
    linarith [le_abs_self (D.Q k i)]
  rw [hid, hb0, mul_one] at hnn
  have hc := S.card_pos_real
  nlinarith

/-- The `Q`-transform of the inner distribution of a nonempty subset has zeroth
component `|Y|`. -/
theorem transform_zero (Y : Finset X) (hY : Y.Nonempty) :
    Delsarte.LinearProgramming.transform D.Q (S.innerDistribution Y) 0 = Y.card := by
  simp [Delsarte.LinearProgramming.transform, D.Q_zero, S.sum_innerDistribution Y hY]

/-- The pairing identity behind the clique–coclique bound:
`∑_k (aQ)_k (bQ)_k / μ_k = |X| ∑_i a_i b_i / v_i`. -/
theorem sum_transform_mul_transform_div (a b : I → ℝ) :
    ∑ k, Delsarte.LinearProgramming.transform D.Q a k *
        Delsarte.LinearProgramming.transform D.Q b k / D.multiplicity k =
      (Fintype.card X : ℝ) * ∑ i, a i * b i / S.valency i := by
  have h (k : I) : Delsarte.LinearProgramming.transform D.Q a k *
      Delsarte.LinearProgramming.transform D.Q b k / D.multiplicity k =
      ∑ i, ∑ l, a i * b l * (D.Q i k * D.Q l k / D.multiplicity k) := by
    simp only [Delsarte.LinearProgramming.transform]
    rw [Finset.sum_mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [h]
  calc
    (∑ k, ∑ i, ∑ l, a i * b l * (D.Q i k * D.Q l k / D.multiplicity k)) =
        ∑ i, ∑ l, a i * b l * ∑ k, D.Q i k * D.Q l k / D.multiplicity k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [D.sum_Q_mul_Q_div, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

include D in
/-- Original Theorem 3.9 (clique–coclique bound): if `Y` is an `M`-clique and
`Z` is an `M'`-clique, where `M` and `M'` share only the diagonal relation,
then `|Y| |Z| ≤ |X|`. -/
theorem clique_coclique_bound (Y Z : Finset X) (M M' : Finset I)
    (hY : S.IsClique Y M) (hZ : S.IsClique Z M')
    (hMM : ∀ i, i ∈ M → i ∈ M' → i = 0) :
    Y.card * Z.card ≤ Fintype.card X := by
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · simp
  rcases Z.eq_empty_or_nonempty with rfl | hZne
  · simp
  set a := S.innerDistribution Y
  set b := S.innerDistribution Z
  have hab (i : I) : a i * b i / S.valency i = if i = 0 then 1 else 0 := by
    split_ifs with hi
    · subst hi
      simp [a, b, S.innerDistribution_zero Y hYne, S.innerDistribution_zero Z hZne]
    · by_cases hiM : i ∈ M
      · by_cases hiM' : i ∈ M'
        · exact absurd (hMM i hiM hiM') hi
        · simp [b, S.innerDistribution_eq_zero_of_not_mem Z M' hZ i hiM']
      · simp [a, S.innerDistribution_eq_zero_of_not_mem Y M hY i hiM]
  have hsum := D.sum_transform_mul_transform_div a b
  simp only [hab, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one] at hsum
  have hterm (k : I) : 0 ≤ Delsarte.LinearProgramming.transform D.Q a k *
      Delsarte.LinearProgramming.transform D.Q b k / D.multiplicity k :=
    div_nonneg (mul_nonneg
      (S.innerDistribution_transform_nonneg D.toSpectralData Y k)
      (S.innerDistribution_transform_nonneg D.toSpectralData Z k))
      (D.multiplicity_pos k).le
  have hle := Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_univ (0 : I))
  rw [hsum, D.transform_zero Y hYne, D.transform_zero Z hZne, D.multiplicity_zero,
    div_one] at hle
  exact_mod_cast hle

end CanonicalSpectralData

/-- Original Theorem 3.9 for symmetric association schemes, with the spectral
data constructed from the scheme axioms. -/
theorem clique_coclique_bound (S : AssociationScheme X I) (hS : S.IsSymmetric)
    (Y Z : Finset X) (M M' : Finset I) (hY : S.IsClique Y M) (hZ : S.IsClique Z M')
    (hMM : ∀ i, i ∈ M → i ∈ M' → i = 0) :
    Y.card * Z.card ≤ Fintype.card X :=
  (S.canonicalSpectralData hS).clique_coclique_bound Y Z M M' hY hZ hMM

/-! ## The Elias averaging argument (original Theorem 3.7) -/

/-- The crown `C_L(e)`: points in relation `i ∈ L` with the centre `e`. -/
def crown (S : AssociationScheme X I) (L : Finset I) (e : X) : Finset X :=
  univ.filter fun z => S.relation e z ∈ L

/-- Original (3.18): the size of a crown is the sum of the valencies. -/
theorem card_crown (S : AssociationScheme X I) (L : Finset I) (e : X) :
    (S.crown L e).card = ∑ i ∈ L, S.valency i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := S.relation e) (t := L)
    (fun z hz => by simpa [crown] using hz)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← S.valency_count i e]
  congr 1
  ext z
  simp only [crown, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hi, h⟩⟩

/-- Original (3.19): the double-counting identity behind the Elias argument. -/
theorem sum_card_inter_crown (S : AssociationScheme X I) (hS : S.IsSymmetric)
    (Y : Finset X) (L : Finset I) :
    ∑ x, (Y ∩ S.crown L x).card = Y.card * ∑ i ∈ L, S.valency i := by
  have h1 (x : X) : (Y ∩ S.crown L x).card =
      ∑ y ∈ Y, if S.relation x y ∈ L then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp [crown]
  have h2 (y : X) : (∑ x, if S.relation x y ∈ L then 1 else 0) = (S.crown L y).card := by
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp [crown, hS x y]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [h2, card_crown]
  simp

/-- Original Theorem 3.7 (Elias): every `M`-clique `Y` meets some crown
`X' = C_L(e)` in an `M`-clique `Y'` with `|Y| / |X| ≤ |Y'| / |X'|`. -/
theorem elias (S : AssociationScheme X I) (hS : S.IsSymmetric)
    (Y : Finset X) (L M : Finset I) (hY : S.IsClique Y M) :
    ∃ e : X, S.IsClique (Y ∩ S.crown L e) M ∧
      Y.card * (S.crown L e).card ≤ Fintype.card X * (Y ∩ S.crown L e).card := by
  have := S.nonempty_points
  obtain ⟨e, -, he⟩ := Finset.exists_max_image univ (fun x => (Y ∩ S.crown L x).card)
    Finset.univ_nonempty
  refine ⟨e, fun x hx y hy => hY x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1, ?_⟩
  rw [card_crown, ← sum_card_inter_crown S hS]
  calc
    ∑ x, (Y ∩ S.crown L x).card ≤ ∑ _x : X, (Y ∩ S.crown L e).card :=
      Finset.sum_le_sum fun x _ => he x (Finset.mem_univ x)
    _ = _ := by simp

end
end Delsarte.AssociationScheme
