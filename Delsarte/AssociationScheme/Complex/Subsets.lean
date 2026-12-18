module
public import Delsarte.AssociationScheme.Complex.Orthogonality
public import Delsarte.AssociationScheme.Subsets

@[expose] public section

/-!
# Chapter 3 for every commutative scheme

The results of Chapter 3 for an arbitrary (not necessarily symmetric) commutative
association scheme, with the complex primitive idempotents and the complex second
eigenmatrix `Q`. The inner distribution `a` of a subset is real, and so is its
transform `(aQ)_k = |X| χ^* E_k χ / |Y|`, which is nonnegative because `E_k` is
positive semidefinite (Theorem 3.3). From this:

* Theorem 3.1, `Bᴴ B = |X|⁻¹ |Y| Pᴴ Δ_{aQ} P`, and Corollary 3.2 on the rank of `B`;
* Lemma 3.5, the bounds `b_i ≤ v_i` and `b_i ≤ μ_i` on programs, via `‖P_k(i)‖ ≤ v_i`
  and `‖Q_i(k)‖ ≤ μ_k`;
* Theorem 3.7 (Elias) without symmetry;
* Theorem 3.9 (clique–coclique bound), via `Σ_k (aQ)_k conj (bQ)_k / μ_k =
  |X| Σ_i a_i b_i / v_i`;
* Theorems 3.10 and 3.11 on designs, with the design LP bound.
-/

open Finset Matrix ComplexOrder

namespace Delsarte.AssociationScheme
variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I}
noncomputable section

/-- The complex characteristic vector of a subset. -/
def cChar (Y : Finset X) : X → ℂ := fun x => if x ∈ Y then 1 else 0

/-- The subset form of a matrix is the sum of its entries over `Y × Y`. -/
theorem cform_eq_sum (Y : Finset X) (M : Matrix X X ℂ) :
    star (cChar Y) ⬝ᵥ (M *ᵥ cChar Y) = ∑ x ∈ Y, ∑ y ∈ Y, M x y := by
  simp [cChar, dotProduct, Matrix.mulVec, mul_ite, ite_mul, Finset.sum_ite_mem]


/-- The subset form of an adjacency matrix is `|Y| a_i`. -/
theorem cform_adjacency (Y : Finset X) (i : I) :
    star (cChar Y) ⬝ᵥ (S.adjacency ℂ i *ᵥ cChar Y) =
      ((Y.card : ℝ) * S.innerDistribution Y i : ℝ) := by
  rw [cform_eq_sum]
  by_cases hY : Y.card = 0
  · rw [Finset.card_eq_zero.mp hY]; simp
  · have hY' : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hY
    rw [innerDistribution, mul_div_cancel₀ _ hY', subsetForm_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [adjacency]
    split_ifs <;> simp

namespace ComplexCanonicalSpectralData
variable (D : S.ComplexCanonicalSpectralData)

/-- The transformed inner distribution through the complex second eigenmatrix:
`Σ_i a_i Q_k(i) = |X| χ^* E_k χ / |Y|`. -/
theorem transform_eq (Y : Finset X) (hY : Y.Nonempty) (k : I) :
    ∑ i, (S.innerDistribution Y i : ℂ) * D.Q i k =
      (Fintype.card X : ℂ) * (star (cChar Y) ⬝ᵥ (D.projection k *ᵥ cChar Y)) / Y.card := by
  have hYc : (Y.card : ℂ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  have h := congrArg (fun M => star (cChar Y) ⬝ᵥ (M *ᵥ cChar Y)) (D.expansion k)
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
    dotProduct_sum, cform_adjacency] at h
  rw [h, eq_div_iff hYc, Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun i => ?_
  push_cast
  ring

/-- **Original Theorem 3.3 for every commutative scheme.** The transformed inner
distribution `Σ_i a_i Q_k(i)` is a nonnegative real number, even when `Q` is complex. -/
theorem transform_nonneg (Y : Finset X) (k : I) :
    0 ≤ ∑ i, (S.innerDistribution Y i : ℂ) * D.Q i k := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp [innerDistribution]
  rw [D.transform_eq Y hY]
  have := (D.projection_posSemidef k).dotProduct_mulVec_nonneg (cChar Y)
  exact div_nonneg (mul_nonneg (by exact_mod_cast (Nat.cast_nonneg _)) this)
    (by exact_mod_cast (Nat.cast_nonneg _))

/-- **Original Theorem 3.3, zero criterion, for every commutative scheme.** -/
theorem transform_eq_zero_iff (Y : Finset X) (hY : Y.Nonempty) (k : I) :
    ∑ i, (S.innerDistribution Y i : ℂ) * D.Q i k = 0 ↔ D.projection k *ᵥ cChar Y = 0 := by
  rw [D.transform_eq Y hY, ← (D.projection_posSemidef k).dotProduct_mulVec_zero_iff]
  have hYc : (Y.card : ℂ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  simp [div_eq_zero_iff, hYc, card_ne_zero_complex S]


/-- The transformed inner distribution `(aQ)_k` with the complex eigenmatrix. -/
def ctransform (Y : Finset X) (k : I) : ℂ := ∑ i, (S.innerDistribution Y i : ℂ) * D.Q i k

/-- The subset form of a primitive idempotent through the transformed distribution. -/
theorem cform_projection (Y : Finset X) (hY : Y.Nonempty) (k : I) :
    star (cChar Y) ⬝ᵥ (D.projection k *ᵥ cChar Y) =
      (Y.card : ℂ) / Fintype.card X * D.ctransform Y k := by
  rw [ctransform, D.transform_eq Y hY]
  have hYc : (Y.card : ℂ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  field_simp [card_ne_zero_complex S]

/-- Products of adjacency matrices in the projection basis. -/
theorem adjacency_mul_adjacency (i k : I) :
    S.adjacency ℂ i * S.adjacency ℂ k = ∑ u, (D.P u i * D.P u k) • D.projection u := by
  conv_lhs => rw [← D.P_expansion k]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_smul_comm, D.adjacency_mul_projection, smul_smul, mul_comm]

/-- An entry of the complexified outer distribution. -/
theorem outer_map_apply (Y : Finset X) (x : X) (j : I) :
    (S.outerDistribution Y).map Complex.ofReal x j = (S.adjacency ℂ j *ᵥ cChar Y) x := by
  simp [outerDistribution, Matrix.mulVec, dotProduct, cChar, adjacency, mul_ite]

/-- **Original Theorem 3.1 for every commutative scheme:**
`Bᴴ B = |X|⁻¹ |Y| Pᴴ Δ_{aQ} P`. -/
theorem outer_gram (Y : Finset X) (hY : Y.Nonempty) :
    ((S.outerDistribution Y).map Complex.ofReal)ᴴ * (S.outerDistribution Y).map Complex.ofReal =
      ((Y.card : ℂ) / Fintype.card X) •
        (D.Pᴴ * Matrix.diagonal (D.ctransform Y) * D.P) := by
  ext i k
  have hstar : star (cChar Y) = cChar Y := by
    funext x; simp [cChar, apply_ite]
  have h1 : (((S.outerDistribution Y).map Complex.ofReal)ᴴ *
      (S.outerDistribution Y).map Complex.ofReal) i k =
      star (cChar Y) ⬝ᵥ ((S.adjacency ℂ (S.inverse i) * S.adjacency ℂ k) *ᵥ cChar Y) := by
    have hx : ∀ x, star ((S.adjacency ℂ i *ᵥ cChar Y) x) = (S.adjacency ℂ i *ᵥ cChar Y) x := by
      intro x
      simp [Matrix.mulVec, dotProduct, adjacency, cChar, apply_ite]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      S.adjacency_transpose, S.inverse_inverse, hstar]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, outer_map_apply, dotProduct, hx]
  rw [h1, D.adjacency_mul_adjacency]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, D.cform_projection Y hY, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, D.P_inverse]
  refine Fintype.sum_congr _ _ fun u => ?_
  ring


/-- The complex first eigenmatrix is invertible. -/
theorem isUnit_det_P : IsUnit D.P.det := by
  have hc := card_ne_zero_complex S
  apply Matrix.isUnit_det_of_right_inverse (B := (Fintype.card X : ℂ)⁻¹ • D.Q)
  rw [Matrix.mul_smul, D.P_mul_Q, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **Original Corollary 3.2 for every commutative scheme:** the rank of the outer
distribution matrix is the number of nonzero components of `aQ`. -/
theorem rank_outerDistribution (Y : Finset X) (hY : Y.Nonempty) :
    ((S.outerDistribution Y).map Complex.ofReal).rank =
      Fintype.card {k // D.ctransform Y k ≠ 0} := by
  classical
  have hc := card_ne_zero_complex S
  have hy : (Y.card : ℂ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  have hPt : IsUnit D.Pᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact D.isUnit_det_P.star
  rw [← Matrix.rank_conjTranspose_mul_self, D.outer_gram Y hY,
    Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (div_ne_zero hy hc)),
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ D.isUnit_det_P,
    Matrix.rank_mul_eq_right_of_det_mem_nonZeroDivisors _ _ hPt.mem_nonZeroDivisors,
    Matrix.rank_diagonal]


/-- Applying the first and then the second eigenmatrix recovers the vector. -/
theorem transform_P_Q (a : I → ℂ) (k : I) :
    (∑ j, (∑ i, a i * D.P i j) * D.Q j k) = (Fintype.card X : ℂ) * a k := by
  calc
    _ = ∑ i, a i * (∑ j, D.P i j * D.Q j k) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      change (∑ i, a i * (D.P * D.Q) i k) = _
      rw [D.P_mul_Q]
      simp [Matrix.smul_apply, Matrix.one_apply, mul_ite, mul_comm]

/-- The real part of a product with a nonnegative number. -/
theorem re_mul_of_nonneg {t : ℂ} (ht : 0 ≤ t) (w : ℂ) : (t * w).re = t.re * w.re := by
  have h := Complex.nonneg_iff.mp ht
  simp [Complex.mul_re, ← h.2]

/-- **Original Lemma 3.5, second part, for every commutative scheme.** A real `b`
with `b_0 = 1` and `bQ ≥ 0` satisfies `b_i ≤ v_i`. -/
theorem program_Q_le_valency (b : I → ℝ) (hb0 : b 0 = 1)
    (hb : ∀ k, 0 ≤ ∑ j, (b j : ℂ) * D.Q j k) (i : I) : b i ≤ S.valency i := by
  set t : I → ℂ := fun k => ∑ j, (b j : ℂ) * D.Q j k
  have h1 := D.transform_Q_P (fun j => (b j : ℂ)) i
  have h0 := D.transform_Q_P (fun j => (b j : ℂ)) 0
  simp only [D.P_zero, mul_one, hb0] at h0
  have hid : ∑ k, t k * ((S.valency i : ℂ) - D.P k i) =
      (Fintype.card X : ℂ) * ((S.valency i : ℂ) - b i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, t, h1]
    rw [h0]; push_cast; ring
  have hre := congrArg Complex.re hid
  rw [Complex.re_sum] at hre
  have hnn : 0 ≤ ∑ k, (t k * ((S.valency i : ℂ) - D.P k i)).re := by
    refine Finset.sum_nonneg fun k _ => ?_
    rw [re_mul_of_nonneg (hb k)]
    refine mul_nonneg (Complex.nonneg_iff.mp (hb k)).1 ?_
    have := D.norm_P_le i k
    have := Complex.re_le_norm (D.P k i)
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  rw [hre] at hnn
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.sub_re,
    Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_mul, sub_zero] at hnn
  have hc : (0 : ℝ) < Fintype.card X := S.card_pos_real
  nlinarith

/-- **Original Lemma 3.5, first part, for every commutative scheme.** A real `b`
with `b_0 = 1` and `bP ≥ 0` satisfies `b_i ≤ μ_i`. -/
theorem program_P_le_multiplicity (b : I → ℝ) (hb0 : b 0 = 1)
    (hb : ∀ k, 0 ≤ ∑ j, (b j : ℂ) * D.P j k) (i : I) : b i ≤ D.realMultiplicity i := by
  set t : I → ℂ := fun k => ∑ j, (b j : ℂ) * D.P j k
  have h1 := D.transform_P_Q (fun j => (b j : ℂ)) i
  have h0 := D.transform_P_Q (fun j => (b j : ℂ)) 0
  simp only [D.Q_zero, mul_one, hb0] at h0
  have hid : ∑ k, t k * ((D.realMultiplicity i : ℂ) - D.Q k i) =
      (Fintype.card X : ℂ) * ((D.realMultiplicity i : ℂ) - b i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, t, h1]
    rw [h0]; push_cast; ring
  have hre := congrArg Complex.re hid
  rw [Complex.re_sum] at hre
  have hnn : 0 ≤ ∑ k, (t k * ((D.realMultiplicity i : ℂ) - D.Q k i)).re := by
    refine Finset.sum_nonneg fun k _ => ?_
    rw [re_mul_of_nonneg (hb k)]
    refine mul_nonneg (Complex.nonneg_iff.mp (hb k)).1 ?_
    have := D.norm_Q_le k i
    have := Complex.re_le_norm (D.Q k i)
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  rw [hre] at hnn
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.sub_re,
    Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_mul, sub_zero] at hnn
  have hc : (0 : ℝ) < Fintype.card X := S.card_pos_real
  nlinarith


/-- `t(0) = |Y|`. -/
theorem ctransform_zero (Y : Finset X) (hY : Y.Nonempty) : D.ctransform Y 0 = Y.card := by
  simp [ctransform, D.Q_zero, ← Complex.ofReal_sum, S.sum_innerDistribution Y hY]

/-- A nonnegative complex number is its own conjugate. -/
theorem star_of_nonneg {t : ℂ} (ht : 0 ≤ t) : star t = t := by
  have h := Complex.nonneg_iff.mp ht
  apply Complex.ext <;> simp [← h.2]

/-- The pairing identity behind the clique–coclique bound, for every commutative
scheme: `∑_k (aQ)_k conj (bQ)_k / μ_k = |X| ∑_i a_i b_i / v_i`. -/
theorem sum_transform_mul_star_div (a b : I → ℝ) :
    ∑ k, (∑ i, (a i : ℂ) * D.Q i k) * star (∑ l, (b l : ℂ) * D.Q l k) / D.multiplicity k =
      (Fintype.card X : ℂ) * ∑ i, (a i : ℂ) * b i / S.valency i := by
  have hμ : ∀ k, D.multiplicity k ≠ 0 := fun k => by
    rw [D.multiplicity_eq_real]; exact_mod_cast (D.realMultiplicity_pos k).ne'
  have hv : ∀ l, (S.valency l : ℂ) ≠ 0 := fun l => by exact_mod_cast (S.valency_pos l).ne'
  have hq : ∀ l k, star (D.Q l k) / D.multiplicity k = D.P k l / S.valency l := by
    intro l k
    rw [div_eq_div_iff (hμ k) (hv l), mul_comm (D.P k l), D.multiplicity_mul_P, mul_comm]
  have hterm : ∀ k, (∑ i, (a i : ℂ) * D.Q i k) * star (∑ l, (b l : ℂ) * D.Q l k) /
      D.multiplicity k = ∑ i, ∑ l, (a i : ℂ) * b l * (D.Q i k * D.P k l) / S.valency l := by
    intro k
    rw [star_sum, Finset.sum_mul_sum, Finset.sum_div]
    refine Fintype.sum_congr _ _ fun i => ?_
    rw [Finset.sum_div]
    refine Fintype.sum_congr _ _ fun l => ?_
    have := hq l k
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    calc (a i : ℂ) * D.Q i k * ((b l : ℂ) * (starRingEnd ℂ) (D.Q l k)) / D.multiplicity k
        = (a i : ℂ) * D.Q i k * b l * (star (D.Q l k) / D.multiplicity k) := by
          rw [Complex.star_def]; ring
      _ = _ := by rw [this]; ring
  simp only [hterm]
  rw [Finset.sum_comm]
  calc ∑ i, ∑ k, ∑ l, (a i : ℂ) * b l * (D.Q i k * D.P k l) / S.valency l
      = ∑ i, ∑ l, (a i : ℂ) * b l * (D.Q * D.P) i l / S.valency l := by
        refine Fintype.sum_congr _ _ fun i => ?_
        rw [Finset.sum_comm]
        refine Fintype.sum_congr _ _ fun l => ?_
        rw [Matrix.mul_apply, ← Finset.sum_div, Finset.mul_sum]
    _ = _ := by
        rw [D.Q_mul_P, Finset.mul_sum]
        refine Fintype.sum_congr _ _ fun i => ?_
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero, ite_div, zero_div]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        ring

include D in
/-- **Original Theorem 3.9 for every commutative scheme** (clique–coclique bound):
if `Y` is an `M`-clique and `Z` an `M'`-clique with `M ∩ M' = {0}`, then
`|Y| |Z| ≤ |X|`. -/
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
  have hab (i : I) : (a i : ℂ) * b i / S.valency i = if i = 0 then 1 else 0 := by
    split_ifs with hi
    · subst hi
      simp [a, b, S.innerDistribution_zero Y hYne, S.innerDistribution_zero Z hZne]
    · by_cases hiM : i ∈ M
      · by_cases hiM' : i ∈ M'
        · exact absurd (hMM i hiM hiM') hi
        · simp [b, S.innerDistribution_eq_zero_of_not_mem Z M' hZ i hiM']
      · simp [a, S.innerDistribution_eq_zero_of_not_mem Y M hY i hiM]
  have hsum := D.sum_transform_mul_star_div a b
  simp only [hab, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one] at hsum
  have hterm (k : I) : 0 ≤ (∑ i, (a i : ℂ) * D.Q i k) * star (∑ l, (b l : ℂ) * D.Q l k) /
      D.multiplicity k := by
    have h1 := D.transform_nonneg Y k
    have h2 := D.transform_nonneg Z k
    rw [star_of_nonneg h2, D.multiplicity_eq_real]
    exact div_nonneg (mul_nonneg h1 h2) (by exact_mod_cast (D.realMultiplicity_pos k).le)
  have hle := Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_univ (0 : I))
  have h0a := D.ctransform_zero Y hYne
  have h0b := D.ctransform_zero Z hZne
  simp only [ctransform] at h0a h0b
  rw [hsum, h0a, h0b, star_natCast, D.multiplicity_zero, div_one] at hle
  exact_mod_cast hle


/-- `Y` is a `T`-design when `(aQ)_k = 0` for every `k ∈ T`. -/
def IsDesign (Y : Finset X) (T : Finset I) : Prop := ∀ k ∈ T, D.ctransform Y k = 0

/-- **Original Theorem 3.10 for every commutative scheme:** `Y` is a `T`-design
exactly when `E_k χ_Y = 0` for `k ∈ T`. -/
theorem isDesign_iff_projection (Y : Finset X) (hY : Y.Nonempty) (T : Finset I) :
    D.IsDesign Y T ↔ ∀ k ∈ T, D.projection k *ᵥ cChar Y = 0 :=
  forall₂_congr fun k _ => D.transform_eq_zero_iff Y hY k

/-- The transformed distribution transforms back: `Σ_j (aQ)_j P_k(j) = |X| a_k`. -/
theorem ctransform_P (Y : Finset X) (k : I) :
    ∑ j, D.ctransform Y j * D.P j k = (Fintype.card X : ℂ) * S.innerDistribution Y k :=
  D.transform_Q_P (fun i => (S.innerDistribution Y i : ℂ)) k

/-- **Original Theorem 3.11 for every commutative scheme.** The normalized vector
`c = aQ / |Y|` of a `T`-design is a program of `(P, N \ T)`: `c_0 = 1`, `c ≥ 0`,
`c_j = 0` on `T`, `cP ≥ 0`, with objective `Σ_j c_j = |X| / |Y|`. -/
theorem design_isProgram (Y : Finset X) (hne : Y.Nonempty) (T : Finset I)
    (hY : D.IsDesign Y T) :
    D.ctransform Y 0 / Y.card = 1 ∧ (∀ j, 0 ≤ D.ctransform Y j / Y.card) ∧
      (∀ j ∈ T, D.ctransform Y j / Y.card = 0) ∧
      (∀ k, 0 ≤ ∑ j, D.ctransform Y j / Y.card * D.P j k) ∧
      ∑ j, D.ctransform Y j / Y.card = (Fintype.card X : ℂ) / Y.card := by
  have hw : (Y.card : ℂ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  have hpos : (0 : ℂ) ≤ Y.card := by exact_mod_cast Nat.zero_le _
  refine ⟨by rw [D.ctransform_zero Y hne, div_self hw], fun j => div_nonneg
    (D.transform_nonneg Y j) hpos, fun j hj => by rw [hY j hj, zero_div], fun k => ?_, ?_⟩
  · simp only [div_mul_eq_mul_div, ← Finset.sum_div, D.ctransform_P]
    refine div_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le _) ?_) hpos
    exact_mod_cast S.innerDistribution_nonneg Y k
  · have := D.ctransform_P Y 0
    simp only [D.P_zero, mul_one, S.innerDistribution_zero Y hne, Complex.ofReal_one] at this
    rw [← Finset.sum_div, this]

/-- **The LP bound for designs (original (3.29)) for every commutative scheme**, in
dual-certificate form: if `β_0 = 1`, `β ≥ 0` and `Re Σ_k β_k P_k(j) ≤ 0` for `j ∉ T`,
`j ≠ 0`, then every `T`-design satisfies `|X| / |Y| ≤ Σ_k β_k v_k`. -/
theorem design_bound (Y : Finset X) (hne : Y.Nonempty) (T : Finset I) (hY : D.IsDesign Y T)
    (β : I → ℝ) (hβ0 : β 0 = 1) (hβ : ∀ k, 0 ≤ β k)
    (hcert : ∀ j, j ∉ T → j ≠ 0 → (∑ k, (β k : ℂ) * D.P j k).re ≤ 0) :
    (Fintype.card X : ℝ) / Y.card ≤ ∑ k, β k * S.valency k := by
  set d : I → ℂ := fun j => ∑ k, (β k : ℂ) * D.P j k
  have hG : ∑ j, D.ctransform Y j * d j =
      (Fintype.card X : ℂ) * ((∑ k, β k * S.innerDistribution Y k : ℝ) : ℂ) := by
    simp only [d, Finset.mul_sum]
    rw [Finset.sum_comm]
    push_cast
    rw [Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun k => ?_
    have := D.ctransform_P Y k
    calc ∑ j, D.ctransform Y j * ((β k : ℂ) * D.P j k)
        = (β k : ℂ) * ∑ j, D.ctransform Y j * D.P j k := by
          rw [Finset.mul_sum]; exact Fintype.sum_congr _ _ fun j => by ring
      _ = _ := by rw [this]; ring
  have hlow : 1 ≤ ∑ k, β k * S.innerDistribution Y k := by
    have := Finset.single_le_sum (fun k _ => mul_nonneg (hβ k) (S.innerDistribution_nonneg Y k))
      (Finset.mem_univ (0 : I))
    simpa [hβ0, S.innerDistribution_zero Y hne] using this
  have hre : ∑ j, (D.ctransform Y j * d j).re =
      (Fintype.card X : ℝ) * ∑ k, β k * S.innerDistribution Y k := by
    rw [← Complex.re_sum, hG]
    simp
  have hterm : ∀ j, (D.ctransform Y j * d j).re ≤
      if j = 0 then (Y.card : ℝ) * ∑ k, β k * S.valency k else 0 := by
    intro j
    have hn : 0 ≤ D.ctransform Y j := D.transform_nonneg Y j
    rw [re_mul_of_nonneg hn]
    split_ifs with hj
    · subst hj
      rw [D.ctransform_zero Y hne]
      simp [d, D.P_principal]
    · by_cases hjT : j ∈ T
      · simp [hY j hjT]
      · exact mul_nonpos_of_nonneg_of_nonpos (Complex.nonneg_iff.mp (D.transform_nonneg Y j)).1
          (hcert j hjT hj)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ univ) => hterm j
  rw [Finset.sum_ite_eq'] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  have hc : (0 : ℝ) < Fintype.card X := S.card_pos_real
  have hy : (0 : ℝ) < Y.card := by exact_mod_cast hne.card_pos
  rw [div_le_iff₀ hy]
  nlinarith

end ComplexCanonicalSpectralData

/-- Every point has `v_i` points in relation `i` *to* it. -/
theorem card_relation_to (S : AssociationScheme X I) (i : I) (y : X) :
    (univ.filter fun x => S.relation x y = i).card = S.valency i := by
  rw [← valency_inverse S i, ← S.valency_count (S.inverse i) y]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  rw [S.reverse x y]
  constructor
  · rintro rfl; rfl
  · intro h
    rw [← S.inverse_inverse (S.relation x y), h, S.inverse_inverse]

/-- Original (3.19) for every scheme: the double count behind the Elias argument. -/
theorem sum_card_inter_crown_general (S : AssociationScheme X I) (Y : Finset X) (L : Finset I) :
    ∑ x, (Y ∩ S.crown L x).card = Y.card * ∑ i ∈ L, S.valency i := by
  have h1 (x : X) : (Y ∩ S.crown L x).card =
      ∑ y ∈ Y, if S.relation x y ∈ L then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp [crown]
  have h2 (y : X) : (∑ x, if S.relation x y ∈ L then 1 else 0) = ∑ i ∈ L, S.valency i := by
    rw [← Finset.card_filter, Finset.card_eq_sum_card_fiberwise (f := fun x => S.relation x y)
      (t := L) (fun x hx => by simpa using hx)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← card_relation_to S i y]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hi, h⟩⟩
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [h2]
  simp

/-- **Original Theorem 3.7 (Elias) for every scheme:** every `M`-clique `Y` meets
some crown `C_L(e)` in an `M`-clique `Y'` with `|Y| / |X| ≤ |Y'| / |C_L(e)|`. -/
theorem elias_general (S : AssociationScheme X I) (Y : Finset X) (L M : Finset I)
    (hY : S.IsClique Y M) :
    ∃ e : X, S.IsClique (Y ∩ S.crown L e) M ∧
      Y.card * (S.crown L e).card ≤ Fintype.card X * (Y ∩ S.crown L e).card := by
  have := S.nonempty_points
  obtain ⟨e, -, he⟩ := Finset.exists_max_image univ (fun x => (Y ∩ S.crown L x).card)
    Finset.univ_nonempty
  refine ⟨e, fun x hx y hy => hY x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1, ?_⟩
  rw [card_crown, ← sum_card_inter_crown_general S]
  calc
    ∑ x, (Y ∩ S.crown L x).card ≤ ∑ _x : X, (Y ∩ S.crown L e).card :=
      Finset.sum_le_sum fun x _ => he x (Finset.mem_univ x)
    _ = _ := by simp

end
end Delsarte.AssociationScheme
