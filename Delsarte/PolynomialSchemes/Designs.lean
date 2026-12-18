module
public import Delsarte.PolynomialSchemes.Codes
public import Delsarte.AssociationScheme.DesignPrograms
public import Delsarte.AssociationScheme.Parameters

@[expose] public section

/-!
# Designs in Q-polynomial schemes

Original Section 5.3. In a Q-polynomial scheme (`Q_k(i) = Φ_k(z_i)` with
`deg Φ_k = k`) a nonempty subset `Y` is a `τ`-design if `(aQ)_1 = ⋯ = (aQ)_τ = 0`.

* Theorem 5.19 (Rao–Wilson bound): a `2e`-design has `|Y| ≥ μ_0 + ⋯ + μ_e`. The
  proof is the linear-programming argument with the Wilson polynomial
  `Ψ_e = Φ_0 + ⋯ + Φ_e`, dual to the Hamming bound.
* Theorem 5.20 (absolute bound): a subset of degree `s` has
  `|Y| ≤ μ_0 + ⋯ + μ_s`. The annihilator polynomial of `Y` turns a combination of
  the restricted idempotents `E_k|_Y`, `k ≤ s`, into a nonzero multiple of the
  identity, and the rank of `E_k` is `μ_k`.
* Theorem 5.21, first half: if a `2e`-design attains the Rao–Wilson bound, the
  Wilson polynomial vanishes at every `z_i` with `a_i ≠ 0`, the degree is `s = e`,
  and the absolute bound is attained as well.
-/

namespace Delsarte.AssociationScheme
open Finset Polynomial Delsarte.PolynomialTheory
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
variable {S : AssociationScheme X (Fin (n + 1))}

/-- A pair of points of `Y` in relation `i` makes `a_i` nonzero. -/
theorem innerDistribution_ne_zero_of_mem (Y : Finset X) (x y : X) (hx : x ∈ Y) (hy : y ∈ Y)
    {i : Fin (n + 1)} (h : S.relation x y = i) : S.innerDistribution Y i ≠ 0 := by
  have hYc : (0 : ℝ) < Y.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  unfold innerDistribution
  rw [Delsarte.subsetForm_eq_sum]
  apply ne_of_gt
  apply div_pos _ hYc
  have hnn (u v : X) : (0 : ℝ) ≤ S.adjacency ℝ i u v := by
    unfold adjacency
    split_ifs <;> norm_num
  apply Finset.sum_pos' (fun u _ => Finset.sum_nonneg fun v _ => hnn u v)
  refine ⟨x, hx, Finset.sum_pos' (fun v _ => hnn x v) ⟨y, hy, ?_⟩⟩
  simp [adjacency, h]

/-- Matrix rank is subadditive. -/
theorem _root_.Matrix.rank_add_le' {m k : Type*} [Fintype k] [Finite m]
    (A B : Matrix m k ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  have := Fintype.ofFinite m
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_add]
  calc Module.finrank ℝ (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank ℝ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

/-- The rank of a finite sum of matrices is at most the sum of the ranks. -/
theorem _root_.Matrix.rank_sum_le' {m k ι : Type*} [Fintype k] [Finite m]
    (s : Finset ι) (A : ι → Matrix m k ℝ) : (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := Matrix.rank_le_card_width (0 : Matrix m k ℝ)
    rw [Matrix.rank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le' _ _).trans (Nat.add_le_add_left ih _)

namespace CanonicalSpectralData
variable (D : S.CanonicalSpectralData)

/-- The Wilson polynomial `Ψ_e = Φ_0 + ⋯ + Φ_e` of a Q-polynomial scheme
(original (5.40)). -/
def wilson (pres : D.QPolynomial) (e : ℕ) : ℝ[X] := ∑ k ∈ ball e, pres.poly k

theorem wilson_eval (pres : D.QPolynomial) (e : ℕ) (i : Fin (n + 1)) :
    (D.wilson pres e).eval (pres.node i) = ∑ k ∈ ball e, D.Q i k := by
  simp [wilson, eval_finsetSum, pres.values]

theorem wilson_natDegree_le (pres : D.QPolynomial) (e : ℕ) :
    (D.wilson pres e).natDegree ≤ e := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  rw [pres.degree k]
  simpa using hk

/-- `μ_0 + ⋯ + μ_e > 0`. -/
theorem sum_ball_multiplicity_pos (e : ℕ) :
    0 < ∑ k ∈ ball (n := n) e, D.multiplicity k :=
  Finset.sum_pos (fun k _ => D.multiplicity_pos k) ⟨0, by simp⟩

/-- The entries of original (2.22): `Σ_i v_i Q_j(i) Q_l(i) = |X| μ_j δ_{jl}`. -/
theorem sum_valency_mul_Q_mul_Q (j l : Fin (n + 1)) :
    ∑ i, (S.valency i : ℝ) * D.Q i j * D.Q i l =
      if j = l then (Fintype.card X : ℝ) * D.multiplicity j else 0 := by
  have h := congrArg (fun M => M j l) D.orthogonality_Q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply,
    smul_eq_mul] at h
  rw [show (∑ i, (S.valency i : ℝ) * D.Q i j * D.Q i l) =
      ∑ i, D.Q i j * (S.valency i : ℝ) * D.Q i l from
    Finset.sum_congr rfl fun i _ => by ring, h]

/-- The Wilson certificate `β_k = (Ψ_e(z_k) / μ'_e)²` of the second proof of
original Theorem 5.19. -/
def wilsonCertificate (pres : D.QPolynomial) (e : ℕ) (k : Fin (n + 1)) : ℝ :=
  ((D.wilson pres e).eval (pres.node k) / ∑ j ∈ ball (n := n) e, D.multiplicity j) ^ 2

theorem wilsonCertificate_zero (pres : D.QPolynomial) (e : ℕ) :
    D.wilsonCertificate pres e 0 = 1 := by
  have hV := (D.sum_ball_multiplicity_pos e).ne'
  simp only [wilsonCertificate, wilson_eval, D.Q_principal]
  rw [div_self hV, one_pow]

theorem wilsonCertificate_nonneg (pres : D.QPolynomial) (e : ℕ) (k : Fin (n + 1)) :
    0 ≤ D.wilsonCertificate pres e k := sq_nonneg _

theorem multiplicity_mul_dualValue_wilson (pres : D.QPolynomial) (e : ℕ)
    (j : Fin (n + 1)) :
    D.multiplicity j * LinearProgramming.dualValue D.P (D.wilsonCertificate pres e) j =
      (∑ k, (S.valency k : ℝ) * ((D.wilson pres e).eval (pres.node k)) ^ 2 * D.Q k j) /
        (∑ l ∈ ball (n := n) e, D.multiplicity l) ^ 2 := by
  simp only [LinearProgramming.dualValue, wilsonCertificate, Finset.mul_sum,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [div_pow]
  have := D.multiplicity_mul_P k j
  linear_combination (((D.wilson pres e).eval (pres.node k)) ^ 2 /
    (∑ l ∈ ball (n := n) e, D.multiplicity l) ^ 2) * this

theorem dualValue_wilson_eq_zero (pres : D.QPolynomial) (e : ℕ) (he : 2 * e ≤ n)
    (j : Fin (n + 1)) (hj : 2 * e < j.val) :
    LinearProgramming.dualValue D.P (D.wilsonCertificate pres e) j = 0 := by
  have hm := (D.multiplicity_pos j).ne'
  have hdeg : ((D.wilson pres e) ^ 2).natDegree ≤ 2 * e := by
    calc ((D.wilson pres e) ^ 2).natDegree ≤ 2 * (D.wilson pres e).natDegree :=
          natDegree_pow_le
      _ ≤ 2 * e := by have := D.wilson_natDegree_le pres e; omega
  obtain ⟨b, hb0, hb⟩ := pres.exists_coeffs (2 * e) he _ hdeg
  have hval (k : Fin (n + 1)) :
      ((D.wilson pres e).eval (pres.node k)) ^ 2 = ∑ l, b l * D.Q k l := by
    rw [← eval_pow, hb]
    simp [eval_finsetSum, pres.values]
  have hsum : ∑ k, (S.valency k : ℝ) * ((D.wilson pres e).eval (pres.node k)) ^ 2 *
      D.Q k j = 0 := by
    simp only [hval, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      ∑ l, ∑ k, (S.valency k : ℝ) * (b l * D.Q k l) * D.Q k j
          = ∑ l, b l * ∑ k, (S.valency k : ℝ) * D.Q k l * D.Q k j := by
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        rw [D.sum_valency_mul_Q_mul_Q]
        split_ifs with hlj
        · subst hlj
          rw [hb0 l hj, zero_mul]
        · rw [mul_zero]
  have h := D.multiplicity_mul_dualValue_wilson pres e j
  rw [hsum, zero_div] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h hm
  · exact h

theorem dualValue_wilson_zero (pres : D.QPolynomial) (e : ℕ) :
    LinearProgramming.dualValue D.P (D.wilsonCertificate pres e) 0 =
      (Fintype.card X : ℝ) / ∑ j ∈ ball (n := n) e, D.multiplicity j := by
  have hV := (D.sum_ball_multiplicity_pos e).ne'
  have h := D.multiplicity_mul_dualValue_wilson pres e 0
  rw [multiplicity_zero, one_mul] at h
  rw [h]
  have hnum : ∑ k, (S.valency k : ℝ) * ((D.wilson pres e).eval (pres.node k)) ^ 2 *
      D.Q k 0 = (Fintype.card X : ℝ) * ∑ j ∈ ball (n := n) e, D.multiplicity j := by
    simp only [wilson_eval, D.Q_zero, mul_one, sq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_comm]
    have hrow (l : Fin (n + 1)) : ∑ k, (S.valency k : ℝ) * D.Q k j * D.Q k l =
        if j = l then (Fintype.card X : ℝ) * D.multiplicity j else 0 :=
      D.sum_valency_mul_Q_mul_Q j l
    calc
      _ = ∑ l ∈ ball e, ∑ k, (S.valency k : ℝ) * D.Q k j * D.Q k l := by
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        simp only [hrow]
        simp [hj]
  rw [hnum, sq, ← mul_div_mul_right _ _ hV]
  field_simp

/-- The strengths `1, …, τ`. -/
abbrev strengthSet (τ : ℕ) : Finset (Fin (n + 1)) := univ.filter fun j => 1 ≤ j.val ∧ j.val ≤ τ

/-- **Original Theorem 5.19 (Rao–Wilson bound).** In a Q-polynomial scheme, a
`2e`-design `Y` (with `2e ≤ n`) has at least `μ_0 + μ_1 + ⋯ + μ_e` points. -/
theorem rao_wilson (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty) (e : ℕ)
    (he : 2 * e ≤ n) (hY : S.IsDesign D.toSpectralData Y (strengthSet (2 * e))) :
    ∑ k ∈ ball (n := n) e, D.multiplicity k ≤ Y.card := by
  have hV := D.sum_ball_multiplicity_pos e
  have hYc : (0 : ℝ) < Y.card := by exact_mod_cast hne.card_pos
  have h := S.design_bound D Y _ hne hY (D.wilsonCertificate pres e)
    (D.wilsonCertificate_zero pres e) (D.wilsonCertificate_nonneg pres e) ?_
  · rw [D.dualValue_wilson_zero pres e, div_le_div_iff₀ hYc hV] at h
    have hX := S.card_pos_real
    nlinarith
  · intro j hj hj0
    have hj1 : 1 ≤ j.val := by
      rcases Nat.eq_zero_or_pos j.val with h | h
      · exact absurd (Fin.ext h) hj0
      · exact h
    have : 2 * e < j.val := by
      by_contra hle
      exact hj (by simp [hj1]; omega)
    exact (D.dualValue_wilson_eq_zero pres e he j this).le

/-- The classes `i ≠ 0` that occur in `Y`. -/
abbrev degreeSet (Y : Finset X) : Finset (Fin (n + 1)) :=
  {i | i ≠ 0 ∧ S.innerDistribution Y i ≠ 0}

/-- The annihilator polynomial `∏_{i ∈ M} (z - z_i)` of `Y`, expanded as
`Σ_k c_k Φ_k`, combines the restricted idempotents `E_k|_Y`, `k ≤ s`, into a nonzero
multiple of the identity (proof of original Theorem 5.20). -/
theorem exists_idempotent_comb (pres : D.QPolynomial) (Y : Finset X) :
    ∃ c : Fin (n + 1) → ℝ, ∃ g : ℝ, g ≠ 0 ∧
      ∑ k ∈ ball (n := n) (S.degree Y),
        (c k * Fintype.card X) • (D.projection k).submatrix (Subtype.val : Y → X)
          Subtype.val = g • (1 : Matrix Y Y ℝ) := by
  classical
  set M := degreeSet (S := S) Y
  have hs : S.degree Y = #M := rfl
  have hsn : #M ≤ n := by
    have h : M ⊆ univ.erase 0 := by
      intro k hk
      simp only [M, degreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [hk.1]
    have := Finset.card_le_card h
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin] at this
    omega
  set γ : ℝ[X] := ∏ i ∈ M, (Polynomial.X - C (pres.node i))
  have hγdeg : γ.natDegree = #M := by
    simp only [γ]
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  obtain ⟨c, hc0, hc⟩ := pres.exists_coeffs #M hsn γ hγdeg.le
  have hval (i : Fin (n + 1)) : γ.eval (pres.node i) = ∑ k, c k * D.Q i k := by
    rw [hc]
    simp [eval_finsetSum, pres.values]
  have hγ0 : γ.eval (pres.node 0) ≠ 0 := by
    simp only [γ, eval_prod, eval_sub, eval_X, eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    simp only [M, degreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have : pres.node 0 ≠ pres.node i := fun h => hi.1 (pres.node_injective h).symm
    exact sub_ne_zero.mpr this
  -- restricted idempotents
  let ι : Y → X := Subtype.val
  let R (k : Fin (n + 1)) : Matrix Y Y ℝ :=
    (c k * Fintype.card X) • (D.projection k).submatrix ι ι
  have hsumR : ∑ k ∈ ball (n := n) #M, R k = γ.eval (pres.node 0) • (1 : Matrix Y Y ℝ) := by
    ext y y'
    simp only [R, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      smul_eq_mul, D.projection_apply, Matrix.one_apply]
    have hsum : ∑ k ∈ ball (n := n) #M,
        c k * (Fintype.card X : ℝ) * (D.Q (S.relation (ι y) (ι y')) k / Fintype.card X) =
        γ.eval (pres.node (S.relation (ι y) (ι y'))) := by
      rw [hval]
      rw [← Finset.sum_subset (Finset.subset_univ (ball (n := n) #M))]
      · have hX := S.card_ne_zero_real
        apply Finset.sum_congr rfl
        intro k _
        field_simp
      · intro k _ hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
        rw [hc0 k hk, zero_mul]
    rw [hsum]
    by_cases hyy : y = y'
    · subst hyy
      simp [ι]
    · have hne' : (y : X) ≠ y' := fun h => hyy (Subtype.ext h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hyy), mul_zero]
      have hrel : S.relation (ι y) (ι y') ∈ M := by
        simp only [M, degreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => hne' ((S.diagonal _ _).mp h), ?_⟩
        exact innerDistribution_ne_zero_of_mem Y y y' y.2 y'.2 rfl
      simp only [γ, eval_prod]
      exact Finset.prod_eq_zero hrel (by simp)
  exact ⟨c, γ.eval (pres.node 0), hγ0, hsumR⟩

/-- **Original Theorem 5.20 (absolute bound).** In a Q-polynomial scheme a
subset of degree `s` has at most `μ_0 + μ_1 + ⋯ + μ_s` points. -/
theorem absolute_bound (pres : D.QPolynomial) (Y : Finset X) :
    (Y.card : ℝ) ≤ ∑ k ∈ ball (n := n) (S.degree Y), D.multiplicity k := by
  classical
  obtain ⟨c, g, hg0, hsumR⟩ := D.exists_idempotent_comb pres Y
  let ι : Y → X := Subtype.val
  let R (k : Fin (n + 1)) : Matrix Y Y ℝ :=
    (c k * Fintype.card X) • (D.projection k).submatrix ι ι
  have hrank1 : (g • (1 : Matrix Y Y ℝ)).rank = Y.card := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.rank_diagonal]
    simp [hg0]
  have hrankR (k : Fin (n + 1)) : (R k).rank ≤ (D.projection k).rank := by
    calc (R k).rank = ((c k * Fintype.card X) • (1 : Matrix Y Y ℝ) *
          (D.projection k).submatrix ι ι).rank := by
          simp only [R, Matrix.smul_mul, one_mul]
      _ ≤ ((D.projection k).submatrix ι ι).rank := Matrix.rank_mul_le_right _ _
      _ ≤ (D.projection k).rank := Matrix.rank_submatrix_le _ _ _
  have hle : (Y.card : ℝ) ≤
      ∑ k ∈ ball (n := n) (S.degree Y), ((D.projection k).rank : ℝ) := by
    have h1 := Matrix.rank_sum_le' (ball (n := n) (S.degree Y)) R
    rw [hsumR, hrank1] at h1
    have h2 : ∑ k ∈ ball (n := n) (S.degree Y), (R k).rank ≤
        ∑ k ∈ ball (n := n) (S.degree Y), (D.projection k).rank :=
      Finset.sum_le_sum fun k _ => hrankR k
    exact_mod_cast h1.trans h2
  simpa only [← D.multiplicity_eq_rank] using hle

/-- **Original Theorem 5.21, first half (tight designs).** If a `2e`-design attains
the Rao–Wilson bound `|Y| = μ_0 + ⋯ + μ_e`, then the Wilson polynomial `Ψ_e`
vanishes at every `z_i` (`i ≠ 0`) with `a_i ≠ 0`, the degree of `Y` is `s = e`, and
the absolute bound `|Y| ≤ μ_0 + ⋯ + μ_s` is attained as well. -/
theorem tight_of_rao_wilson_eq (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (e : ℕ) (he : 2 * e ≤ n) (hY : S.IsDesign D.toSpectralData Y (strengthSet (2 * e)))
    (heq : ∑ k ∈ ball (n := n) e, D.multiplicity k = Y.card) :
    (∀ i, i ≠ 0 → S.innerDistribution Y i ≠ 0 → (D.wilson pres e).eval (pres.node i) = 0) ∧
      S.degree Y = e ∧ (Y.card : ℝ) = ∑ k ∈ ball (n := n) (S.degree Y), D.multiplicity k := by
  classical
  have hV := D.sum_ball_multiplicity_pos e
  have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  obtain ⟨hprog, hg⟩ := S.design_isProgram D Y _ hne hY
  have hslack := LinearProgramming.slackness_of_optimal D.P (fun u => D.P_zero u)
    (S.designDistribution D Y) (D.wilsonCertificate pres e) hprog.atZero
    (D.wilsonCertificate_zero pres e) (D.wilsonCertificate_nonneg pres e)
    hprog.transformed ?_ ?_
  · have hroot (i : Fin (n + 1)) (hi : i ≠ 0) (ha : S.innerDistribution Y i ≠ 0) :
        (D.wilson pres e).eval (pres.node i) = 0 := by
      have h1 := hslack.1 i hi
      have hT : LinearProgramming.transform D.P (S.designDistribution D Y) i ≠ 0 := by
        unfold LinearProgramming.transform
        rw [S.designDistribution_transform]
        exact div_ne_zero (mul_ne_zero S.card_ne_zero_real ha) hYc
      rcases mul_eq_zero.mp h1 with h | h
      · simp only [wilsonCertificate] at h
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        rcases div_eq_zero_iff.mp this with h' | h'
        · exact h'
        · exact absurd h' hV.ne'
      · exact absurd h hT
    have hdeg : S.degree Y = e := by
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        set T := degreeSet (S := S) Y
        have hTc : S.degree Y = #T := rfl
        have hzero : D.wilson pres e = 0 := by
          apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (D.wilson pres e)
            (f := fun t : T => pres.node t.1)
            (fun s t hst => Subtype.ext (pres.node_injective hst))
          · intro t
            have ht := t.2
            simp only [T, degreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact hroot t.1 ht.1 ht.2
          · rw [Fintype.card_coe, ← hTc]
            exact lt_of_le_of_lt (D.wilson_natDegree_le pres e) hlt
        have h0 := D.wilson_eval pres e 0
        rw [hzero, eval_zero] at h0
        simp only [D.Q_principal] at h0
        exact hV.ne' h0.symm
      · have hmw := QPolynomial.macWilliams D pres
          (LinearProgramming.transform D.Q (S.innerDistribution Y))
          (by
            show (∑ i, S.innerDistribution Y i * D.Q i 0) ≠ 0
            simp only [D.Q_zero, mul_one]
            rw [S.sum_innerDistribution Y hne]
            exact hYc)
          (2 * e) he
          (fun j hj1 hj => hY j (by simp [hj1, hj]))
        have hset : ({k | k ≠ 0 ∧ LinearProgramming.transform D.P
            (LinearProgramming.transform D.Q (S.innerDistribution Y)) k ≠ 0} :
              Finset (Fin (n + 1))) = degreeSet (S := S) Y := by
          ext k
          simp only [degreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
          have := D.transform_Q_P (S.innerDistribution Y) k
          unfold LinearProgramming.transform
          rw [this]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun h => h2 (by rw [h, mul_zero])⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, mul_ne_zero S.card_ne_zero_real h2⟩
        rw [hset] at hmw
        have : S.degree Y = #(degreeSet (S := S) Y) := rfl
        omega
    exact ⟨hroot, hdeg, by rw [hdeg]; exact heq.symm⟩
  · intro u hu
    by_cases hu' : 2 * e < u.val
    · rw [D.dualValue_wilson_eq_zero pres e he u hu', mul_zero]
    · have hu1 : 1 ≤ u.val := by
        rcases Nat.eq_zero_or_pos u.val with h | h
        · exact absurd (Fin.ext h) hu
        · exact h
      have hmem : u ∉ univ \ strengthSet (n := n) (2 * e) := by
        simp [hu1]
        omega
      rw [hprog.supported u hmem, zero_mul]
  · rw [hg, D.dualValue_wilson_zero pres e, heq]

end CanonicalSpectralData
end
end Delsarte.AssociationScheme
