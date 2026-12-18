module
public import Delsarte.PolynomialSchemes.Basic

@[expose] public section

/-!
# Metric schemes are P-polynomial

Original Section 5.2.1. For a symmetric scheme with relations `R_0, …, R_n` put
`ρ(x, y) = k` for `(x, y) ∈ R_k`. The scheme is *metric* if `ρ` is a distance and,
whenever `ρ(x, y) = k ≥ 1`, some point is at distance `1` from `x` and at distance
`k - 1` from `y`.

This file proves original Theorem 5.6: a symmetric scheme is P-polynomial if and
only if it is metric. A metric scheme is P-polynomial with respect to the nodes
`z_u = v_1 - P_1(u)`. The intersection
numbers `p_{1,k}^{(m)}` vanish for `m > k + 1` and `p_{1,k}^{(k+1)} ≠ 0`, so the
eigenvalue relation (2.19) expresses `P_{k+1}(u)` as a polynomial of degree `k + 1`
in `P_1(u)`.
-/

namespace Delsarte.AssociationScheme
open Finset Polynomial Delsarte.PolynomialTheory
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

/-- Original Section 5.2.1: a metric scheme. The relation index is a distance
(symmetric, with the triangle inequality), and every pair at distance `k ≥ 1` has
a point at distance `1` from the first point and `k - 1` from the second. -/
structure IsMetric (S : AssociationScheme X (Fin (n + 1))) : Prop where
  /-- The scheme is symmetric, so `ρ(x, y) = ρ(y, x)`. -/
  symm : S.IsSymmetric
  /-- The triangle inequality `ρ(x, z) ≤ ρ(x, y) + ρ(y, z)`. -/
  triangle : ∀ x y z,
    (S.relation x z).val ≤ (S.relation x y).val + (S.relation y z).val
  /-- A point at distance `k ≥ 1` from `y` has a neighbour at distance `k - 1`. -/
  nondegenerate : ∀ x y, 1 ≤ (S.relation x y).val →
    ∃ z, (S.relation x z).val = 1 ∧ (S.relation z y).val + 1 = (S.relation x y).val

variable {S : AssociationScheme X (Fin (n + 1))}

/-- The index of distance one (or `0` when `n = 0`). -/
def oneIdx (n : ℕ) : Fin (n + 1) := ⟨min 1 n, by omega⟩

namespace IsMetric
variable (hM : S.IsMetric)
include hM

/-- In a metric scheme `p_{1,k}^{(m)} = 0` for `m > k + 1`. -/
theorem intersection_one_eq_zero (k m : Fin (n + 1)) (hkm : k.val + 1 < m.val) :
    S.intersection (oneIdx n) k m = 0 := by
  obtain ⟨x, y, hxy⟩ := S.nonempty_relation m
  rw [← hxy, ← S.intersection_count]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro z - ⟨h1, h2⟩
  have ht := hM.triangle x z y
  rw [h1, h2, hxy] at ht
  simp only [oneIdx] at ht
  omega

/-- In a metric scheme `p_{1,k}^{(k+1)} ≠ 0`. -/
theorem intersection_one_succ_ne_zero (k m : Fin (n + 1)) (hkm : m.val = k.val + 1) :
    S.intersection (oneIdx n) k m ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := S.nonempty_relation m
  rw [← hxy, ← S.intersection_count]
  obtain ⟨z, hz1, hz2⟩ := hM.nondegenerate x y (by rw [hxy]; omega)
  apply Finset.card_ne_zero.mpr
  refine ⟨z, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · apply Fin.ext
    simp only [oneIdx]
    omega
  · apply Fin.ext
    rw [hxy] at hz2
    omega

variable (D : S.CanonicalSpectralData)

/-- In a metric scheme each `P_k(u)` is a polynomial of degree exactly `k` in
`P_1(u)` (from original (5.15)). -/
theorem exists_poly (k : ℕ) (hk : k ≤ n) :
    ∃ φ : ℝ[X], φ ≠ 0 ∧ φ.natDegree = k ∧
      ∀ u, φ.eval (D.P u (oneIdx n)) = D.P u ⟨k, by omega⟩ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · refine ⟨1, one_ne_zero, natDegree_one, fun u => ?_⟩
    rw [eval_one]
    exact (D.P_zero u).symm
  · have hih : ∀ m, m < k + 1 → ∃ φ : ℝ[X], φ ≠ 0 ∧ φ.natDegree = m ∧
        ∀ u, (m ≤ n → φ.eval (D.P u (oneIdx n)) = D.P u ⟨min m n, by omega⟩) := by
      intro m hm
      obtain ⟨φ, h1, h2, h3⟩ := ih m hm (by omega)
      refine ⟨φ, h1, h2, fun u _ => ?_⟩
      rw [h3 u]
      congr 2
      omega
    choose! φ hφ0 hφd hφe using hih
    set K : Fin (n + 1) := ⟨k, by omega⟩
    set K1 : Fin (n + 1) := ⟨k + 1, by omega⟩
    have hone : (oneIdx n).val = 1 := by simp [oneIdx]; omega
    set p : Fin (n + 1) → ℝ := fun m => (S.intersection (oneIdx n) K m : ℝ)
    have hp1 : p K1 ≠ 0 := by
      simp only [p]
      exact_mod_cast hM.intersection_one_succ_ne_zero K K1 rfl
    set low : Finset (Fin (n + 1)) := univ.filter fun m => m.val ≤ k
    set ψ : ℝ[X] := C (p K1)⁻¹ *
      (Polynomial.X * φ k - ∑ m ∈ low, C (p m) * φ m.val)
    have hlow_deg : (∑ m ∈ low, C (p m) * φ m.val).natDegree ≤ k := by
      apply natDegree_sum_le_of_forall_le
      intro m hm
      simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      calc (C (p m) * φ m.val).natDegree ≤ (φ m.val).natDegree := natDegree_C_mul_le _ _
        _ = m.val := hφd m.val (by omega)
        _ ≤ k := hm
    have hXφ : (Polynomial.X * φ k).natDegree = k + 1 := by
      rw [natDegree_mul Polynomial.X_ne_zero (hφ0 k (by omega)), natDegree_X, hφd k (by omega)]
      ring
    have hψdeg : ψ.natDegree = k + 1 := by
      simp only [ψ]
      rw [natDegree_C_mul (inv_ne_zero hp1), natDegree_sub_eq_left_of_natDegree_lt
        (by rw [hXφ]; omega), hXφ]
    refine ⟨ψ, ?_, hψdeg, fun u => ?_⟩
    · intro h
      rw [h, natDegree_zero] at hψdeg
      omega
    · -- the eigenvalue relation (2.19) for `i = 1`, `j = k`
      have hrel := D.P_mul_P u (oneIdx n) K
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun m : Fin (n + 1) => m.val ≤ k)]
        at hrel
      have hhigh : ∑ m ∈ univ.filter (fun m : Fin (n + 1) => ¬ m.val ≤ k),
          (S.intersection (oneIdx n) K m : ℝ) * D.P u m = p K1 * D.P u K1 := by
        rw [Finset.sum_eq_single K1]
        · intro m hm hmK
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have hgt : k + 1 < m.val := by
            have : m.val ≠ k + 1 := fun h => hmK (Fin.ext h)
            omega
          rw [hM.intersection_one_eq_zero K m hgt]
          simp
        · intro h
          simp [K1] at h
      rw [hhigh] at hrel
      have hlowval : ∑ m ∈ low, (S.intersection (oneIdx n) K m : ℝ) * D.P u m =
          (∑ m ∈ low, C (p m) * φ m.val).eval (D.P u (oneIdx n)) := by
        rw [eval_finsetSum]
        apply Finset.sum_congr rfl
        intro m hm
        simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rw [eval_mul, eval_C, hφe m.val (by omega) u (by omega)]
        congr 2
        apply Fin.ext
        simp only
        omega
      have hk' : (φ k).eval (D.P u (oneIdx n)) = D.P u K := by
        rw [hφe k (by omega) u (by omega)]
        congr 2
        omega
      simp only [ψ, eval_mul, eval_C, eval_sub, eval_X]
      rw [hk', ← hlowval]
      have : D.P u K1 = (D.P u (oneIdx n) * D.P u K -
          ∑ m ∈ low, (S.intersection (oneIdx n) K m : ℝ) * D.P u m) / p K1 := by
        rw [eq_div_iff hp1]
        linarith
      rw [this]
      field_simp

/-- **Original Theorem 5.6, first half.** A metric scheme is P-polynomial, with
respect to the nodes `z_u = v_1 - P_1(u)`. -/
theorem nonempty_pPolynomial : Nonempty D.PPolynomial := by
  classical
  choose φ hφ0 hφd hφe using hM.exists_poly D
  set v1 : ℝ := (S.valency (oneIdx n) : ℝ)
  have hq : (C v1 - Polynomial.X : ℝ[X]).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by simp), natDegree_X]
  have hnode (u : Fin (n + 1)) (k : Fin (n + 1)) :
      ((φ k.val k.is_le).comp (C v1 - Polynomial.X)).eval (v1 - D.P u (oneIdx n)) = D.P u k := by
    rw [eval_comp, eval_sub, eval_C, eval_X, sub_sub_cancel, hφe]
  refine ⟨{
    node := fun u => v1 - D.P u (oneIdx n)
    node_zero := by simp [v1, D.P_principal]
    node_nonneg := fun u => by
      have := D.abs_P_le (oneIdx n) u
      simp only [v1]
      linarith [le_abs_self (D.P u (oneIdx n))]
    node_injective := ?_
    poly := fun k => (φ k.val k.is_le).comp (C v1 - Polynomial.X)
    nonzero := ?_
    degree := ?_
    values := fun u k => hnode u k }⟩
  · intro i j hij
    have hrow (k : Fin (n + 1)) : D.P i k = D.P j k := by
      simp only at hij
      rw [← hnode i k, ← hnode j k, hij]
    by_contra hne
    have h := congrFun (congrFun D.P_mul_Q j) i
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
    have h' := congrFun (congrFun D.P_mul_Q i) i
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h'
    simp only [← hrow] at h
    rw [h'] at h
    simp only [Ne.symm hne, ite_false, mul_zero, ite_true, mul_one] at h
    exact S.card_ne_zero_real h
  · intro k h
    rw [comp_eq_zero_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact hφ0 _ _ h
    · have := congrArg natDegree h
      rw [hq, natDegree_C] at this
      exact one_ne_zero this
  · intro k
    rw [natDegree_comp, hq, mul_one, hφd]

end IsMetric

namespace CanonicalSpectralData
variable (D : S.CanonicalSpectralData)

/-- The columns of `P` are linearly independent functions of the eigenspace index. -/
theorem eq_zero_of_sum_mul_P (d : Fin (n + 1) → ℝ) (h : ∀ u, ∑ m, d m * D.P u m = 0)
    (m : Fin (n + 1)) : d m = 0 := by
  have hQP (j : Fin (n + 1)) : ∑ u, D.Q j u * (∑ m, d m * D.P u m) =
      (Fintype.card X : ℝ) * d j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrow (l : Fin (n + 1)) : ∑ u, D.Q j u * D.P u l =
        if j = l then (Fintype.card X : ℝ) else 0 := by
      have := congrFun (congrFun D.Q_mul_P j) l
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    calc
      ∑ l, ∑ u, D.Q j u * (d l * D.P u l) = ∑ l, d l * ∑ u, D.Q j u * D.P u l := by
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ = _ := by
        simp only [hrow, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring
  have := hQP m
  simp only [h, mul_zero, Finset.sum_const_zero] at this
  rcases mul_eq_zero.mp this.symm with h' | h'
  · exact absurd h' S.card_ne_zero_real
  · exact h'

/-- In a P-polynomial scheme with `n ≥ 1`, `P_1(u) = v_1 + b z_u` for some `b ≠ 0`
(original remark (ii) of Section 5.1). -/
theorem PPolynomial.P_one_affine (pres : D.PPolynomial) (hn : 1 ≤ n) :
    ∃ b : ℝ, b ≠ 0 ∧ ∀ u, D.P u (oneIdx n) = S.valency (oneIdx n) + b * pres.node u := by
  have hone : (oneIdx n).val = 1 := by simp [oneIdx]; omega
  have hdeg : (pres.poly (oneIdx n)).natDegree = 1 := by rw [pres.degree, hone]
  have hlin (z : ℝ) : (pres.poly (oneIdx n)).eval z =
      (pres.poly (oneIdx n)).coeff 1 * z + (pres.poly (oneIdx n)).coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hdeg.le]
    simp
  refine ⟨(pres.poly (oneIdx n)).coeff 1, ?_, fun u => ?_⟩
  · have := leadingCoeff_ne_zero.mpr (pres.nonzero (oneIdx n))
    rwa [leadingCoeff, hdeg] at this
  · have h0 := pres.values 0 (oneIdx n)
    rw [D.P_principal, pres.node_zero, hlin, mul_zero, zero_add] at h0
    rw [← pres.values u (oneIdx n), hlin, h0]
    ring

/-- In a P-polynomial scheme, `p_{1,k}^{(m)} = 0` for `m > k + 1` and
`p_{1,k}^{(k+1)} ≠ 0` (from the three-term relation (5.15)). -/
theorem PPolynomial.intersection_one (pres : D.PPolynomial) (hn : 1 ≤ n)
    (k : Fin (n + 1)) (hk : k.val + 1 ≤ n) :
    (∀ m : Fin (n + 1), k.val + 1 < m.val → S.intersection (oneIdx n) k m = 0) ∧
      S.intersection (oneIdx n) k ⟨k.val + 1, by omega⟩ ≠ 0 := by
  obtain ⟨b, hb, hP1⟩ := PPolynomial.P_one_affine D pres hn
  set v1 : ℝ := (S.valency (oneIdx n) : ℝ)
  set L : ℝ[X] := (C v1 + C b * Polynomial.X) * pres.poly k
  have hLdeg : L.natDegree = k.val + 1 := by
    simp only [L]
    have hlin : (C v1 + C b * Polynomial.X : ℝ[X]).natDegree = 1 := by
      rw [add_comm, natDegree_add_C, natDegree_C_mul_X _ hb]
    have hlin0 : (C v1 + C b * Polynomial.X : ℝ[X]) ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hlin
      exact zero_ne_one hlin
    rw [natDegree_mul hlin0 (pres.nonzero k), hlin, pres.degree]
    ring
  obtain ⟨c, hc0, hc⟩ := pres.exists_coeffs (k.val + 1) hk L hLdeg.le
  -- comparing the two expansions of `P_1(u) P_k(u)`
  have hcoef (m : Fin (n + 1)) : (S.intersection (oneIdx n) k m : ℝ) = c m := by
    have := D.eq_zero_of_sum_mul_P
      (fun m => (S.intersection (oneIdx n) k m : ℝ) - c m) ?_ m
    · linarith
    · intro u
      have h1 := D.P_mul_P u (oneIdx n) k
      have h2 : L.eval (pres.node u) = ∑ m, c m * D.P u m := by
        rw [hc]
        simp [eval_finsetSum, pres.values]
      have h3 : L.eval (pres.node u) = D.P u (oneIdx n) * D.P u k := by
        simp only [L, eval_mul, eval_add, eval_C, eval_X, pres.values, hP1 u]
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← h1, ← h2, h3, sub_self]
  refine ⟨fun m hm => ?_, fun h => ?_⟩
  · have := hcoef m
    rw [hc0 m hm] at this
    exact_mod_cast this
  · -- otherwise `L` would have degree at most `k`
    have hck : c ⟨k.val + 1, by omega⟩ = 0 := by
      rw [← hcoef]
      exact_mod_cast h
    have hle : L.natDegree ≤ k.val := by
      rw [hc]
      apply natDegree_sum_le_of_forall_le
      intro m _
      by_cases hm : m.val ≤ k.val
      · exact (natDegree_C_mul_le _ _).trans (by rw [pres.degree]; exact hm)
      · have hcm : c m = 0 := by
          rcases Nat.lt_or_ge (k.val + 1) m.val with h' | h'
          · exact hc0 m h'
          · have : m = ⟨k.val + 1, by omega⟩ := Fin.ext (by simp only; omega)
            rw [this, hck]
        simp [hcm]
    omega

/-- **Original Theorem 5.6, second half.** A symmetric P-polynomial scheme is
metric. -/
theorem PPolynomial.isMetric (hS : S.IsSymmetric) (pres : D.PPolynomial) :
    S.IsMetric := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨hS, fun x y z => ?_, fun x y h => ?_⟩
    · have := (S.relation x z).isLt
      omega
    · have := (S.relation x y).isLt
      omega
  have hone : (oneIdx n).val = 1 := by simp [oneIdx]; omega
  have hI := PPolynomial.intersection_one D pres hn
  -- one step: a neighbour of `x` at distance `j` from `z` puts `x` within `j + 1`
  have hstep (x w z : X) (hxw : S.relation x w = oneIdx n) :
      (S.relation x z).val ≤ (S.relation w z).val + 1 := by
    by_contra hlt
    push Not at hlt
    have hj : (S.relation w z).val + 1 ≤ n := by
      have := (S.relation x z).isLt
      omega
    have h0 := (hI (S.relation w z) hj).1 (S.relation x z) (by omega)
    rw [← S.intersection_count] at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 (Finset.mem_univ w) ⟨hxw, rfl⟩
  -- nondegeneracy
  have hnd (x y : X) (h : 1 ≤ (S.relation x y).val) :
      ∃ z, S.relation x z = oneIdx n ∧ (S.relation z y).val + 1 = (S.relation x y).val := by
    set a := S.relation x y
    have hne := (hI ⟨a.val - 1, by omega⟩
      (show a.val - 1 + 1 ≤ n by have := a.isLt; omega)).2
    have hm : (⟨(⟨a.val - 1, by omega⟩ : Fin (n + 1)).val + 1,
        show a.val - 1 + 1 < n + 1 by have := a.isLt; omega⟩ : Fin (n + 1)) = a :=
      Fin.ext (show a.val - 1 + 1 = a.val by omega)
    rw [hm, ← S.intersection_count] at hne
    obtain ⟨z, hz⟩ := Finset.card_ne_zero.mp hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨z, hz.1, ?_⟩
    rw [hz.2]
    show a.val - 1 + 1 = a.val
    omega
  refine ⟨hS, ?_, fun x y h => ?_⟩
  · -- the triangle inequality, by induction on `ρ(x, y)`
    intro x y z
    induction h : (S.relation x y).val using Nat.strong_induction_on generalizing x with
    | _ a ih =>
    rcases Nat.eq_zero_or_pos a with ha | ha
    · have : x = y := (S.diagonal x y).mp (Fin.ext (by rw [h, ha]; rfl))
      subst this
      omega
    · obtain ⟨w, hxw, hwy⟩ := hnd x y (by omega)
      have := ih (S.relation w y).val (by omega) w rfl
      have := hstep x w z hxw
      omega
  · obtain ⟨z, hz1, hz2⟩ := hnd x y h
    exact ⟨z, by rw [hz1, hone], hz2⟩

/-- **Original Theorem 5.6.** A symmetric association scheme is P-polynomial if and
only if it is metric. -/
theorem isMetric_iff_nonempty_pPolynomial (hS : S.IsSymmetric) :
    S.IsMetric ↔ Nonempty D.PPolynomial :=
  ⟨fun hM => hM.nonempty_pPolynomial D, fun ⟨pres⟩ => PPolynomial.isMetric D hS pres⟩

end CanonicalSpectralData

namespace IsMetric
variable (hM : S.IsMetric)
include hM

/-- **Original Theorem 5.7(i)** for metric schemes (the Hamming bound): a code with
minimum distance greater than `2e` satisfies `|Y| (v_0 + ⋯ + v_e) ≤ |X|`. -/
theorem hamming_bound (D : S.CanonicalSpectralData) (Y : Finset X) (hne : Y.Nonempty)
    (e : ℕ) (he : 2 * e ≤ n) (hY : CanonicalSpectralData.MinDistGt (S := S) Y (2 * e)) :
    (Y.card : ℝ) * ∑ k ∈ CanonicalSpectralData.ball (n := n) e, (S.valency k : ℝ) ≤
      Fintype.card X := by
  obtain ⟨pres⟩ := hM.nonempty_pPolynomial D
  exact D.hamming_bound pres Y hne e he hY

/-- **Original Theorem 5.7(ii)** for metric schemes: a perfect code of order `e`
has external distance exactly `e`, and the Lloyd polynomial of the P-polynomial
structure vanishes at the nodes `z_k` (`k ≠ 0`) with `(aQ)_k ≠ 0`. -/
theorem lloyd_perfect (D : S.CanonicalSpectralData) (Y : Finset X) (hne : Y.Nonempty)
    (e : ℕ) (he : 2 * e ≤ n) (hY : CanonicalSpectralData.MinDistGt (S := S) Y (2 * e))
    (hperf : (Y.card : ℝ) * ∑ k ∈ CanonicalSpectralData.ball (n := n) e,
      (S.valency k : ℝ) = Fintype.card X) :
    ∃ pres : D.PPolynomial,
      (∀ k, k ≠ 0 → LinearProgramming.transform D.Q (S.innerDistribution Y) k ≠ 0 →
        (D.lloyd pres e).eval (pres.node k) = 0) ∧
      #{k | k ≠ 0 ∧ LinearProgramming.transform D.Q (S.innerDistribution Y) k ≠ 0} = e := by
  obtain ⟨pres⟩ := hM.nonempty_pPolynomial D
  exact ⟨pres, D.lloyd_perfect pres Y hne e he hY hperf⟩

end IsMetric
end
end Delsarte.AssociationScheme
