module
public import Delsarte.Polynomial
public import Delsarte.LinearProgramming
public import Delsarte.AssociationScheme.OptimalPrograms
public import Delsarte.Bounds
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Polynomial schemes: orthogonal polynomials and the MacWilliams inequality

A symmetric scheme whose eigenmatrix `P` admits a polynomial presentation
`P_k(i) = Φ_k(z_i)` with `deg Φ_k = k` is *P-polynomial* (original Section 5.1).
This file proves

* original Theorem 5.1: the `Φ_k` are orthogonal for the weight `μ_i`,
  with norms `σ_k² = |X| v_k` and the normalization `Φ_k(0) = σ_k² / σ_0²`,
  and dually for Q-polynomial schemes;
* original Theorem 5.5, the MacWilliams inequality `s(aQ) ≥ ⌊t(a)/2⌋`,
  together with its dual form `s(aP) ≥ ⌊t(a)/2⌋` for Q-polynomial schemes;
* original Theorem 5.7 for P-polynomial schemes: the Hamming bound
  `|Y| (v_0 + ⋯ + v_e) ≤ |X|` from the Lloyd-polynomial certificate, and, for
  perfect codes, `r = e` with the Lloyd polynomial vanishing at the `z_k`
  for which `(aQ)_k ≠ 0`.
-/

namespace Delsarte.PolynomialTheory
open Polynomial Finset
noncomputable section

variable {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

namespace Presentation
variable (pres : Presentation A)

/-- The zeroth polynomial of a presentation is a nonzero constant. -/
theorem poly_zero_eq : pres.poly 0 = C ((pres.poly 0).coeff 0) :=
  eq_C_of_natDegree_eq_zero (by simpa using pres.degree 0)

/-- The constant value of the zeroth polynomial is nonzero. -/
theorem coeff_poly_zero_ne : (pres.poly 0).coeff 0 ≠ 0 := by
  intro h
  apply pres.nonzero 0
  rw [pres.poly_zero_eq, h, C_0]

/-- The zeroth column of a presented matrix is constant. -/
theorem col_zero (i : Fin (n + 1)) : A i 0 = (pres.poly 0).coeff 0 := by
  have h := pres.values i 0
  rw [pres.poly_zero_eq, eval_C] at h
  exact h.symm

/-- Every polynomial of degree at most `d ≤ n` is a combination of the
presentation polynomials `Φ_0, …, Φ_d` (the triangular basis property). -/
theorem exists_coeffs (d : ℕ) (hd : d ≤ n) (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    ∃ b : Fin (n + 1) → ℝ, (∀ k : Fin (n + 1), d < k.val → b k = 0) ∧
      p = ∑ k, C (b k) * pres.poly k := by
  induction d generalizing p with
  | zero =>
    refine ⟨Pi.single 0 (p.coeff 0 / (pres.poly 0).coeff 0), ?_, ?_⟩
    · intro k hk
      have hk0 : k ≠ 0 := by
        intro h
        simp [h] at hk
      simp [hk0]
    · have hp0 := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)
      have hne := pres.coeff_poly_zero_ne
      have hpoly := pres.poly_zero_eq
      set c0 := (pres.poly 0).coeff 0
      rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [hk]) (by simp)]
      rw [Pi.single_eq_same, hpoly, ← C_mul, div_mul_cancel₀ _ hne]
      exact hp0
  | succ d ih =>
    let k : Fin (n + 1) := ⟨d + 1, by omega⟩
    have hdeg : (pres.poly k).natDegree = d + 1 := pres.degree k
    have hlead : (pres.poly k).coeff (d + 1) ≠ 0 := by
      have := leadingCoeff_ne_zero.mpr (pres.nonzero k)
      rwa [leadingCoeff, hdeg] at this
    set c := p.coeff (d + 1) / (pres.poly k).coeff (d + 1)
    have hr : (p - C c * pres.poly k).natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_sub, coeff_C_mul]
      rcases Nat.lt_or_ge (d + 1) N with h | h
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h),
          coeff_eq_zero_of_natDegree_lt (hdeg ▸ h)]
        ring
      · have hN' : N = d + 1 := by
          have : d + 1 ≤ N := by exact_mod_cast hN
          omega
        subst hN'
        simp only [c]
        rw [div_mul_cancel₀ _ hlead, sub_self]
    obtain ⟨b, hb0, hb⟩ := ih (by omega) _ hr
    refine ⟨b + Pi.single k c, ?_, ?_⟩
    · intro j hj
      have hjk : j ≠ k := by
        intro h
        subst h
        simp [k] at hj
      simp [hb0 j (by omega), hjk]
    · simp only [Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib]
      rw [← hb, Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
      simp

end Presentation

/-- Original Theorem 5.5 in abstract form. Let `A` carry a polynomial presentation
on distinct nodes, let `B A = c I` with `c ≠ 0`, and let `w` be a positive weight
for which the columns of `A` are orthogonal to its zeroth column. If `a 0 ≠ 0` and
`a_1 = ⋯ = a_t = 0`, then the vector `aB` has at least `⌊t/2⌋` nonzero entries
outside the zeroth position. -/
theorem macWilliams_inequality (pres : Presentation A)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c : ℝ) (hc : c ≠ 0)
    (hBA : B * A = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
    (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i)
    (horth : ∀ k, k ≠ 0 → ∑ i, w i * A i 0 * A i k = 0)
    (a : Fin (n + 1) → ℝ) (ha0 : a 0 ≠ 0) (t : ℕ) (ht : t ≤ n)
    (hat : ∀ j : Fin (n + 1), 1 ≤ j.val → j.val ≤ t → a j = 0) :
    t / 2 ≤ #{i | i ≠ 0 ∧ LinearProgramming.transform B a i ≠ 0} := by
  classical
  set aB := LinearProgramming.transform B a with haB
  by_contra hlt
  push Not at hlt
  set Z : Finset (Fin (n + 1)) := {i | aB i ≠ 0}
  have hZcard : #Z ≤ t / 2 := by
    have hsub : Z ⊆ insert 0 (Finset.univ.filter fun i => i ≠ 0 ∧ aB i ≠ 0) := by
      intro i hi
      by_cases h : i = 0
      · simp [h]
      · simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [h, hi]
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  set γ : ℝ[X] := ∏ i ∈ Z, (X - C (pres.node i))
  have hγdeg : γ.natDegree = #Z := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hγ0 : γ ≠ 0 := (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _).ne_zero
  have hβdeg : (γ ^ 2).natDegree ≤ t := by
    rw [natDegree_pow, hγdeg]
    omega
  obtain ⟨b, hb0, hβ⟩ := pres.exists_coeffs t ht (γ ^ 2) hβdeg
  have heval (i : Fin (n + 1)) : (γ ^ 2).eval (pres.node i) = ∑ k, b k * A i k := by
    conv_lhs => rw [hβ]
    simp [eval_finsetSum, pres.values]
  have hγZ (i : Fin (n + 1)) (hi : i ∈ Z) : γ.eval (pres.node i) = 0 := by
    simp only [γ, eval_prod]
    exact Finset.prod_eq_zero hi (by simp)
  -- the pairing `Σ_i (aB)_i β(z_i)` vanishes
  have hzero : ∑ i, aB i * (γ ^ 2).eval (pres.node i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ Z
    · simp [eval_pow, hγZ i hi]
    · simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
  have hpair : ∑ i, aB i * (γ ^ 2).eval (pres.node i) = c * (b 0 * a 0) := by
    have hBA' (j k : Fin (n + 1)) : ∑ i, B j i * A i k = if j = k then c else 0 := by
      have := congrArg (fun M => M j k) hBA
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    calc
      ∑ i, aB i * (γ ^ 2).eval (pres.node i)
          = ∑ k, b k * ∑ j, a j * ∑ i, B j i * A i k := by
        simp only [heval, haB, LinearProgramming.transform, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ k, b k * (a k * c) := by
        simp [hBA', mul_ite]
      _ = c * (b 0 * a 0) := by
        rw [Finset.sum_eq_single 0]
        · ring
        · intro k _ hk
          have hk1 : 1 ≤ k.val := by
            rcases Nat.eq_zero_or_pos k.val with h | h
            · exact absurd (Fin.ext h) hk
            · exact h
          rcases Nat.lt_or_ge t k.val with h | h
          · simp [hb0 k h]
          · simp [hat k hk1 h]
        · simp
  have hb00 : b 0 = 0 := by
    have := hzero.symm.trans hpair
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h hc
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h ha0
  -- the weighted mean of `β` vanishes, so `γ` vanishes at every node
  set c0 := (pres.poly 0).coeff 0
  have hc0 : c0 ≠ 0 := pres.coeff_poly_zero_ne
  have hmean : ∑ i, w i * c0 * (γ ^ 2).eval (pres.node i) = 0 := by
    simp only [heval, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = 0
    · subst hk
      simp [hb00]
    · have := horth k hk
      simp only [pres.col_zero] at this
      calc
        ∑ i, w i * c0 * (b k * A i k) = b k * ∑ i, w i * c0 * A i k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by rw [this, mul_zero]
  have hall (i : Fin (n + 1)) : γ.eval (pres.node i) = 0 := by
    have hmean' : ∑ i, w i * (γ.eval (pres.node i)) ^ 2 = 0 := by
      have h2 : ∑ i, w i * c0 * (γ ^ 2).eval (pres.node i) =
          c0 * ∑ i, w i * (γ.eval (pres.node i)) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [eval_pow]
        ring
      rw [h2] at hmean
      rcases mul_eq_zero.mp hmean with h | h
      · exact absurd h hc0
      · exact h
    have hnn (j : Fin (n + 1)) (_ : j ∈ Finset.univ) :
        0 ≤ w j * (γ.eval (pres.node j)) ^ 2 :=
      mul_nonneg (hw j).le (sq_nonneg _)
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hmean' i (Finset.mem_univ _)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hw i).ne'
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  apply hγ0
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero γ pres.node_injective hall
  rw [hγdeg, Fintype.card_fin]
  omega

end
end Delsarte.PolynomialTheory

namespace Delsarte.AssociationScheme
open Finset Polynomial Delsarte.PolynomialTheory
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
variable {S : AssociationScheme X (Fin (n + 1))}

namespace CanonicalSpectralData
variable (D : S.CanonicalSpectralData)

/-- A P-polynomial structure: `P_k(i) = Φ_k(z_i)` with `deg Φ_k = k`. -/
abbrev PPolynomial := Presentation D.P

/-- A Q-polynomial structure: `Q_k(i) = Φ*_k(z*_i)` with `deg Φ*_k = k`. -/
abbrev QPolynomial := Presentation D.Q

/-- Original Theorem 5.1 (orthogonality): for a P-polynomial scheme,
`Σ_i μ_i Φ_k(z_i) Φ_j(z_i) = |X| v_k δ_{kj}`. -/
theorem PPolynomial.orthogonal (pres : D.PPolynomial) (k j : Fin (n + 1)) :
    ∑ i, D.multiplicity i * (pres.poly k).eval (pres.node i) *
        (pres.poly j).eval (pres.node i) =
      if k = j then (Fintype.card X : ℝ) * S.valency k else 0 := by
  have h := congrArg (fun M => M k j) D.orthogonality_P
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply,
    smul_eq_mul] at h
  simp only [pres.values]
  rw [show (∑ i, D.multiplicity i * D.P i k * D.P i j) =
      ∑ i, D.P i k * D.multiplicity i * D.P i j from
    Finset.sum_congr rfl fun i _ => by ring, h]

/-- Original Theorem 5.1 (norms and normalization): `Φ_k(0) = v_k > 0`, so with
`σ_k² = |X| v_k` one has `σ_0² = |X|` and `Φ_k(0) = σ_k² / σ_0²`. -/
theorem PPolynomial.eval_zero (pres : D.PPolynomial) (k : Fin (n + 1)) :
    (pres.poly k).eval 0 =
      ((Fintype.card X : ℝ) * S.valency k) / ((Fintype.card X : ℝ) * S.valency 0) ∧
      0 < (pres.poly k).eval 0 := by
  have h0 : (pres.poly k).eval 0 = S.valency k := by
    rw [← pres.node_zero, pres.values, D.P_principal]
  refine ⟨?_, ?_⟩
  · rw [h0, valency_zero, Nat.cast_one, mul_one, mul_div_cancel_left₀ _ S.card_ne_zero_real]
  · rw [h0]
    exact_mod_cast S.valency_pos k

/-- Original Theorem 5.1, dual form: for a Q-polynomial scheme,
`Σ_i v_i Φ*_k(z*_i) Φ*_j(z*_i) = |X| μ_k δ_{kj}`. -/
theorem QPolynomial.orthogonal (pres : D.QPolynomial) (k j : Fin (n + 1)) :
    ∑ i, (S.valency i : ℝ) * (pres.poly k).eval (pres.node i) *
        (pres.poly j).eval (pres.node i) =
      if k = j then (Fintype.card X : ℝ) * D.multiplicity k else 0 := by
  have h := congrArg (fun M => M k j) D.orthogonality_Q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply,
    smul_eq_mul] at h
  simp only [pres.values]
  rw [show (∑ i, (S.valency i : ℝ) * D.Q i k * D.Q i j) =
      ∑ i, D.Q i k * (S.valency i : ℝ) * D.Q i j from
    Finset.sum_congr rfl fun i _ => by ring, h]

/-- Original Theorem 5.1, dual normalization: `Φ*_k(0) = μ_k > 0`, i.e.
`Φ*_k(0) = σ*_k² / σ*_0²` with `σ*_k² = |X| μ_k`. -/
theorem QPolynomial.eval_zero (pres : D.QPolynomial) (k : Fin (n + 1)) :
    (pres.poly k).eval 0 =
      ((Fintype.card X : ℝ) * D.multiplicity k) /
        ((Fintype.card X : ℝ) * D.multiplicity 0) ∧
      0 < (pres.poly k).eval 0 := by
  have h0 : (pres.poly k).eval 0 = D.multiplicity k := by
    rw [← pres.node_zero, pres.values, D.Q_principal]
  refine ⟨?_, ?_⟩
  · rw [h0, multiplicity_zero, mul_one, mul_div_cancel_left₀ _ S.card_ne_zero_real]
  · rw [h0]
    exact D.multiplicity_pos k

/-- Original Theorem 5.5 (MacWilliams inequality) for a P-polynomial scheme:
if `a_0 ≠ 0` and `a_1 = ⋯ = a_t = 0`, then `aQ` has at least `⌊t/2⌋` nonzero
entries `(aQ)_k` with `k ≠ 0`, i.e. `s(aQ) ≥ ⌊t(a)/2⌋`. -/
theorem PPolynomial.macWilliams (pres : D.PPolynomial) (a : Fin (n + 1) → ℝ)
    (ha0 : a 0 ≠ 0) (t : ℕ) (ht : t ≤ n)
    (hat : ∀ j : Fin (n + 1), 1 ≤ j.val → j.val ≤ t → a j = 0) :
    t / 2 ≤ #{k | k ≠ 0 ∧ LinearProgramming.transform D.Q a k ≠ 0} := by
  refine macWilliams_inequality pres D.Q _ S.card_ne_zero_real D.Q_mul_P
    D.multiplicity D.multiplicity_pos ?_ a ha0 t ht hat
  intro k hk
  have h := congrArg (fun M => M 0 k) D.orthogonality_P
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply,
    smul_eq_mul] at h
  rw [show (∑ i, D.multiplicity i * D.P i 0 * D.P i k) =
      ∑ i, D.P i 0 * D.multiplicity i * D.P i k from
    Finset.sum_congr rfl fun i _ => by ring, h]
  simp [Ne.symm hk]

/-- Original Theorem 5.5, dual form for a Q-polynomial scheme: if `a_0 ≠ 0` and
`a_1 = ⋯ = a_t = 0`, then `s(aP) ≥ ⌊t(a)/2⌋`. -/
theorem QPolynomial.macWilliams (pres : D.QPolynomial) (a : Fin (n + 1) → ℝ)
    (ha0 : a 0 ≠ 0) (t : ℕ) (ht : t ≤ n)
    (hat : ∀ j : Fin (n + 1), 1 ≤ j.val → j.val ≤ t → a j = 0) :
    t / 2 ≤ #{k | k ≠ 0 ∧ LinearProgramming.transform D.P a k ≠ 0} := by
  refine macWilliams_inequality pres D.P _ S.card_ne_zero_real D.P_mul_Q
    (fun i => (S.valency i : ℝ)) (fun i => by exact_mod_cast S.valency_pos i) ?_
    a ha0 t ht hat
  intro k hk
  have h := congrArg (fun M => M 0 k) D.orthogonality_Q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply,
    smul_eq_mul] at h
  rw [show (∑ i, (S.valency i : ℝ) * D.Q i 0 * D.Q i k) =
      ∑ i, D.Q i 0 * (S.valency i : ℝ) * D.Q i k from
    Finset.sum_congr rfl fun i _ => by ring, h]
  simp [Ne.symm hk]

/-- The entries of original (2.21): `Σ_k μ_k P_j(k) P_i(k) = |X| v_j δ_{ji}`. -/
theorem sum_multiplicity_mul_P_mul_P (j i : Fin (n + 1)) :
    ∑ k, D.multiplicity k * D.P k j * D.P k i =
      if j = i then (Fintype.card X : ℝ) * S.valency j else 0 := by
  have h := congrArg (fun M => M j i) D.orthogonality_P
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply,
    smul_eq_mul] at h
  rw [show (∑ k, D.multiplicity k * D.P k j * D.P k i) =
      ∑ k, D.P k j * D.multiplicity k * D.P k i from
    Finset.sum_congr rfl fun k _ => by ring, h]

/-- The indices `0, 1, …, e`. -/
abbrev ball (e : ℕ) : Finset (Fin (n + 1)) := univ.filter fun k => k.val ≤ e

/-- The Lloyd polynomial `Ψ_e = Φ_0 + Φ_1 + ⋯ + Φ_e` (original (5.19)). -/
def lloyd (pres : D.PPolynomial) (e : ℕ) : ℝ[X] := ∑ k ∈ ball e, pres.poly k

theorem lloyd_eval (pres : D.PPolynomial) (e : ℕ) (k : Fin (n + 1)) :
    (D.lloyd pres e).eval (pres.node k) = ∑ j ∈ ball e, D.P k j := by
  simp [lloyd, eval_finsetSum, pres.values]

theorem lloyd_natDegree_le (pres : D.PPolynomial) (e : ℕ) :
    (D.lloyd pres e).natDegree ≤ e := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  rw [pres.degree k]
  simpa using hk

/-- The sphere volume `v_0 + ⋯ + v_e` is positive. -/
theorem sum_ball_valency_pos (e : ℕ) : 0 < ∑ k ∈ ball (n := n) e, (S.valency k : ℝ) :=
  Finset.sum_pos (fun k _ => by exact_mod_cast S.valency_pos k) ⟨0, by simp⟩

/-- The Lloyd certificate of original (5.20): `α_k = (Ψ_e(z_k) / v'_e)²`. -/
def lloydCertificate (pres : D.PPolynomial) (e : ℕ) (k : Fin (n + 1)) : ℝ :=
  ((D.lloyd pres e).eval (pres.node k) / ∑ j ∈ ball (n := n) e, (S.valency j : ℝ)) ^ 2

theorem lloydCertificate_zero (pres : D.PPolynomial) (e : ℕ) :
    D.lloydCertificate pres e 0 = 1 := by
  have hV := (sum_ball_valency_pos (S := S) e).ne'
  simp only [lloydCertificate, lloyd_eval, D.P_principal]
  rw [div_self hV, one_pow]

theorem lloydCertificate_nonneg (pres : D.PPolynomial) (e : ℕ) (k : Fin (n + 1)) :
    0 ≤ D.lloydCertificate pres e k := sq_nonneg _

/-- Original (5.21): `v_i (α Qᵀ)_i = v'_e⁻² Σ_k μ_k Ψ_e(z_k)² Φ_i(z_k)`. -/
theorem valency_mul_dualValue_lloyd (pres : D.PPolynomial) (e : ℕ) (i : Fin (n + 1)) :
    (S.valency i : ℝ) * LinearProgramming.dualValue D.Q (D.lloydCertificate pres e) i =
      (∑ k, D.multiplicity k * ((D.lloyd pres e).eval (pres.node k)) ^ 2 * D.P k i) /
        (∑ j ∈ ball (n := n) e, (S.valency j : ℝ)) ^ 2 := by
  simp only [LinearProgramming.dualValue, lloydCertificate, Finset.mul_sum,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [div_pow]
  have := D.multiplicity_mul_P i k
  linear_combination (-((D.lloyd pres e).eval (pres.node k)) ^ 2 /
    (∑ j ∈ ball (n := n) e, (S.valency j : ℝ)) ^ 2) * this

/-- The Lloyd certificate vanishes beyond the minimum distance: `(α Qᵀ)_i = 0`
for `i > 2e`, because `Ψ_e²` has degree at most `2e`. -/
theorem dualValue_lloyd_eq_zero (pres : D.PPolynomial) (e : ℕ) (he : 2 * e ≤ n)
    (i : Fin (n + 1)) (hi : 2 * e < i.val) :
    LinearProgramming.dualValue D.Q (D.lloydCertificate pres e) i = 0 := by
  have hv : (S.valency i : ℝ) ≠ 0 := by exact_mod_cast (S.valency_pos i).ne'
  have hdeg : ((D.lloyd pres e) ^ 2).natDegree ≤ 2 * e := by
    calc ((D.lloyd pres e) ^ 2).natDegree ≤ 2 * (D.lloyd pres e).natDegree :=
          natDegree_pow_le
      _ ≤ 2 * e := by have := D.lloyd_natDegree_le pres e; omega
  obtain ⟨b, hb0, hb⟩ := pres.exists_coeffs (2 * e) he _ hdeg
  have hval (k : Fin (n + 1)) :
      ((D.lloyd pres e).eval (pres.node k)) ^ 2 = ∑ j, b j * D.P k j := by
    rw [← eval_pow, hb]
    simp [eval_finsetSum, pres.values]
  have hsum : ∑ k, D.multiplicity k * ((D.lloyd pres e).eval (pres.node k)) ^ 2 *
      D.P k i = 0 := by
    simp only [hval, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      ∑ j, ∑ k, D.multiplicity k * (b j * D.P k j) * D.P k i
          = ∑ j, b j * ∑ k, D.multiplicity k * D.P k j * D.P k i := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [D.sum_multiplicity_mul_P_mul_P]
        split_ifs with hji
        · subst hji
          rw [hb0 j hi, zero_mul]
        · rw [mul_zero]
  have h := D.valency_mul_dualValue_lloyd pres e i
  rw [hsum, zero_div] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h hv
  · exact h

/-- The value of the Lloyd certificate: `(α Qᵀ)_0 = |X| / (v_0 + ⋯ + v_e)`. -/
theorem dualValue_lloyd_zero (pres : D.PPolynomial) (e : ℕ) :
    LinearProgramming.dualValue D.Q (D.lloydCertificate pres e) 0 =
      (Fintype.card X : ℝ) / ∑ j ∈ ball (n := n) e, (S.valency j : ℝ) := by
  have hV := (sum_ball_valency_pos (S := S) e).ne'
  have h := D.valency_mul_dualValue_lloyd pres e 0
  rw [valency_zero, Nat.cast_one, one_mul] at h
  rw [h]
  have hnum : ∑ k, D.multiplicity k * ((D.lloyd pres e).eval (pres.node k)) ^ 2 *
      D.P k 0 = (Fintype.card X : ℝ) * ∑ j ∈ ball (n := n) e, (S.valency j : ℝ) := by
    simp only [lloyd_eval, D.P_zero, mul_one, sq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_comm]
    have hrow (l : Fin (n + 1)) : ∑ k, D.multiplicity k * D.P k j * D.P k l =
        if j = l then (Fintype.card X : ℝ) * S.valency j else 0 :=
      D.sum_multiplicity_mul_P_mul_P j l
    calc
      _ = ∑ l ∈ ball e, ∑ k, D.multiplicity k * D.P k j * D.P k l := by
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

/-- Minimum distance greater than `2e`: distinct codewords are never in relation
`1, …, 2e`. -/
def MinDistGt (Y : Finset X) (m : ℕ) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → m < (S.relation x y).val

theorem isClique_of_minDistGt (Y : Finset X) (m : ℕ) (hY : MinDistGt (S := S) Y m) :
    S.IsClique Y (univ.filter fun i : Fin (n + 1) => i = 0 ∨ m < i.val) := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hY x hx y hy hxy]

theorem innerDistribution_eq_zero_of_minDistGt (Y : Finset X) (m : ℕ)
    (hY : MinDistGt (S := S) Y m) (j : Fin (n + 1)) (hj1 : 1 ≤ j.val) (hjm : j.val ≤ m) :
    S.innerDistribution Y j = 0 := by
  apply S.innerDistribution_eq_zero_of_not_mem Y _ (isClique_of_minDistGt Y m hY)
  have hj0 : j ≠ 0 := fun h => by simp [h] at hj1
  simp [hj0]
  omega

/-- **Original Theorem 5.7(i)** for P-polynomial schemes (the Hamming bound):
a code with minimum distance greater than `2e` satisfies
`|Y| (v_0 + v_1 + ⋯ + v_e) ≤ |X|`. The proof is the linear-programming
argument of the thesis with the Lloyd certificate. -/
theorem hamming_bound (pres : D.PPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (e : ℕ) (he : 2 * e ≤ n) (hY : MinDistGt (S := S) Y (2 * e)) :
    (Y.card : ℝ) * ∑ k ∈ ball (n := n) e, (S.valency k : ℝ) ≤ Fintype.card X := by
  have hV := sum_ball_valency_pos (S := S) e
  have h := S.clique_bound D.toSpectralData Y _ hne (isClique_of_minDistGt Y _ hY)
    (D.lloydCertificate pres e) (fun i => D.Q_zero i) (D.lloydCertificate_zero pres e)
    (D.lloydCertificate_nonneg pres e) ?_
  · rw [D.dualValue_lloyd_zero pres e, le_div_iff₀ hV] at h
    exact h
  · intro i hi hi0
    have : 2 * e < i.val := by simpa [hi0] using hi
    exact (D.dualValue_lloyd_eq_zero pres e he i this).le

/-- **Original Theorem 5.7(ii)** for P-polynomial schemes (generalized Lloyd
theorem): if a code with minimum distance greater than `2e` attains the Hamming
bound, then the Lloyd polynomial `Ψ_e` vanishes at every `z_k` (`k ≠ 0`) with
`(aQ)_k ≠ 0`, and the external distance `r = #{k ≠ 0 | (aQ)_k ≠ 0}` equals `e`. -/
theorem lloyd_perfect (pres : D.PPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (e : ℕ) (he : 2 * e ≤ n) (hY : MinDistGt (S := S) Y (2 * e))
    (hperf : (Y.card : ℝ) * ∑ k ∈ ball (n := n) e, (S.valency k : ℝ) =
      Fintype.card X) :
    (∀ k, k ≠ 0 → LinearProgramming.transform D.Q (S.innerDistribution Y) k ≠ 0 →
        (D.lloyd pres e).eval (pres.node k) = 0) ∧
      #{k | k ≠ 0 ∧ LinearProgramming.transform D.Q (S.innerDistribution Y) k ≠ 0} = e := by
  classical
  set a := S.innerDistribution Y
  have hV := sum_ball_valency_pos (S := S) e
  have hopt : ∑ u, a u = LinearProgramming.dualValue D.Q (D.lloydCertificate pres e) 0 := by
    rw [S.sum_innerDistribution Y hne, D.dualValue_lloyd_zero pres e, eq_div_iff hV.ne',
      hperf]
  have hslack := LinearProgramming.slackness_of_optimal D.Q (fun u => D.Q_zero u) a
    (D.lloydCertificate pres e) (S.innerDistribution_zero Y hne)
    (D.lloydCertificate_zero pres e) (D.lloydCertificate_nonneg pres e)
    (fun k => S.innerDistribution_transform_nonneg D.toSpectralData Y k) ?_ hopt
  · have hroot (k : Fin (n + 1)) (hk : k ≠ 0)
        (hT : LinearProgramming.transform D.Q a k ≠ 0) :
        (D.lloyd pres e).eval (pres.node k) = 0 := by
      have h1 := hslack.1 k hk
      rcases mul_eq_zero.mp h1 with h | h
      · simp only [lloydCertificate] at h
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        rcases div_eq_zero_iff.mp this with h' | h'
        · exact h'
        · exact absurd h' hV.ne'
      · exact absurd h hT
    refine ⟨hroot, le_antisymm ?_ ?_⟩
    · -- at most `e` roots
      by_contra hlt
      push Not at hlt
      set T : Finset (Fin (n + 1)) :=
        {k | k ≠ 0 ∧ LinearProgramming.transform D.Q a k ≠ 0}
      have hzero : D.lloyd pres e = 0 := by
        apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (D.lloyd pres e)
          (f := fun t : T => pres.node t.1)
          (fun s t hst => Subtype.ext (pres.node_injective hst))
        · intro t
          have ht := t.2
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact hroot t.1 ht.1 ht.2
        · rw [Fintype.card_coe]
          exact lt_of_le_of_lt (D.lloyd_natDegree_le pres e) hlt
      have h0 := D.lloyd_eval pres e 0
      rw [hzero, eval_zero] at h0
      simp only [D.P_principal] at h0
      exact hV.ne' h0.symm
    · have h := PPolynomial.macWilliams D pres a
        (by rw [show a 0 = 1 from S.innerDistribution_zero Y hne]; exact one_ne_zero)
        (2 * e) he
        (fun j hj1 hj => innerDistribution_eq_zero_of_minDistGt Y _ hY j hj1 hj)
      simpa using h
  · intro u hu
    by_cases hu' : 2 * e < u.val
    · rw [D.dualValue_lloyd_eq_zero pres e he u hu', mul_zero]
    · have hu1 : 1 ≤ u.val := by
        rcases Nat.eq_zero_or_pos u.val with h | h
        · exact absurd (Fin.ext h) hu
        · exact h
      rw [show a u = 0 from innerDistribution_eq_zero_of_minDistGt Y _ hY u hu1 (by omega),
        zero_mul]

end CanonicalSpectralData
end
end Delsarte.AssociationScheme
