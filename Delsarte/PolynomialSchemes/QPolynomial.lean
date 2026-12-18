module
public import Delsarte.PolynomialSchemes.Metric

@[expose] public section

/-!
# The Krein characterization of Q-polynomial schemes

Original Theorem 5.16: a symmetric association scheme is Q-polynomial if and only
if its Krein parameters satisfy `q_{i,j}^{(i+j)} ≠ 0` (when `i + j ≤ n`) and
`q_{i,j}^{(k)} ≠ 0 ⇒ |i - j| ≤ k ≤ i + j`.

The thesis omits the proof as "quite similar" to that of Theorem 5.6. Here it is
in full. The Krein parameters are the structure constants of the entrywise
product of the columns of `Q` (original (2.26)), playing the part of the
intersection numbers. The scaled parameters `μ_k q_{i,j}^{(k)}` are symmetric in
`i, j, k`, which yields the lower bound `|i - j| ≤ k`.
-/

namespace Delsarte.AssociationScheme
open Finset Polynomial Delsarte.PolynomialTheory
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
variable {S : AssociationScheme X (Fin (n + 1))}

namespace CanonicalSpectralData
variable (D : S.CanonicalSpectralData)

/-- The Krein conditions of original Theorem 5.16. -/
structure KreinConditions : Prop where
  /-- `q_{i,j}^{(i+j)} ≠ 0`. -/
  top : ∀ i j k : Fin (n + 1), k.val = i.val + j.val → D.krein i j k ≠ 0
  /-- `q_{i,j}^{(k)} ≠ 0` implies `|i - j| ≤ k ≤ i + j`. -/
  range : ∀ i j k : Fin (n + 1), D.krein i j k ≠ 0 →
    i.val ≤ j.val + k.val ∧ j.val ≤ i.val + k.val ∧ k.val ≤ i.val + j.val

/-- `μ_k q_{i,j}^{(k)} = |X|⁻¹ Σ_u v_u Q_i(u) Q_j(u) Q_k(u)`, symmetric in `i, j, k`. -/
theorem multiplicity_mul_krein (i j k : Fin (n + 1)) :
    D.multiplicity k * D.krein i j k =
      (Fintype.card X : ℝ)⁻¹ * ∑ u, (S.valency u : ℝ) * D.Q u i * D.Q u j * D.Q u k := by
  simp only [krein, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have := D.multiplicity_mul_P u k
  linear_combination ((Fintype.card X : ℝ)⁻¹ * D.Q u i * D.Q u j) * this

theorem krein_ne_zero_rotate (i j k : Fin (n + 1)) (h : D.krein i j k ≠ 0) :
    D.krein k j i ≠ 0 := by
  have h1 := D.multiplicity_mul_krein i j k
  have h2 := D.multiplicity_mul_krein k j i
  intro h0
  rw [h0, mul_zero] at h2
  have hsum : (Fintype.card X : ℝ)⁻¹ *
      ∑ u, (S.valency u : ℝ) * D.Q u i * D.Q u j * D.Q u k = 0 := by
    calc _ = (Fintype.card X : ℝ)⁻¹ *
          ∑ u, (S.valency u : ℝ) * D.Q u k * D.Q u j * D.Q u i := by
          congr 1
          apply Finset.sum_congr rfl
          intro u _
          ring
      _ = 0 := h2.symm
  rw [hsum] at h1
  rcases mul_eq_zero.mp h1 with h' | h'
  · exact (D.multiplicity_pos k).ne' h'
  · exact h h'

/-- The columns of `Q` are linearly independent functions of the relation index. -/
theorem eq_zero_of_sum_mul_Q (d : Fin (n + 1) → ℝ) (h : ∀ u, ∑ m, d m * D.Q u m = 0)
    (m : Fin (n + 1)) : d m = 0 := by
  have hPQ (j : Fin (n + 1)) : ∑ u, D.P j u * (∑ m, d m * D.Q u m) =
      (Fintype.card X : ℝ) * d j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrow (l : Fin (n + 1)) : ∑ u, D.P j u * D.Q u l =
        if j = l then (Fintype.card X : ℝ) else 0 := by
      have := congrFun (congrFun D.P_mul_Q j) l
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    calc
      ∑ l, ∑ u, D.P j u * (d l * D.Q u l) = ∑ l, d l * ∑ u, D.P j u * D.Q u l := by
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ = _ := by
        simp only [hrow, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring
  have := hPQ m
  simp only [h, mul_zero, Finset.sum_const_zero] at this
  rcases mul_eq_zero.mp this.symm with h' | h'
  · exact absurd h' S.card_ne_zero_real
  · exact h'

/-- **Original Theorem 5.16, first half.** The Krein parameters of a Q-polynomial
scheme satisfy the Krein conditions. -/
theorem QPolynomial.kreinConditions (pres : D.QPolynomial) : D.KreinConditions := by
  -- the upper bound and the top coefficient, from the expansion of `Φ_i Φ_j`
  have hupper : ∀ i j : Fin (n + 1), ∀ hij : i.val + j.val ≤ n,
      (∀ m : Fin (n + 1), i.val + j.val < m.val → D.krein i j m = 0) ∧
        D.krein i j ⟨i.val + j.val, by omega⟩ ≠ 0 := by
    intro i j hij
    set L : ℝ[X] := pres.poly i * pres.poly j
    have hLdeg : L.natDegree = i.val + j.val := by
      simp only [L]
      rw [natDegree_mul (pres.nonzero i) (pres.nonzero j), pres.degree, pres.degree]
    obtain ⟨c, hc0, hc⟩ := pres.exists_coeffs (i.val + j.val) hij L hLdeg.le
    have hcoef (m : Fin (n + 1)) : D.krein i j m = c m := by
      have := D.eq_zero_of_sum_mul_Q (fun m => D.krein i j m - c m) ?_ m
      · linarith
      · intro u
        have h1 := D.Q_mul_Q u i j
        have h2 : L.eval (pres.node u) = ∑ m, c m * D.Q u m := by
          rw [hc]
          simp [eval_finsetSum, pres.values]
        have h3 : L.eval (pres.node u) = D.Q u i * D.Q u j := by
          simp only [L, eval_mul, pres.values]
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← h1, ← h2, h3, sub_self]
    refine ⟨fun m hm => by rw [hcoef, hc0 m hm], fun h => ?_⟩
    have hck : c ⟨i.val + j.val, by omega⟩ = 0 := by rw [← hcoef]; exact h
    rcases Nat.eq_zero_or_pos (i.val + j.val) with h0 | hpos
    · -- `Φ_0 Φ_0` is a nonzero constant
      have hL0 : L ≠ 0 := mul_ne_zero (pres.nonzero i) (pres.nonzero j)
      apply hL0
      rw [hc]
      apply Finset.sum_eq_zero
      intro m _
      rcases Nat.eq_zero_or_pos m.val with hm | hm
      · have : m = ⟨i.val + j.val, by omega⟩ := Fin.ext (by simp only; omega)
        rw [this, hck, C_0, zero_mul]
      · rw [hc0 m (by omega), C_0, zero_mul]
    · have hle : L.natDegree ≤ i.val + j.val - 1 := by
        rw [hc]
        apply natDegree_sum_le_of_forall_le
        intro m _
        by_cases hm : m.val ≤ i.val + j.val - 1
        · exact (natDegree_C_mul_le _ _).trans (by rw [pres.degree]; exact hm)
        · have hcm : c m = 0 := by
            rcases Nat.lt_or_ge (i.val + j.val) m.val with h' | h'
            · exact hc0 m h'
            · have : m = ⟨i.val + j.val, by omega⟩ := Fin.ext (by simp only; omega)
              rw [this, hck]
          simp [hcm]
      omega
  have hle (i j k : Fin (n + 1)) (h : D.krein i j k ≠ 0) : k.val ≤ i.val + j.val := by
    by_contra hlt
    push Not at hlt
    exact h ((hupper i j (by have := k.isLt; omega)).1 k hlt)
  refine ⟨fun i j k hk => ?_, fun i j k h => ⟨?_, ?_, hle i j k h⟩⟩
  · have := (hupper i j (by have := k.isLt; omega)).2
    have hk' : (⟨i.val + j.val, by have := k.isLt; omega⟩ : Fin (n + 1)) = k :=
      Fin.ext hk.symm
    rwa [hk'] at this
  · have h' := D.krein_ne_zero_rotate i j k h
    have := hle k j i h'
    omega
  · have h' := D.krein_ne_zero_rotate j i k (by rwa [D.krein_comm])
    have := hle k i j h'
    omega

/-- Under the Krein conditions each `Q_k(u)` is a polynomial of degree exactly `k` in
`Q_1(u)`. -/
theorem KreinConditions.exists_poly (hK : D.KreinConditions) (k : ℕ) (hk : k ≤ n) :
    ∃ φ : ℝ[X], φ ≠ 0 ∧ φ.natDegree = k ∧
      ∀ u, φ.eval (D.Q u (oneIdx n)) = D.Q u ⟨k, by omega⟩ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · refine ⟨1, one_ne_zero, natDegree_one, fun u => ?_⟩
    rw [eval_one]
    exact (D.Q_zero u).symm
  · have hih : ∀ m, m < k + 1 → ∃ φ : ℝ[X], φ ≠ 0 ∧ φ.natDegree = m ∧
        ∀ u, (m ≤ n → φ.eval (D.Q u (oneIdx n)) = D.Q u ⟨min m n, by omega⟩) := by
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
    set p : Fin (n + 1) → ℝ := fun m => D.krein (oneIdx n) K m
    have hp1 : p K1 ≠ 0 := hK.top (oneIdx n) K K1 (by simp [K1, K, hone]; omega)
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
    · have hrel := D.Q_mul_Q u (oneIdx n) K
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun m : Fin (n + 1) => m.val ≤ k)]
        at hrel
      have hhigh : ∑ m ∈ univ.filter (fun m : Fin (n + 1) => ¬ m.val ≤ k),
          D.krein (oneIdx n) K m * D.Q u m = p K1 * D.Q u K1 := by
        rw [Finset.sum_eq_single K1]
        · intro m hm hmK
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have hgt : k + 1 < m.val := by
            have : m.val ≠ k + 1 := fun h => hmK (Fin.ext h)
            omega
          have hz : D.krein (oneIdx n) K m = 0 := by
            by_contra hne
            have := (hK.range _ _ _ hne).2.2
            simp only [hone, K] at this
            omega
          rw [hz, zero_mul]
        · intro h
          simp [K1] at h
      rw [hhigh] at hrel
      have hlowval : ∑ m ∈ low, D.krein (oneIdx n) K m * D.Q u m =
          (∑ m ∈ low, C (p m) * φ m.val).eval (D.Q u (oneIdx n)) := by
        rw [eval_finsetSum]
        apply Finset.sum_congr rfl
        intro m hm
        simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rw [eval_mul, eval_C, hφe m.val (by omega) u (by omega)]
        congr 2
        apply Fin.ext
        simp only
        omega
      have hk' : (φ k).eval (D.Q u (oneIdx n)) = D.Q u K := by
        rw [hφe k (by omega) u (by omega)]
        congr 2
        omega
      simp only [ψ, eval_mul, eval_C, eval_sub, eval_X]
      rw [hk', ← hlowval]
      have : D.Q u K1 = (D.Q u (oneIdx n) * D.Q u K -
          ∑ m ∈ low, D.krein (oneIdx n) K m * D.Q u m) / p K1 := by
        rw [eq_div_iff hp1]
        linarith
      rw [this]
      field_simp

/-- **Original Theorem 5.16, second half.** Under the Krein conditions the scheme
is Q-polynomial, with respect to the nodes `z_u = μ_1 - Q_1(u)`. -/
theorem KreinConditions.nonempty_qPolynomial (hK : D.KreinConditions) :
    Nonempty D.QPolynomial := by
  classical
  choose φ hφ0 hφd hφe using hK.exists_poly D
  set m1 : ℝ := D.multiplicity (oneIdx n)
  have hq : (C m1 - Polynomial.X : ℝ[X]).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by simp), natDegree_X]
  have hnode (u : Fin (n + 1)) (k : Fin (n + 1)) :
      ((φ k.val k.is_le).comp (C m1 - Polynomial.X)).eval (m1 - D.Q u (oneIdx n)) =
        D.Q u k := by
    rw [eval_comp, eval_sub, eval_C, eval_X, sub_sub_cancel, hφe]
  refine ⟨{
    node := fun u => m1 - D.Q u (oneIdx n)
    node_zero := by simp [m1, D.Q_principal]
    node_nonneg := fun u => by
      have := D.abs_Q_le u (oneIdx n)
      simp only [m1]
      linarith [le_abs_self (D.Q u (oneIdx n))]
    node_injective := ?_
    poly := fun k => (φ k.val k.is_le).comp (C m1 - Polynomial.X)
    nonzero := ?_
    degree := ?_
    values := fun u k => hnode u k }⟩
  · intro i j hij
    have hrow (k : Fin (n + 1)) : D.Q i k = D.Q j k := by
      simp only at hij
      rw [← hnode i k, ← hnode j k, hij]
    by_contra hne
    have h := congrFun (congrFun D.Q_mul_P j) i
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
    have h' := congrFun (congrFun D.Q_mul_P i) i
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

/-- **Original Theorem 5.16.** A symmetric association scheme is Q-polynomial if
and only if its Krein parameters satisfy the Krein conditions. -/
theorem nonempty_qPolynomial_iff : Nonempty D.QPolynomial ↔ D.KreinConditions :=
  ⟨fun ⟨pres⟩ => QPolynomial.kreinConditions D pres,
    fun hK => hK.nonempty_qPolynomial D⟩

end CanonicalSpectralData
end
end Delsarte.AssociationScheme
