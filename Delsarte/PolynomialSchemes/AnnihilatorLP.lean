module
public import Delsarte.PolynomialSchemes.MinimalPolynomial
public import Delsarte.PolynomialSchemes.Designs
public import Delsarte.PolynomialSchemes.QPolynomial

@[expose] public section

/-!
# The annihilator polynomial and the linear program (original Theorem 5.23(ii), (iii))

The dual of `MinimalPolynomial.lean`. Let `Y` have degree `s`, with `M` the set of
the `s` classes occurring in `Y`. The annihilator polynomial
`α(z) = |Y| ∏_{i ∈ M} (1 - z / z_i)` (`exists_annihilator`) has components `α_k` in the
basis `Φ_k` of a Q-polynomial scheme. The inner distribution `a` is a program of the
clique problem `(Q, {0} ∪ M)` with value `|Y|`, and `α / α_0` is a dual program
when `α ≥ 0`. Weak duality gives `α_0 ≤ 1` (`annihilator_lp`), complementary
slackness gives `α_0 = 1 ↔ t ≥ s` (`annihilator_eq_one_iff`), and Lemma 3.6 with
the Krein conditions shows `α_{t+1-s} ≠ 1` (`annihilator_coeff_ne_one`).
-/

namespace Delsarte.AssociationScheme
open Finset Polynomial Delsarte.PolynomialTheory Delsarte.LinearProgramming
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
variable {S : AssociationScheme X (Fin (n + 1))}

namespace CanonicalSpectralData
variable (D : S.CanonicalSpectralData)

/-- The annihilator polynomial `α(z) = |Y| ∏_{i ∈ M} (1 - z / z_i)` (original (5.41)),
in components: `α_k = 0` beyond the degree `s = |M|`, `α(z_i) = 0` for `i ∈ M` and
`α(z_0) = |Y|`. -/
theorem exists_annihilator (pres : D.QPolynomial) (Y : Finset X) :
    ∃ α : Fin (n + 1) → ℝ,
      (∀ k : Fin (n + 1), #(degreeSet (S := S) Y) < k.val → α k = 0) ∧
      (∀ i ∈ degreeSet (S := S) Y, dualValue D.Q α i = 0) ∧
      dualValue D.Q α 0 = Y.card := by
  classical
  set M := degreeSet (S := S) Y
  have hr : #M ≤ n := by
    have h : M ⊆ univ.erase 0 := fun k hk => by
      simp only [M, degreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [hk.1]
    have := Finset.card_le_card h
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel] at this
  set γ : ℝ[X] := ∏ i ∈ M, (Polynomial.X - C (pres.node i))
  have hγdeg : γ.natDegree = #M := by
    simp only [γ]
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  obtain ⟨c, hc0, hc⟩ := pres.exists_coeffs #M hr γ hγdeg.le
  have hval : ∀ u, ∑ k, c k * D.Q u k = γ.eval (pres.node u) := fun u => by
    rw [hc]
    simp [eval_finsetSum, pres.values]
  have hprod : ∏ i ∈ M, (0 - pres.node i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    simp only [M, degreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have : pres.node i ≠ pres.node 0 := fun h => hi.1 (pres.node_injective h)
    rw [pres.node_zero] at this
    simpa using this
  set κ : ℝ := (Y.card : ℝ) / ∏ i ∈ M, (0 - pres.node i)
  have hdv : ∀ u, dualValue D.Q (fun k => κ * c k) u = κ * γ.eval (pres.node u) := by
    intro u
    rw [← hval, Finset.mul_sum]
    unfold dualValue
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨fun k => κ * c k, fun k hk => by simp [hc0 k hk], fun u hu => ?_, ?_⟩
  · rw [hdv]
    simp only [γ, eval_prod, eval_sub, eval_X, eval_C]
    rw [Finset.prod_eq_zero hu (sub_self _), mul_zero]
  · rw [hdv]
    simp only [γ, eval_prod, eval_sub, eval_X, eval_C, pres.node_zero, κ]
    field_simp

/-- The inner distribution is a program of the clique problem `(Q, {0} ∪ M)`. -/
theorem innerDistribution_isProgram_degree (Y : Finset X) (hne : Y.Nonempty) :
    IsProgram D.Q (insert 0 (degreeSet (S := S) Y)) (S.innerDistribution Y) ∧
      ∑ i, S.innerDistribution Y i = Y.card := by
  refine ⟨⟨S.innerDistribution_zero Y hne, S.innerDistribution_nonneg Y, fun i hi => ?_,
    fun j => S.innerDistribution_transform_nonneg D.toSpectralData Y j⟩,
    S.sum_innerDistribution Y hne⟩
  by_contra h
  apply hi
  rw [Finset.mem_insert]
  by_cases h0 : i = 0
  · exact Or.inl h0
  · right
    simp only [degreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h0, h⟩

/-- **Original Theorem 5.23(ii).** Let `α` be the annihilator polynomial of `Y`. If
`α_0 > 0` and `α ≥ 0`, then `α_0 ≤ 1`. If moreover `α_0 = 1`, then `α_k ≤ 1` for all
`k`, and `Y` attains the linear-programming bound for `M`-cliques: every program of
`(Q, {0} ∪ M)` has value at most `|Y|`. -/
theorem annihilator_lp (Y : Finset X) (hne : Y.Nonempty) (α : Fin (n + 1) → ℝ)
    (hα0 : 0 < α 0) (hα : ∀ k, 0 ≤ α k)
    (hM : ∀ i ∈ degreeSet (S := S) Y, dualValue D.Q α i = 0)
    (h0 : dualValue D.Q α 0 = Y.card) :
    α 0 ≤ 1 ∧ (α 0 = 1 → (∀ k, α k ≤ 1) ∧
      ∀ b', IsProgram D.Q (insert 0 (degreeSet (S := S) Y)) b' → ∑ j, b' j ≤ Y.card) := by
  classical
  set M := degreeSet (S := S) Y
  obtain ⟨hb, hval⟩ := D.innerDistribution_isProgram_degree Y hne
  have hYc : (0 : ℝ) < Y.card := by exact_mod_cast hne.card_pos
  set α' : Fin (n + 1) → ℝ := fun k => α k / α 0
  have hα'0 : α' 0 = 1 := div_self hα0.ne'
  have hα' : ∀ k, 0 ≤ α' k := fun k => div_nonneg (hα k) hα0.le
  have hdv' : ∀ u, dualValue D.Q α' u = dualValue D.Q α u / α 0 := fun u =>
    dualValue_div D.Q α (α 0) u
  have hdual : ∀ b' : Fin (n + 1) → ℝ, IsProgram D.Q (insert 0 M) b' →
      ∀ u, u ≠ 0 → b' u * dualValue D.Q α' u ≤ 0 := by
    intro b' hb' u hu
    by_cases huM : u ∈ M
    · rw [hdv', hM u huM, zero_div, mul_zero]
    · rw [hb'.supported u (fun h => (Finset.mem_insert.mp h).elim hu huM), zero_mul]
  have hweak : ∀ b' : Fin (n + 1) → ℝ, IsProgram D.Q (insert 0 M) b' →
      ∑ j, b' j ≤ (Y.card : ℝ) / α 0 := by
    intro b' hb'
    have := weak_duality D.Q b' α' D.Q_zero hb'.atZero hα'0 hα' hb'.transformed
      (hdual b' hb')
    rwa [hdv', h0] at this
  have hle := hweak _ hb
  rw [hval, le_div_iff₀ hα0] at hle
  have hb1 : α 0 ≤ 1 := by nlinarith
  refine ⟨hb1, fun h1 => ⟨fun k => ?_, fun b' hb' => ?_⟩⟩
  · have hαeq : α' = α := by
      ext k
      simp [α', h1]
    have hopt : ∑ u, S.innerDistribution Y u = dualValue D.Q α 0 := by rw [hval, h0]
    rw [← hαeq] at hopt ⊢
    exact (D.dual_coeff_le_one_Q k _ α' hb.atZero hb.nonnegative hb.transformed hα'0 hα'
      (hdual _ hb) hopt).1
  · have := hweak b' hb'
    rwa [h1, div_one] at this

/-- **Original Theorem 5.23(iii), first part.** If `α_0, …, α_s > 0` (and `α_k = 0`
beyond `s`), then `α_0 = 1` if and only if `(aQ)_1 = ⋯ = (aQ)_s = 0`, that is, the
maximum strength satisfies `t ≥ s`. -/
theorem annihilator_eq_one_iff (Y : Finset X) (hne : Y.Nonempty) (α : Fin (n + 1) → ℝ)
    (hpos : ∀ k : Fin (n + 1), k.val ≤ #(degreeSet (S := S) Y) → 0 < α k)
    (hsupp : ∀ k : Fin (n + 1), #(degreeSet (S := S) Y) < k.val → α k = 0)
    (hM : ∀ i ∈ degreeSet (S := S) Y, dualValue D.Q α i = 0)
    (h0 : dualValue D.Q α 0 = Y.card) :
    α 0 = 1 ↔ ∀ k : Fin (n + 1), k ≠ 0 →
      k.val ≤ #(degreeSet (S := S) Y) → transform D.Q (S.innerDistribution Y) k = 0 := by
  classical
  set M := degreeSet (S := S) Y
  obtain ⟨hb, hval⟩ := D.innerDistribution_isProgram_degree Y hne
  have hYc : (0 : ℝ) < Y.card := by exact_mod_cast hne.card_pos
  have hα : ∀ k, 0 ≤ α k := fun k => by
    rcases Nat.lt_or_ge #M k.val with h | h
    · rw [hsupp k h]
    · exact (hpos k h).le
  have hα0 : 0 < α 0 := hpos 0 (Nat.zero_le _)
  set α' : Fin (n + 1) → ℝ := fun k => α k / α 0
  have hdv' : ∀ u, dualValue D.Q α' u = dualValue D.Q α u / α 0 := fun u =>
    dualValue_div D.Q α (α 0) u
  have h2 : ∀ u, u ≠ 0 → S.innerDistribution Y u * dualValue D.Q α' u = 0 := by
    intro u hu
    by_cases huM : u ∈ M
    · rw [hdv', hM u huM, zero_div, mul_zero]
    · rw [hb.supported u (fun h => (Finset.mem_insert.mp h).elim hu huM), zero_mul]
  constructor
  · intro h1
    have hαeq : α' = α := by
      ext k
      simp [α', h1]
    have hopt : ∑ u, S.innerDistribution Y u = dualValue D.Q α 0 := by rw [hval, h0]
    rw [hαeq] at h2
    obtain ⟨hs, -⟩ := slackness_of_optimal D.Q D.Q_zero _ α hb.atZero h1 hα hb.transformed
      (fun u hu => (h2 u hu).le) hopt
    intro k hk hks
    exact (mul_eq_zero.mp (hs k hk)).resolve_left (hpos k hks).ne'
  · intro ha
    have h1 : ∀ k, k ≠ 0 → α' k * transform D.Q (S.innerDistribution Y) k = 0 := by
      intro k hk
      rcases Nat.lt_or_ge #M k.val with h | h
      · simp [α', hsupp k h]
      · rw [ha k hk h, mul_zero]
    have := optimal_of_slackness D.Q D.Q_zero _ α' hb.atZero (div_self hα0.ne') h1 h2
    rw [hval, hdv', h0] at this
    field_simp at this
    nlinarith

/-- **Original Theorem 5.23(iii), second part.** In a Q-polynomial scheme, if
`α_0, …, α_s > 0` and `α_0 = 1`, then `α_j ≠ 1` for `j = t + 1 - s`, where `t + 1` is
the first index with `(aQ)_{t+1} ≠ 0`. Together with part (i), `t - s` is the largest
`j` with `α_0 = ⋯ = α_j = 1`. -/
theorem annihilator_coeff_ne_one (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (α : Fin (n + 1) → ℝ)
    (hpos : ∀ k : Fin (n + 1), k.val ≤ #(degreeSet (S := S) Y) → 0 < α k)
    (hsupp : ∀ k : Fin (n + 1), #(degreeSet (S := S) Y) < k.val → α k = 0)
    (hM : ∀ i ∈ degreeSet (S := S) Y, dualValue D.Q α i = 0)
    (h0 : dualValue D.Q α 0 = Y.card) (h1 : α 0 = 1)
    (d : Fin (n + 1)) (hd0 : d ≠ 0) (hd : transform D.Q (S.innerDistribution Y) d ≠ 0)
    (j : Fin (n + 1)) (hj : j.val + #(degreeSet (S := S) Y) = d.val) : α j ≠ 1 := by
  classical
  set M := degreeSet (S := S) Y
  have hr : #M ≤ n := by
    have h : M ⊆ univ.erase 0 := fun k hk => by
      simp only [M, degreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [hk.1]
    have := Finset.card_le_card h
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel] at this
  obtain ⟨hb, hval⟩ := D.innerDistribution_isProgram_degree Y hne
  have hα : ∀ k, 0 ≤ α k := fun k => by
    rcases Nat.lt_or_ge #M k.val with h | h
    · rw [hsupp k h]
    · exact (hpos k h).le
  have hdual : ∀ u, u ≠ 0 → S.innerDistribution Y u * dualValue D.Q α u ≤ 0 := by
    intro u hu
    by_cases huM : u ∈ M
    · rw [hM u huM, mul_zero]
    · rw [hb.supported u (fun h => (Finset.mem_insert.mp h).elim hu huM), zero_mul]
  have hopt : ∑ u, S.innerDistribution Y u = dualValue D.Q α 0 := by rw [hval, h0]
  intro hj1
  have hiff := (D.dual_coeff_le_one_Q j _ α hb.atZero hb.nonnegative hb.transformed h1 hα
    hdual hopt).2.mp hj1
  set s : Fin (n + 1) := ⟨#M, by omega⟩
  have hne' : (s, d) ≠ (j, 0) := fun h => hd0 (Prod.mk.inj h).2
  have := hiff (s, d) hne'
  simp only at this
  have hK := QPolynomial.kreinConditions D pres
  have hint : D.krein s j d ≠ 0 := hK.top s j d (by simp only [s]; omega)
  exact mul_ne_zero (mul_ne_zero hint (hpos s le_rfl).ne') hd this

end CanonicalSpectralData
end
end Delsarte.AssociationScheme
