module
public import Delsarte.PolynomialSchemes.Codes
public import Delsarte.AssociationScheme.DesignPrograms
public import Delsarte.AssociationScheme.OptimalPrograms

@[expose] public section

/-!
# The minimal polynomial and the linear program (original Theorem 5.15(ii), (iii))

Let `L` be the set of the `r` spectral indices `k ≠ 0` with `(aQ)_k ≠ 0`, where `a`
is the inner distribution of a code `Y`. The minimal polynomial
`β(z) = |X| |Y|⁻¹ ∏_{k ∈ L} (1 - z / z_k)` (`exists_minimalPolynomial`) has
components `β_k` in the basis `Φ_k` of a P-polynomial scheme.

Every code is an `(N* - L)`-design, so `b = |Y|⁻¹ a Q` is a program of `(P, M)` with
`M = {0} ∪ L` and value `|X| / |Y|` (Theorem 3.11). When `β ≥ 0`, `β / β_0` is a
program of the dual problem with value `|X| / (β_0 |Y|)`. Weak duality gives
`β_0 ≤ 1` (`minimalPolynomial_lp`), complementary slackness gives
`β_0 = 1 ↔ d - 1 ≥ r` (`minimalPolynomial_eq_one_iff`), and Lemma 3.6 bounds the
`β_k` and shows `β_{d-r} ≠ 1` (`minimalPolynomial_coeff_ne_one`).
-/

namespace Delsarte.AssociationScheme
open Finset Polynomial Delsarte.PolynomialTheory Delsarte.LinearProgramming
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
variable {S : AssociationScheme X (Fin (n + 1))}

namespace CanonicalSpectralData
variable (D : S.CanonicalSpectralData)

/-- The minimal polynomial `β(z) = |X| |Y|⁻¹ ∏_{k ∈ L} (1 - z / z_k)` (original (5.31)),
in components: `β_k = 0` beyond the external distance `r = |L|`, `β(z_u) = 0` for
`u ∈ L` and `β(z_0) = |X| / |Y|`. -/
theorem exists_minimalPolynomial (pres : D.PPolynomial) (Y : Finset X) (hne : Y.Nonempty) :
    ∃ β : Fin (n + 1) → ℝ,
      (∀ k : Fin (n + 1), #(externalSet D (S.innerDistribution Y)) < k.val → β k = 0) ∧
      (∀ u ∈ externalSet D (S.innerDistribution Y), dualValue D.P β u = 0) ∧
      dualValue D.P β 0 = (Fintype.card X : ℝ) / Y.card := by
  classical
  set L := externalSet D (S.innerDistribution Y)
  have hr : #L ≤ n := card_externalSet_le D _
  set γ : ℝ[X] := ∏ i ∈ L, (Polynomial.X - C (pres.node i))
  have hγdeg : γ.natDegree = #L := by
    simp only [γ]
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  obtain ⟨c, hc0, hc⟩ := pres.exists_coeffs #L hr γ hγdeg.le
  have hval : ∀ u, ∑ k, c k * D.P u k = γ.eval (pres.node u) := fun u => by
    rw [hc]
    simp [eval_finsetSum, pres.values]
  have hprod : ∏ i ∈ L, (0 - pres.node i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    simp only [L, externalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have : pres.node i ≠ pres.node 0 := fun h => hi.1 (pres.node_injective h)
    rw [pres.node_zero] at this
    simpa using this
  have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  set κ : ℝ := (Fintype.card X : ℝ) / ((Y.card : ℝ) * ∏ i ∈ L, (0 - pres.node i))
  have hdv : ∀ u, dualValue D.P (fun k => κ * c k) u = κ * γ.eval (pres.node u) := by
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

theorem dualValue_div (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (β : Fin (n + 1) → ℝ) (c : ℝ)
    (u : Fin (n + 1)) : dualValue A (fun k => β k / c) u = dualValue A β u / c := by
  simp only [dualValue, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The normalized transformed distribution of any code is a program of `(P, M)`,
`M = {0} ∪ L`, with value `|X| / |Y|`: the code is an `(N* - L)`-design. -/
theorem designDistribution_isProgram_external (Y : Finset X) (hne : Y.Nonempty) :
    IsProgram D.P (insert 0 (externalSet D (S.innerDistribution Y)))
        (S.designDistribution D Y) ∧
      ∑ j, S.designDistribution D Y j = (Fintype.card X : ℝ) / Y.card := by
  classical
  set L := externalSet D (S.innerDistribution Y)
  have hdes : S.IsDesign D.toSpectralData Y (univ \ insert 0 L) := by
    intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or] at hj
    by_contra h
    exact hj.2 (by
      simp only [L, externalSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hj.1, h⟩)
  have := S.design_isProgram D Y (univ \ insert 0 L) hne hdes
  have hset : univ \ (univ \ insert 0 L) = insert 0 L := by
    ext j
    simp
  rwa [hset] at this

/-- **Original Theorem 5.15(ii).** Let `β` be the minimal polynomial of `Y` (with
`β(z_u) = 0` on `L` and `β(z_0) = |X| / |Y|`). If `β_0 > 0` and `β ≥ 0`, then
`β_0 ≤ 1`. If moreover `β_0 = 1`, then `β_k ≤ 1` for all `k`, and `Y` attains the
linear-programming bound for `(N* - L)`-designs: every program of `(P, {0} ∪ L)` has
value at most `|X| / |Y|`, the value of `Y`. -/
theorem minimalPolynomial_lp (Y : Finset X) (hne : Y.Nonempty) (β : Fin (n + 1) → ℝ)
    (hβ0 : 0 < β 0) (hβ : ∀ k, 0 ≤ β k)
    (hL : ∀ u ∈ externalSet D (S.innerDistribution Y), dualValue D.P β u = 0)
    (h0 : dualValue D.P β 0 = (Fintype.card X : ℝ) / Y.card) :
    β 0 ≤ 1 ∧ (β 0 = 1 → (∀ k, β k ≤ 1) ∧
      ∀ b', IsProgram D.P (insert 0 (externalSet D (S.innerDistribution Y))) b' →
        ∑ j, b' j ≤ (Fintype.card X : ℝ) / Y.card) := by
  classical
  set L := externalSet D (S.innerDistribution Y)
  obtain ⟨hb, hval⟩ := D.designDistribution_isProgram_external Y hne
  have hYc : (0 : ℝ) < Y.card := by exact_mod_cast hne.card_pos
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  -- the normalized dual program
  set β' : Fin (n + 1) → ℝ := fun k => β k / β 0
  have hβ'0 : β' 0 = 1 := div_self hβ0.ne'
  have hβ' : ∀ k, 0 ≤ β' k := fun k => div_nonneg (hβ k) hβ0.le
  have hdv' : ∀ u, dualValue D.P β' u = dualValue D.P β u / β 0 := fun u =>
    dualValue_div D.P β (β 0) u
  have hdual : ∀ b' : Fin (n + 1) → ℝ, IsProgram D.P (insert 0 L) b' →
      ∀ u, u ≠ 0 → b' u * dualValue D.P β' u ≤ 0 := by
    intro b' hb' u hu
    by_cases huL : u ∈ L
    · rw [hdv', hL u huL, zero_div, mul_zero]
    · rw [hb'.supported u (by simp [hu, huL]), zero_mul]
  have hweak : ∀ b' : Fin (n + 1) → ℝ, IsProgram D.P (insert 0 L) b' →
      ∑ j, b' j ≤ (Fintype.card X : ℝ) / Y.card / β 0 := by
    intro b' hb'
    have := weak_duality D.P b' β' D.P_zero hb'.atZero hβ'0 hβ' hb'.transformed
      (hdual b' hb')
    rwa [hdv', h0] at this
  have hle := hweak _ hb
  rw [hval, le_div_iff₀ hβ0] at hle
  have hb1 : β 0 ≤ 1 := by
    have hpos : (0 : ℝ) < (Fintype.card X : ℝ) / Y.card := div_pos hX hYc
    nlinarith
  refine ⟨hb1, fun h1 => ⟨fun k => ?_, fun b' hb' => ?_⟩⟩
  · have hβeq : β' = β := by
      ext k
      simp [β', h1]
    have hopt : ∑ u, S.designDistribution D Y u = dualValue D.P β 0 := by rw [hval, h0]
    rw [← hβeq] at hopt ⊢
    exact (D.dual_coeff_le_one_P k _ β' hb.atZero hb.nonnegative hb.transformed hβ'0 hβ'
      (hdual _ hb) hopt).1
  · have := hweak b' hb'
    rwa [h1, div_one] at this

/-- **Original Theorem 5.15(iii), first part.** If `β_0, …, β_r > 0` (and `β_k = 0`
beyond `r`), then `β_0 = 1` if and only if `a_1 = ⋯ = a_r = 0`, that is, the minimum
distance satisfies `d - 1 ≥ r`. -/
theorem minimalPolynomial_eq_one_iff (Y : Finset X) (hne : Y.Nonempty) (β : Fin (n + 1) → ℝ)
    (hpos : ∀ k : Fin (n + 1), k.val ≤ #(externalSet D (S.innerDistribution Y)) → 0 < β k)
    (hsupp : ∀ k : Fin (n + 1), #(externalSet D (S.innerDistribution Y)) < k.val → β k = 0)
    (hL : ∀ u ∈ externalSet D (S.innerDistribution Y), dualValue D.P β u = 0)
    (h0 : dualValue D.P β 0 = (Fintype.card X : ℝ) / Y.card) :
    β 0 = 1 ↔ ∀ i : Fin (n + 1), i ≠ 0 →
      i.val ≤ #(externalSet D (S.innerDistribution Y)) → S.innerDistribution Y i = 0 := by
  classical
  set L := externalSet D (S.innerDistribution Y)
  obtain ⟨hb, hval⟩ := D.designDistribution_isProgram_external Y hne
  have hYc : (0 : ℝ) < Y.card := by exact_mod_cast hne.card_pos
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  have hβ : ∀ k, 0 ≤ β k := fun k => by
    rcases Nat.lt_or_ge #L k.val with h | h
    · rw [hsupp k h]
    · exact (hpos k h).le
  have hβ0 : 0 < β 0 := hpos 0 (Nat.zero_le _)
  have htr : ∀ k, transform D.P (S.designDistribution D Y) k =
      (Fintype.card X : ℝ) * S.innerDistribution Y k / Y.card := fun k =>
    S.designDistribution_transform D Y k
  set β' : Fin (n + 1) → ℝ := fun k => β k / β 0
  have hdv' : ∀ u, dualValue D.P β' u = dualValue D.P β u / β 0 := fun u =>
    dualValue_div D.P β (β 0) u
  have h2 : ∀ u, u ≠ 0 → S.designDistribution D Y u * dualValue D.P β' u = 0 := by
    intro u hu
    by_cases huL : u ∈ L
    · rw [hdv', hL u huL, zero_div, mul_zero]
    · rw [hb.supported u (fun h => (Finset.mem_insert.mp h).elim hu huL), zero_mul]
  constructor
  · intro h1
    have hβeq : β' = β := by
      ext k
      simp [β', h1]
    have hopt : ∑ u, S.designDistribution D Y u = dualValue D.P β 0 := by rw [hval, h0]
    rw [hβeq] at h2
    obtain ⟨hs, -⟩ := slackness_of_optimal D.P D.P_zero _ β hb.atZero h1 hβ hb.transformed
      (fun u hu => (h2 u hu).le) hopt
    intro i hi hir
    have := hs i hi
    rw [htr] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hpos i hir).ne'
    · rcases div_eq_zero_iff.mp h with h' | h'
      · exact (mul_eq_zero.mp h').resolve_left hX.ne'
      · exact absurd h' hYc.ne'
  · intro ha
    have h1 : ∀ k, k ≠ 0 → β' k * transform D.P (S.designDistribution D Y) k = 0 := by
      intro k hk
      rcases Nat.lt_or_ge #L k.val with h | h
      · simp [β', hsupp k h]
      · rw [htr, ha k hk h]
        simp
    have := optimal_of_slackness D.P D.P_zero _ β' hb.atZero (div_self hβ0.ne') h1 h2
    rw [hval, hdv', h0] at this
    have hpos' : (0 : ℝ) < (Fintype.card X : ℝ) / Y.card := div_pos hX hYc
    field_simp at this
    nlinarith

/-- **Original Theorem 5.15(iii), second part.** In a metric scheme, if
`β_0, …, β_r > 0` and `β_0 = 1`, then `β_j ≠ 1` for `j = d - r`,
where `d` is the minimum distance. Together with part (i), `d - 1 - r` is the largest
`j` with `β_0 = ⋯ = β_j = 1`. -/
theorem minimalPolynomial_coeff_ne_one (hM : S.IsMetric) (Y : Finset X) (hne : Y.Nonempty)
    (β : Fin (n + 1) → ℝ)
    (hpos : ∀ k : Fin (n + 1), k.val ≤ #(externalSet D (S.innerDistribution Y)) → 0 < β k)
    (hsupp : ∀ k : Fin (n + 1), #(externalSet D (S.innerDistribution Y)) < k.val → β k = 0)
    (hL : ∀ u ∈ externalSet D (S.innerDistribution Y), dualValue D.P β u = 0)
    (h0 : dualValue D.P β 0 = (Fintype.card X : ℝ) / Y.card) (h1 : β 0 = 1)
    (d : Fin (n + 1)) (hd0 : d ≠ 0) (hd : S.innerDistribution Y d ≠ 0) (j : Fin (n + 1))
    (hj : j.val + #(externalSet D (S.innerDistribution Y)) = d.val) : β j ≠ 1 := by
  classical
  set L := externalSet D (S.innerDistribution Y)
  have hr : #L ≤ n := card_externalSet_le D _
  obtain ⟨hb, hval⟩ := D.designDistribution_isProgram_external Y hne
  have hYc : (0 : ℝ) < Y.card := by exact_mod_cast hne.card_pos
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  have hβ : ∀ k, 0 ≤ β k := fun k => by
    rcases Nat.lt_or_ge #L k.val with h | h
    · rw [hsupp k h]
    · exact (hpos k h).le
  have hdual : ∀ u, u ≠ 0 → S.designDistribution D Y u * dualValue D.P β u ≤ 0 := by
    intro u hu
    by_cases huL : u ∈ L
    · rw [hL u huL, mul_zero]
    · rw [hb.supported u (fun h => (Finset.mem_insert.mp h).elim hu huL), zero_mul]
  have hopt : ∑ u, S.designDistribution D Y u = dualValue D.P β 0 := by rw [hval, h0]
  intro hj1
  have hiff := (D.dual_coeff_le_one_P j _ β hb.atZero hb.nonnegative hb.transformed h1 hβ
    hdual hopt).2.mp hj1
  set r : Fin (n + 1) := ⟨#L, by omega⟩
  have hne' : (r, d) ≠ (j, 0) := fun h => hd0 (Prod.mk.inj h).2
  have := hiff (r, d) hne'
  simp only at this
  -- the three factors are nonzero
  have hint : (S.intersection r j d : ℝ) ≠ 0 := by
    obtain ⟨x, y, hxy⟩ := S.nonempty_relation d
    obtain ⟨z, hz1, hz2⟩ := hM.exists_between x y #L (by rw [hxy]; omega)
    have hcount := S.intersection_count r j x y
    rw [hxy] at hcount
    have hz : z ∈ univ.filter fun z => S.relation x z = r ∧ S.relation z y = j := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Fin.ext hz1, Fin.ext (by rw [hz2, hxy]; omega)⟩
    have hpos := Finset.card_pos.mpr ⟨z, hz⟩
    rw [hcount] at hpos
    exact_mod_cast hpos.ne'
  have htr : transform D.P (S.designDistribution D Y) d ≠ 0 := by
    rw [show transform D.P (S.designDistribution D Y) d =
      (Fintype.card X : ℝ) * S.innerDistribution Y d / Y.card from
      S.designDistribution_transform D Y d]
    exact div_ne_zero (mul_ne_zero hX.ne' hd) hYc.ne'
  exact mul_ne_zero (mul_ne_zero hint (hpos r le_rfl).ne') htr this

end CanonicalSpectralData
end
end Delsarte.AssociationScheme
