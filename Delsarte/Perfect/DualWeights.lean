module
public import Delsarte.Perfect.LloydPoly
public import Delsarte.Hamming.Perfect

@[expose] public section

/-!
# The dual weights of a perfect additive code

Let `Y` be a perfect additive code of order `e ≤ n`. By Lloyd's theorem every nonzero
dual weight is a zero of `Ψ_e`, which has at most `e` zeros. Conversely, the covering
radius `e` of `Y` is at most its external distance (Theorem 5.10), which equals the
number of distinct nonzero dual weights (Corollary 6.4). So the nonzero dual weights
are exactly the `e` zeros of `Ψ_e`, and the product identities of the Lloyd polynomial
apply to them.
-/

open Finset

namespace Delsarte.Perfect

open Delsarte.Hamming

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup F] [Fintype F]
  [DecidableEq F] [Nontrivial F]

/-- The distinct nonzero weights of the dual code. -/
noncomputable def dualWeights (B : InnerProduct F) (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] : Finset ℕ :=
  ((B.dualCode (univ.filter (· ∈ Y))).filter (· ≠ 0)).image hammingNorm

omit [Nontrivial F] in
theorem mem_dualWeights {B : InnerProduct F} {Y : AddSubgroup (ι → F)}
    [DecidablePred (· ∈ Y)] {w : ℕ} :
    w ∈ dualWeights B Y ↔
      ∃ x' ∈ B.dualCode (univ.filter (· ∈ Y)), x' ≠ 0 ∧ hammingNorm x' = w := by
  simp [dualWeights, and_assoc]

/-- The degree of the dual code is the number of distinct nonzero dual weights. -/
theorem degree_dual_eq_card (B : InnerProduct F) (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] :
    (scheme (ι := ι) (F := F)).degree (B.dualCode (univ.filter (· ∈ Y))) =
      (dualWeights B Y).card := by
  classical
  set Y' := B.dualSubgroup (univ.filter (· ∈ Y))
  have hD : univ.filter (· ∈ Y') = B.dualCode (univ.filter (· ∈ Y)) := by
    ext x'
    simp [Y', InnerProduct.mem_dualSubgroup]
  unfold AssociationScheme.degree
  rw [← hD]
  refine Finset.card_nbij' (fun i => i.val)
    (fun w => (⟨min w (Fintype.card ι), by omega⟩ : Fin (Fintype.card ι + 1))) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
    rw [innerDistribution_addSubgroup] at hi
    obtain ⟨hi0, hne⟩ := hi
    have hpos : 0 < (univ.filter fun y => y ∈ Y' ∧ hammingNorm y = i.val).card := by
      rcases Nat.eq_zero_or_pos (univ.filter fun y => y ∈ Y' ∧ hammingNorm y = i.val).card
        with h | h
      · exact absurd (by rw [h]; simp) hne
      · exact h
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [Finset.mem_coe, mem_dualWeights]
    refine ⟨y, ?_, ?_, hy.2⟩
    · rw [← hD]; simpa using hy.1
    · rintro rfl
      apply hi0
      ext
      simp [← hy.2]
  · intro w hw
    rw [Finset.mem_coe, mem_dualWeights] at hw
    obtain ⟨x', hx', h0, rfl⟩ := hw
    have hle : hammingNorm x' ≤ Fintype.card ι := hammingNorm_le_card_fintype
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [innerDistribution_addSubgroup]
    simp only [min_eq_left hle]
    refine ⟨fun h => h0 (hammingNorm_eq_zero.mp (by simpa [Fin.ext_iff] using h)), ?_⟩
    have : 0 < (univ.filter fun y => y ∈ Y' ∧ hammingNorm y = hammingNorm x').card :=
      Finset.card_pos.mpr ⟨x', by simp [← hD] at hx'; simpa using hx'⟩
    exact_mod_cast this.ne'
  · intro i _
    ext
    simp [min_eq_left (Nat.lt_succ_iff.mp i.isLt)]
  · intro w hw
    rw [Finset.mem_coe, mem_dualWeights] at hw
    obtain ⟨x', -, -, rfl⟩ := hw
    simp [min_eq_left (hammingNorm_le_card_fintype (x := x'))]

/-- **The nonzero dual weights of a perfect additive code of order `e ≤ n` are exactly
`e` distinct zeros of the Lloyd number `Ψ_e`.** -/
theorem card_dualWeights (B : InnerProduct F) (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] {e : ℕ} (hP : IsPerfect (Y : Set (ι → F)) e)
    (he : e ≤ Fintype.card ι) : (dualWeights B Y).card = e := by
  classical
  have hroot : ∀ w ∈ dualWeights B Y, lloydNum (Fintype.card ι) (Fintype.card F) e w = 0 := by
    intro w hw
    obtain ⟨x', hx', h0, rfl⟩ := mem_dualWeights.mp hw
    exact lloydNum_dual_weight B Y hP hx' h0
  have hle : ∀ w ∈ dualWeights B Y, w ≤ Fintype.card ι := by
    intro w hw
    obtain ⟨x', -, -, rfl⟩ := mem_dualWeights.mp hw
    exact hammingNorm_le_card_fintype
  refine le_antisymm (card_le_of_lloydNum_eq_zero Fintype.card_ne_zero _ hle hroot) ?_
  -- the covering radius is at most the external distance
  obtain ⟨a, ha⟩ := exists_ne (0 : F)
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι)) (n := e)
    (by simpa using he)
  set x : ι → F := fun t => if t ∈ T then a else 0
  have hx : hammingNorm x = e := by
    rw [← hT]
    unfold hammingNorm
    congr 1
    ext t
    by_cases ht : t ∈ T <;> simp [x, ht, ha]
  have hne : (univ.filter (· ∈ Y)).Nonempty := ⟨0, by simp [Y.zero_mem]⟩
  obtain ⟨c, hc, hxc⟩ := (scheme_isMetric (ι := ι) (F := F)).exists_mem_le_external
    (spectralData ι F) _ hne x
  have hr : #(AssociationScheme.externalSet (spectralData ι F)
      ((scheme (ι := ι) (F := F)).innerDistribution (univ.filter (· ∈ Y)))) =
      (scheme (ι := ι) (F := F)).externalDistance (spectralData ι F).toSpectralData
        (univ.filter (· ∈ Y)) := rfl
  rw [hr, externalDistance_eq_degree_dual B Y, degree_dual_eq_card] at hxc
  simp only [scheme_relation, distIndex_val] at hxc
  by_contra hlt
  push Not at hlt
  have hcY : c ∈ Y := (Finset.mem_filter.mp hc).2
  by_cases hc0 : c = 0
  · subst hc0
    rw [hammingDist_zero_right, hx] at hxc
    omega
  · have h1 := lt_hammingNorm hP hcY hc0
    have h2 : hammingNorm c ≤ hammingNorm x + hammingDist x c := by
      have := hammingDist_triangle (0 : ι → F) x c
      simp only [hammingDist_zero_left] at this
      exact this
    omega

omit [Nontrivial F] in
theorem one_le_of_mem_dualWeights {B : InnerProduct F} {Y : AddSubgroup (ι → F)}
    [DecidablePred (· ∈ Y)] {w : ℕ} (hw : w ∈ dualWeights B Y) : 1 ≤ w := by
  obtain ⟨x', -, h0, rfl⟩ := mem_dualWeights.mp hw
  rw [Nat.one_le_iff_ne_zero]
  exact fun h => h0 (hammingNorm_eq_zero.mp h)

omit [Nontrivial F] in
theorem le_of_mem_dualWeights {B : InnerProduct F} {Y : AddSubgroup (ι → F)}
    [DecidablePred (· ∈ Y)] {w : ℕ} (hw : w ∈ dualWeights B Y) : w ≤ Fintype.card ι := by
  obtain ⟨x', -, -, rfl⟩ := mem_dualWeights.mp hw
  exact hammingNorm_le_card_fintype

/-- The Lloyd values in terms of the dual weights. -/
theorem lloydNum_eq_prod_dualWeights (B : InnerProduct F) (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] {e : ℕ} (hP : IsPerfect (Y : Set (ι → F)) e)
    (he : e ≤ Fintype.card ι) {i : ℕ} (hi : i ≤ Fintype.card ι) :
    (lloydNum (Fintype.card ι) (Fintype.card F) e i : ℚ) =
      (-(Fintype.card F : ℚ)) ^ e * (e.factorial : ℚ)⁻¹ *
        ∏ w ∈ dualWeights B Y, ((i : ℚ) - w) :=
  lloydNum_eq_prod Fintype.card_ne_zero _ (card_dualWeights B Y hP he)
    (fun _ hw => le_of_mem_dualWeights hw)
    (fun w hw => by
      obtain ⟨x', hx', h0, rfl⟩ := mem_dualWeights.mp hw
      exact lloydNum_dual_weight B Y hP hx' h0) hi

private theorem neg_one_pow_sq (e : ℕ) : ((-1 : ℚ) ^ e) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private theorem fac_mul_inv (e : ℕ) : (e.factorial : ℚ) * (e.factorial : ℚ)⁻¹ = 1 :=
  mul_inv_cancel₀ (by exact_mod_cast (Nat.factorial_pos e).ne')

/-- **Product of the dual weights.** `q^e ∏ w = e! ∑_{j ≤ e} (n choose j)(q - 1)^j`. -/
theorem prod_dualWeights (B : InnerProduct F) (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] {e : ℕ} (hP : IsPerfect (Y : Set (ι → F)) e)
    (he : e ≤ Fintype.card ι) :
    Fintype.card F ^ e * ∏ w ∈ dualWeights B Y, w =
      e.factorial * ∑ j ∈ range (e + 1), (Fintype.card ι).choose j *
        (Fintype.card F - 1) ^ j := by
  have h := lloydNum_eq_prod_dualWeights B Y hP he (Nat.zero_le _)
  rw [lloydNum_zero] at h
  have hc := card_dualWeights B Y hP he
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  simp only [Nat.cast_zero, zero_sub, Finset.prod_neg, hc] at h
  rw [neg_pow] at h
  push_cast at h
  have hS : ∑ j ∈ range (e + 1), ((Fintype.card ι).choose j : ℚ) *
      ((Fintype.card F : ℚ) - 1) ^ j = ∑ j ∈ range (e + 1),
        ((Fintype.card F : ℚ) - 1) ^ j * ((Fintype.card ι).choose j : ℚ) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have : ((Fintype.card F ^ e * ∏ w ∈ dualWeights B Y, w : ℕ) : ℚ) =
      ((e.factorial * ∑ j ∈ range (e + 1), (Fintype.card ι).choose j *
        (Fintype.card F - 1) ^ j : ℕ) : ℚ) := by
    push_cast [hq1]
    rw [hS]
    set P := ∏ w ∈ dualWeights B Y, (w : ℚ)
    set f := (e.factorial : ℚ)
    linear_combination (-f) * h + (-((Fintype.card F : ℚ) ^ e * P)) * neg_one_pow_sq e +
      (-((Fintype.card F : ℚ) ^ e * P * ((-1 : ℚ) ^ e) ^ 2)) * fac_mul_inv e
  exact_mod_cast this

/-- `q^e ∏ (w - 1) = (q - 1)^e (n - 1)(n - 2)⋯(n - e)`. -/
theorem prod_dualWeights_sub_one (B : InnerProduct F) (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] {e : ℕ} (hP : IsPerfect (Y : Set (ι → F)) e)
    (he : e ≤ Fintype.card ι) (hn : 1 ≤ Fintype.card ι) :
    Fintype.card F ^ e * ∏ w ∈ dualWeights B Y, (w - 1) =
      (Fintype.card F - 1) ^ e * (Fintype.card ι - 1).descFactorial e := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := ⟨Fintype.card ι - 1, by omega⟩
  have h := lloydNum_eq_prod_dualWeights B Y hP he hn
  rw [hm, lloydNum_one] at h
  have hc := card_dualWeights B Y hP he
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [show Fintype.card ι - 1 = m by omega, Nat.descFactorial_eq_factorial_mul_choose]
  have hprod : ∏ w ∈ dualWeights B Y, (((1 : ℕ) : ℚ) - (w : ℚ)) =
      (-1) ^ e * ∏ w ∈ dualWeights B Y, (((w - 1 : ℕ)) : ℚ) := by
    rw [← hc, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    push_cast [one_le_of_mem_dualWeights hw]
    ring
  rw [hprod, neg_pow] at h
  push_cast [hq1] at h
  have : ((Fintype.card F ^ e * ∏ w ∈ dualWeights B Y, (w - 1) : ℕ) : ℚ) =
      (((Fintype.card F - 1) ^ e * (e.factorial * m.choose e) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub hq1, Nat.cast_one, Nat.cast_prod]
    set P := ∏ w ∈ dualWeights B Y, (((w - 1 : ℕ)) : ℚ)
    set f := (e.factorial : ℚ)
    linear_combination (-f) * h + (-((Fintype.card F : ℚ) ^ e * P)) * neg_one_pow_sq e +
      (-((Fintype.card F : ℚ) ^ e * P * ((-1 : ℚ) ^ e) ^ 2)) * fac_mul_inv e
  exact_mod_cast this

/-- `q^e ∏ (n - w) = (n - 1)(n - 2)⋯(n - e)`. -/
theorem prod_card_sub_dualWeights (B : InnerProduct F) (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] {e : ℕ} (hP : IsPerfect (Y : Set (ι → F)) e)
    (he : e ≤ Fintype.card ι) (hn : 1 ≤ Fintype.card ι) :
    Fintype.card F ^ e * ∏ w ∈ dualWeights B Y, (Fintype.card ι - w) =
      (Fintype.card ι - 1).descFactorial e := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := ⟨Fintype.card ι - 1, by omega⟩
  have h := lloydNum_eq_prod_dualWeights B Y hP he le_rfl
  have hprod : ∏ w ∈ dualWeights B Y, (((Fintype.card ι : ℕ) : ℚ) - (w : ℚ)) =
      ∏ w ∈ dualWeights B Y, (((Fintype.card ι - w : ℕ)) : ℚ) := by
    refine Finset.prod_congr rfl fun w hw => ?_
    push_cast [le_of_mem_dualWeights hw]
    ring
  rw [hprod] at h
  rw [show lloydNum (Fintype.card ι) (Fintype.card F) e (Fintype.card ι) =
    lloydNum (m + 1) (Fintype.card F) e (m + 1) by rw [hm], lloydNum_self] at h
  rw [show Fintype.card ι - 1 = m by omega, Nat.descFactorial_eq_factorial_mul_choose]
  rw [neg_pow (Fintype.card F : ℚ)] at h
  push_cast at h
  have : ((Fintype.card F ^ e * ∏ w ∈ dualWeights B Y, (Fintype.card ι - w) : ℕ) : ℚ) =
      ((e.factorial * m.choose e : ℕ) : ℚ) := by
    push_cast
    set P := ∏ w ∈ dualWeights B Y, (((Fintype.card ι - w : ℕ)) : ℚ)
    set f := (e.factorial : ℚ)
    linear_combination (-f * (-1) ^ e) * h +
      (f * (m.choose e : ℚ) - (Fintype.card F : ℚ) ^ e * P * (f * f⁻¹)) * neg_one_pow_sq e +
      (-((Fintype.card F : ℚ) ^ e * P)) * fac_mul_inv e
  exact_mod_cast this

end Delsarte.Perfect
