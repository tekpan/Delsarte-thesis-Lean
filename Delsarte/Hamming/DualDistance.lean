module
public import Delsarte.Hamming.Duality
public import Delsarte.Hamming.OrthogonalArray
public import Delsarte.AssociationScheme.Parameters

@[expose] public section

/-!
# Strength of an additive code and minimum distance of its dual

Original Corollary 6.4: the external distance of an additive code `Y ⊆ F^n` is the
degree of its dual `Y^⊥`, and (combined with Theorem 4.4) `Y` is an orthogonal array
of strength `τ` exactly when every nonzero word of `Y^⊥` has weight greater than `τ`.

The proof is a chain of three identifications: for an additive code the distance
distribution is the weight distribution; by the MacWilliams identities its
Krawtchouk transform is `|Y|` times the weight distribution of `Y^⊥`; and the
design condition says that this transform vanishes at `1, …, τ`.
-/

namespace Delsarte.Hamming
open Finset

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup F] [Fintype F]
  [DecidableEq F] [Nontrivial F]

/-- For an additive code, the distance distribution is the weight distribution. -/
theorem innerDistribution_addSubgroup (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]
    (i : Fin (Fintype.card ι + 1)) :
    (scheme (ι := ι) (F := F)).innerDistribution (univ.filter (· ∈ Y)) i =
      ((univ.filter fun y => y ∈ Y ∧ hammingNorm y = i.val).card : ℝ) := by
  rw [innerDistribution_apply]
  have hrow : ∀ x ∈ univ.filter (· ∈ Y),
      ∑ y ∈ univ.filter (· ∈ Y), (if hammingDist x y = i.val then (1 : ℝ) else 0) =
        ((univ.filter fun y => y ∈ Y ∧ hammingNorm y = i.val).card : ℝ) := by
    intro x hx
    have hxY : x ∈ Y := (Finset.mem_filter.mp hx).2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
    congr 1
    refine Finset.card_nbij' (fun y => x - y) (fun z => x - z) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      refine ⟨Y.sub_mem hxY hy.1, ?_⟩
      rw [show x - y = -y + x by abel, ← hammingDist_eq_hammingNorm, hammingDist_comm]
      exact hy.2
    · intro z hz
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
      refine ⟨Y.sub_mem hxY hz.1, ?_⟩
      rw [hammingDist_eq_hammingNorm, show -x + (x - z) = -z + 0 by abel,
        ← hammingDist_eq_hammingNorm, hammingDist_zero_right]
      exact hz.2
    · intro y _
      simp
    · intro z _
      simp
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
  have hne : ((univ.filter (· ∈ Y)).card : ℝ) ≠ 0 := by
    have : (0 : ι → F) ∈ univ.filter (· ∈ Y) := by simp [Y.zero_mem]
    exact_mod_cast (Finset.card_pos.mpr ⟨_, this⟩).ne'
  field_simp

/-- For an additive code, the transformed distribution `(a Q)_k` is `|Y|` times the
number of dual words of weight `k` (the MacWilliams identities in scheme form). -/
theorem transform_addSubgroup (B : InnerProduct F) (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] (j : Fin (Fintype.card ι + 1)) :
    ∑ i, (scheme (ι := ι) (F := F)).innerDistribution (univ.filter (· ∈ Y)) i *
        (spectralData ι F).Q i j =
      ((univ.filter (· ∈ Y)).card : ℝ) * (((B.dualCode (univ.filter (· ∈ Y))).filter
        (fun x' => hammingNorm x' = j.val)).card : ℝ) := by
  simp only [innerDistribution_addSubgroup, spectralData_Q]
  have hmw' : ((univ.filter (· ∈ Y)).card : ℝ) *
      (((B.dualCode (univ.filter (· ∈ Y))).filter
        (fun x' => hammingNorm x' = j.val)).card : ℝ) =
      ∑ i ∈ range (Fintype.card ι + 1),
        ((univ.filter (fun y => y ∈ Y ∧ hammingNorm y = i)).card : ℝ) *
          (krawtchouk (Fintype.card ι) (Fintype.card F) j i : ℝ) := by
    exact_mod_cast B.macWilliams Y j.val
  rw [hmw', Fin.sum_univ_eq_sum_range (fun i =>
    ((univ.filter (fun y => y ∈ Y ∧ hammingNorm y = i)).card : ℝ) *
      (krawtchouk (Fintype.card ι) (Fintype.card F) j i : ℝ))]

/-- **Design strength of an additive code and dual distance.** An additive code is a
`{1, …, τ}`-design of `H(n, q)` if and only if every nonzero dual word has weight
greater than `τ`. -/
theorem isDesign_iff_dual_weight (B : InnerProduct F) (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] (τ : ℕ) :
    (scheme (ι := ι) (F := F)).IsDesign (spectralData ι F).toSpectralData
        (univ.filter (· ∈ Y)) (strengthSet τ) ↔
      ∀ x' ∈ B.dualCode (univ.filter (· ∈ Y)), x' ≠ 0 → τ < hammingNorm x' := by
  have hY : ((univ.filter (· ∈ Y)).card : ℝ) ≠ 0 := by
    have : (0 : ι → F) ∈ univ.filter (· ∈ Y) := by simp [Y.zero_mem]
    exact_mod_cast (Finset.card_pos.mpr ⟨_, this⟩).ne'
  have htrans := transform_addSubgroup B Y
  unfold AssociationScheme.IsDesign
  simp only [htrans, mul_eq_zero, hY, false_or, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  constructor
  · intro h x' hx' hne
    by_contra hle
    push Not at hle
    have hpos : 0 < hammingNorm x' := Nat.pos_of_ne_zero (hammingNorm_eq_zero.not.mpr hne)
    have hj : (⟨hammingNorm x', Nat.lt_succ_of_le hammingNorm_le_card_fintype⟩ :
        Fin (Fintype.card ι + 1)) ∈ strengthSet τ := by
      simp only [strengthSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpos, hle⟩
    exact h _ hj hx' rfl
  · intro h j hj x' hx' hw
    simp only [strengthSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hne : x' ≠ 0 := by
      intro h0
      rw [h0, hammingNorm_zero] at hw
      omega
    have := h x' hx' hne
    omega

/-- **Orthogonal arrays and dual distance.** For `τ ≤ n`, an additive code is an
orthogonal array of strength `τ` if and only if every nonzero word of its dual code
has weight greater than `τ` (original Theorem 4.4 with Corollary 6.4). -/
theorem isOrthogonalArray_iff_dual_weight (B : InnerProduct F) (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] (τ : ℕ) (hτ : τ ≤ Fintype.card ι) :
    IsOrthogonalArray (univ.filter (· ∈ Y)) τ ↔
      ∀ x' ∈ B.dualCode (univ.filter (· ∈ Y)), x' ≠ 0 → τ < hammingNorm x' := by
  rw [← isDesign_iff_isOrthogonalArray _ ⟨0, by simp [Y.zero_mem]⟩ τ hτ,
    isDesign_iff_dual_weight B]

/-- **Original Corollary 6.4, first half.** The external distance of an additive code
is the degree of its dual code. -/
theorem externalDistance_eq_degree_dual (B : InnerProduct F) (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] :
    (scheme (ι := ι) (F := F)).externalDistance (spectralData ι F).toSpectralData
        (univ.filter (· ∈ Y)) =
      (scheme (ι := ι) (F := F)).degree (B.dualCode (univ.filter (· ∈ Y))) := by
  classical
  have hY : ((univ.filter (· ∈ Y)).card : ℝ) ≠ 0 := by
    have : (0 : ι → F) ∈ univ.filter (· ∈ Y) := by simp [Y.zero_mem]
    exact_mod_cast (Finset.card_pos.mpr ⟨_, this⟩).ne'
  have hD : univ.filter (· ∈ B.dualSubgroup (univ.filter (· ∈ Y))) =
      B.dualCode (univ.filter (· ∈ Y)) := by
    ext x'
    simp [InnerProduct.mem_dualSubgroup]
  unfold AssociationScheme.externalDistance AssociationScheme.degree
  rw [← hD]
  congr 1
  refine Finset.filter_congr fun k _ => and_congr_right fun _ => ?_
  have h1 := transform_addSubgroup B Y k
  have h2 := innerDistribution_addSubgroup (B.dualSubgroup (univ.filter (· ∈ Y))) k
  change _ = _ at h1
  rw [h1, h2]
  have hf : (B.dualCode (univ.filter (· ∈ Y))).filter (fun x' => hammingNorm x' = k.val) =
      univ.filter (fun y => y ∈ B.dualSubgroup (univ.filter (· ∈ Y)) ∧
        hammingNorm y = k.val) := by
    ext y
    simp [InnerProduct.mem_dualSubgroup]
  rw [hf]
  simp [hY]

end Delsarte.Hamming
