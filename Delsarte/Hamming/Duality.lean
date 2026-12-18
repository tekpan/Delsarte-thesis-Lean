module
public import Delsarte.Hamming.MacWilliams

@[expose] public section

/-!
# Duality of additive codes

Original Theorem 6.1 for the group `X = F^n` with the natural product. The dual
`Y^⊥` of an additive code is again an additive code, `|Y| · |Y^⊥| = q^n` (the
cardinality content of `Y^⊥ ≅ X / Y`), and `Y^⊥⊥ = Y`.

The proof counts `∑_{x'} ∑_{y ∈ Y} ⟨y, x'⟩` in two ways. Summing over `y` first
gives `|Y| · |Y^⊥|` by Theorem 6.2. Summing over `x'` first gives `q^n` times the
number of `y ∈ Y` with `y = 0`, by character orthogonality on `F^n`. The equality
`Y^⊥⊥ = Y` then follows from `Y ⊆ Y^⊥⊥` and a comparison of cardinalities.
-/

namespace Delsarte.Hamming.InnerProduct
open Finset

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] (B : InnerProduct F)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
/-- The natural product is multiplicative in its second argument. -/
theorem natural_add_right (x a b : ι → F) :
    B.natural x (a + b) = B.natural x a * B.natural x b := by
  simp only [natural, Pi.add_apply, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
/-- `⟨x, 0⟩ = 1`. -/
theorem natural_zero_right (x : ι → F) : B.natural x 0 = 1 := by
  simp [natural]

/-- Character orthogonality on `F^n`: `∑_{x'} ⟨x, x'⟩ = q^n` if `x = 0`, and `0`
otherwise. -/
theorem sum_natural (x : ι → F) :
    ∑ x' : ι → F, B.natural x x' =
      if x = 0 then (Fintype.card F : ℂ) ^ Fintype.card ι else 0 := by
  unfold natural
  rw [← Fintype.prod_sum (fun t b => B.pair (x t) b)]
  simp_rw [B.sum_pair]
  split_ifs with hx
  · simp [hx]
  · obtain ⟨t, ht⟩ : ∃ t, x t ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

/-- The dual code of any set of words is an additive code. -/
noncomputable def dualSubgroup (Y : Finset (ι → F)) : AddSubgroup (ι → F) where
  carrier := {x' | ∀ y ∈ Y, B.natural y x' = 1}
  zero_mem' := fun y _ => B.natural_zero_right y
  add_mem' := by
    intro a b ha hb y hy
    rw [Set.mem_ofPred_eq] at ha hb
    rw [B.natural_add_right, ha y hy, hb y hy, one_mul]
  neg_mem' := by
    intro a ha y hy
    rw [Set.mem_ofPred_eq] at ha
    have h := B.natural_add_right y (-a) a
    rw [neg_add_cancel, B.natural_zero_right, ha y hy, mul_one] at h
    exact h.symm

/-- Membership in the dual subgroup is membership in the dual code. -/
theorem mem_dualSubgroup (Y : Finset (ι → F)) (x' : ι → F) :
    x' ∈ B.dualSubgroup Y ↔ x' ∈ B.dualCode Y := by
  simp [dualSubgroup, dualCode]

/-- **Original Theorem 6.1, cardinality form.** For an additive code `Y` of length
`n`, `|Y| · |Y^⊥| = q^n`. -/
theorem card_mul_card_dual (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)] :
    (univ.filter (· ∈ Y)).card * (B.dualCode (univ.filter (· ∈ Y))).card =
      Fintype.card F ^ Fintype.card ι := by
  have h1 : ∑ x' : ι → F, ∑ y ∈ univ.filter (· ∈ Y), B.natural y x' =
      ((univ.filter (· ∈ Y)).card : ℂ) * (B.dualCode (univ.filter (· ∈ Y))).card := by
    simp_rw [B.sum_natural_subgroup Y]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
    congr 3
    ext x'
    simp
  have h2 : ∑ x' : ι → F, ∑ y ∈ univ.filter (· ∈ Y), B.natural y x' =
      (Fintype.card F : ℂ) ^ Fintype.card ι := by
    rw [Finset.sum_comm]
    simp_rw [B.sum_natural]
    rw [Finset.sum_ite_eq']
    simp [Y.zero_mem]
  exact_mod_cast h1.symm.trans h2

/-- **Original Theorem 6.1, first half.** The dual of the dual of an additive code is
the code itself: `Y^⊥⊥ = Y`. -/
theorem dualCode_dualCode (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)] :
    B.dualCode (B.dualCode (univ.filter (· ∈ Y))) = univ.filter (· ∈ Y) := by
  classical
  set Yf := univ.filter (· ∈ Y) with hYf
  have hsub : Yf ⊆ B.dualCode (B.dualCode Yf) := by
    intro y hy
    simp only [dualCode, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x' hx'
    rw [B.natural_comm]
    exact hx' y hy
  have hD : univ.filter (· ∈ B.dualSubgroup Yf) = B.dualCode Yf := by
    ext x'
    simp [mem_dualSubgroup]
  have hc1 := B.card_mul_card_dual Y
  have hc2 := B.card_mul_card_dual (B.dualSubgroup Yf)
  rw [hD] at hc2
  rw [← hYf] at hc1
  have hpos : 0 < (B.dualCode Yf).card :=
    Finset.card_pos.mpr ⟨0, by simp [dualCode, B.natural_zero_right]⟩
  have hcard : (B.dualCode (B.dualCode Yf)).card = Yf.card := by
    have := hc2.trans hc1.symm
    rw [mul_comm Yf.card] at this
    exact Nat.eq_of_mul_eq_mul_left hpos this
  exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm

end Delsarte.Hamming.InnerProduct
