module
public import Delsarte.Hamming.Krawtchouk
public import Delsarte.Characters
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-!
# Characters, Krawtchouk numbers and the MacWilliams identities

Original Sections 4.1 and 6.2. The alphabet `F` is a finite Abelian group with an
*inner product*: a symmetric pairing `⟨α, β⟩` that is a character in each variable
and nondegenerate. The *natural product* on `F^n` is `⟨x, y⟩ = ∏_t ⟨x_t, y_t⟩`.

* Original Theorem 4.1: `∑_{w(x') = k} ⟨x, x'⟩ = K_k(w(x))`.
* Original Theorem 6.3 (the MacWilliams identities): for an additive code `Y`, the
  weight distribution of the dual code is `|Y|⁻¹ ∑_i A_i K_k(i)`.

The standard inner product `⟨a, b⟩ = exp(2πi ab/N)` on `ZMod N` shows that the
hypotheses are satisfiable.
-/

namespace Delsarte.Hamming
open Finset

/-- An inner product on a finite Abelian group (original Section 4.1): a symmetric
pairing that is a character in each variable and nondegenerate. -/
structure InnerProduct (F : Type*) [AddCommGroup F] where
  /-- The pairing `⟨a, b⟩`, as a character in `b` for each `a`. -/
  pair : F → AddChar F ℂ
  /-- Symmetry: `⟨a, b⟩ = ⟨b, a⟩`. -/
  symm : ∀ a b, pair a b = pair b a
  /-- Nondegeneracy: only `0` pairs trivially with everything. -/
  nondegenerate : ∀ a, a ≠ 0 → ∃ b, pair a b ≠ 1

namespace InnerProduct

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] (B : InnerProduct F)

/-- Character orthogonality for the inner product:
`∑_β ⟨α, β⟩ = q` if `α = 0` and `0` otherwise. -/
theorem sum_pair (a : F) :
    ∑ b, B.pair a b = if a = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with h
  · subst h
    have : ∀ b, B.pair 0 b = 1 := fun b => by rw [B.symm]; exact AddChar.map_zero_eq_one _
    simp [this]
  · obtain ⟨b, hb⟩ := B.nondegenerate a h
    exact Characters.sum_character_nontrivial (B.pair a) fun h0 => hb (by rw [h0]; rfl)

/-- Original (4.4): `∑_{β ≠ 0} ⟨α, β⟩` is `q - 1` for `α = 0` and `-1` otherwise. -/
theorem sum_pair_ne_zero (a : F) :
    ∑ b ∈ univ.erase 0, B.pair a b = if a = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ 0), sum_pair, AddChar.map_zero_eq_one]
  split_ifs <;> ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The natural product `⟨x, y⟩ = ∏_t ⟨x_t, y_t⟩` on `F^n` (original (4.5)). -/
noncomputable def natural (x y : ι → F) : ℂ := ∏ t, B.pair (x t) (y t)

/-- The natural product with a fixed first argument is a character. -/
noncomputable def naturalChar (x : ι → F) : AddChar (ι → F) ℂ where
  toFun y := B.natural x y
  map_zero_eq_one' := by simp [natural]
  map_add_eq_mul' y z := by
    simp only [natural, Pi.add_apply, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
/-- The natural product is symmetric. -/
theorem natural_comm (x y : ι → F) : B.natural x y = B.natural y x := by
  simp only [natural, B.symm]

/-- **Original Theorem 4.1.** Summing the natural product over the words of weight
`k` gives the Krawtchouk number at the weight of `x`. -/
theorem sum_natural_weight (x : ι → F) (k : ℕ) :
    ∑ x' ∈ univ.filter (fun x' : ι → F => hammingNorm x' = k), B.natural x x' =
      (krawtchouk (Fintype.card ι) (Fintype.card F) k (hammingNorm x) : ℂ) := by
  -- the support of a word
  let supp : (ι → F) → Finset ι := fun x' => univ.filter fun t => x' t ≠ 0
  have hwt : ∀ x' : ι → F, hammingNorm x' = (supp x').card := fun _ => rfl
  rw [← Finset.sum_fiberwise_of_maps_to (g := supp) (t := powersetCard k univ)
    (fun x' hx' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      simp [Finset.mem_powersetCard, ← hwt, hx'])]
  -- the words with a given support form a product set
  have hpi : ∀ J ∈ powersetCard k (univ : Finset ι),
      (univ.filter (fun x' : ι → F => hammingNorm x' = k)).filter (fun x' => supp x' = J) =
        Fintype.piFinset (fun t => if t ∈ J then univ.erase (0 : F) else {0}) := by
    intro J hJ
    rw [Finset.mem_powersetCard] at hJ
    ext x'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨-, rfl⟩ t
      by_cases ht : x' t = 0 <;> simp [supp, ht]
    · intro h
      have hs : supp x' = J := by
        ext t
        have := h t
        by_cases ht : t ∈ J <;> simp_all [supp]
      exact ⟨by rw [hwt, hs, hJ.2], hs⟩
  rw [Finset.sum_congr rfl fun J hJ => by rw [hpi J hJ]]
  simp only [natural]
  simp_rw [← Finset.prod_univ_sum]
  -- evaluate each coordinate factor
  have hfac : ∀ J : Finset ι, ∀ t,
      ∑ b ∈ (if t ∈ J then univ.erase (0 : F) else {0}), B.pair (x t) b =
        if t ∈ J then (if t ∈ univ.filter (fun t => x t ≠ 0) then (-1 : ℂ)
          else (Fintype.card F : ℂ) - 1) else 1 := by
    intro J t
    by_cases ht : t ∈ J
    · simp only [ht, ↓reduceIte, sum_pair_ne_zero, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases hx : x t = 0 <;> simp [hx]
    · simp [ht]
  simp_rw [hfac, Finset.prod_ite_mem_eq]
  rw [sum_powersetCard_prod_eq_krawtchouk]
  rfl

/-- The dual code `Y^⊥ = {x' : ⟨y, x'⟩ = 1 for all y ∈ Y}`. -/
noncomputable def dualCode (Y : Finset (ι → F)) : Finset (ι → F) :=
  univ.filter fun x' => ∀ y ∈ Y, B.natural y x' = 1

/-- Original Theorem 6.2 for the natural product: summing `⟨y, x'⟩` over an additive
code `Y` gives `|Y|` when `x' ∈ Y^⊥` and `0` otherwise. -/
theorem sum_natural_subgroup (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]
    (x' : ι → F) :
    ∑ y ∈ univ.filter (· ∈ Y), B.natural y x' =
      if x' ∈ B.dualCode (univ.filter (· ∈ Y)) then ((univ.filter (· ∈ Y)).card : ℂ)
      else 0 := by
  have hs := @Finset.sum_subtype _ _ _ (· ∈ Y) (Subtype.fintype _) (univ.filter (· ∈ Y))
    (by simp) (fun y => B.natural y x')
  rw [hs]
  have hc : ((univ.filter (· ∈ Y)).card : ℂ) =
      (@Fintype.card Y (Subtype.fintype (· ∈ Y)) : ℂ) := by
    rw [← Fintype.card_subtype]
  obtain ⟨h1, h2⟩ := @Characters.sum_subgroup _ _ _ _ Y (Subtype.fintype _) _
    (B.naturalChar x')
  simp only [naturalChar, AddChar.coe_mk] at h1 h2
  simp_rw [B.natural_comm _ x']
  split_ifs with hx
  · rw [hc]
    refine h1 fun y => ?_
    simp only [dualCode, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [B.natural_comm]
    exact hx y (by simp)
  · refine h2 ?_
    simp only [dualCode, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hx
    obtain ⟨y, hy, hne⟩ := hx
    exact ⟨⟨y, by simpa using hy⟩, by rw [B.natural_comm] at hne; exact hne⟩

/-- **Original Theorem 6.3 (MacWilliams identities), character form.** For an
additive code `Y`, `|Y| · |{x' ∈ Y^⊥ : w(x') = k}| = ∑_{y ∈ Y} K_k(w(y))`. -/
theorem card_mul_dual_weight (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)] (k : ℕ) :
    ((univ.filter (· ∈ Y)).card : ℂ) *
        ((B.dualCode (univ.filter (· ∈ Y))).filter (fun x' => hammingNorm x' = k)).card =
      ∑ y ∈ univ.filter (· ∈ Y),
        (krawtchouk (Fintype.card ι) (Fintype.card F) k (hammingNorm y) : ℂ) := by
  simp_rw [← B.sum_natural_weight]
  rw [Finset.sum_comm]
  have hsub := B.sum_natural_subgroup Y
  simp_rw [hsub]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_comm, Finset.filter_filter]
  have hf : (B.dualCode (univ.filter (· ∈ Y))).filter (fun x' => hammingNorm x' = k) =
      univ.filter (fun a => hammingNorm a = k ∧ a ∈ B.dualCode (univ.filter (· ∈ Y))) := by
    ext a
    simp [and_comm]
  rw [hf]

/-- **Original Theorem 6.3 (MacWilliams identities).** In terms of the weight
distributions `A_i` of `Y` and `A'_k` of `Y^⊥`: `|Y| A'_k = ∑_i A_i K_k(i)`. -/
theorem macWilliams (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)] (k : ℕ) :
    ((univ.filter (· ∈ Y)).card : ℤ) *
        ((B.dualCode (univ.filter (· ∈ Y))).filter (fun x' => hammingNorm x' = k)).card =
      ∑ i ∈ range (Fintype.card ι + 1),
        ((univ.filter (fun y => y ∈ Y ∧ hammingNorm y = i)).card : ℤ) *
          krawtchouk (Fintype.card ι) (Fintype.card F) k i := by
  have h := B.card_mul_dual_weight Y k
  rw [← Finset.sum_fiberwise_of_maps_to (g := hammingNorm) (t := range (Fintype.card ι + 1))
    (fun y _ => Finset.mem_range.mpr (Nat.lt_succ_of_le hammingNorm_le_card_fintype))] at h
  have h' : ∀ i ∈ range (Fintype.card ι + 1),
      ∑ y ∈ (univ.filter (· ∈ Y)).filter (fun y => hammingNorm y = i),
        (krawtchouk (Fintype.card ι) (Fintype.card F) k (hammingNorm y) : ℂ) =
      ((univ.filter (fun y => y ∈ Y ∧ hammingNorm y = i)).card : ℂ) *
        (krawtchouk (Fintype.card ι) (Fintype.card F) k i : ℂ) := by
    intro i _
    rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2],
      Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  rw [Finset.sum_congr rfl h'] at h
  exact_mod_cast h

end InnerProduct

/-- The standard inner product `⟨a, b⟩ = exp(2πi ab / N)` on `ZMod N`. -/
noncomputable def zmodInnerProduct (N : ℕ) [NeZero N] : InnerProduct (ZMod N) where
  pair a := ZMod.stdAddChar.mulShift a
  symm a b := by simp only [AddChar.mulShift_apply, mul_comm]
  nondegenerate a ha := by
    refine ⟨1, ?_⟩
    simp only [AddChar.mulShift_apply, mul_one]
    intro h
    exact ha (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm))

end Delsarte.Hamming
