module
public import Delsarte.Hamming.LPBound

@[expose] public section

/-!
# Orthogonal arrays are the designs of the Hamming scheme (original Theorem 4.4)

A code `Y ⊆ F^n` is an *orthogonal array of strength `τ`* (Rao) when, for every
set `L` of `τ` coordinates, every pattern of symbols on `L` occurs in exactly
`|Y| / q^τ` codewords. Original Theorem 4.4 states that this happens exactly when
`Y` is a `T`-design of `H(n, q)` for `T = {1, …, τ}`.

The proof uses the tensor idempotents `E_S` of `Delsarte.Hamming.Spectrum`. The
averaging operator over the coordinates outside `L` is `U_L = ∑_{S ⊆ L} E_S`; the
orthogonal-array condition on `L` says `U_L χ_Y = E_∅ χ_Y`, and the design condition
says `E_j χ_Y = 0` for `1 ≤ j ≤ τ`. The two are linked by `E_S E_{|S|} = E_S` and by
`E_S U_L = E_S` for `S ⊆ L`.
-/

namespace Delsarte.Hamming
open Finset
open scoped Matrix

section

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]

/-- The number of codewords that agree with `x` on the coordinates in `L`. -/
def agreeCount (Y : Finset (ι → F)) (L : Finset ι) (x : ι → F) : ℕ :=
  (Y.filter fun y => ∀ t ∈ L, y t = x t).card

/-- An orthogonal array of strength `τ` and index `λ = |Y| / q^τ` (without repeated
rows): on every `τ` coordinates, every pattern occurs equally often. -/
def IsOrthogonalArray (Y : Finset (ι → F)) (τ : ℕ) : Prop :=
  ∀ L : Finset ι, L.card = τ → ∀ x : ι → F,
    agreeCount Y L x * Fintype.card F ^ τ = Y.card

/-- The averaging operator over the coordinates outside `L`. -/
noncomputable def averaging (L : Finset ι) : Matrix (ι → F) (ι → F) ℝ :=
  Matrix.of fun x y => ∏ t, if t ∈ L then (if x t = y t then 1 else 0)
    else (Fintype.card F : ℝ)⁻¹

/-- `U_L = ∑_{S ⊆ L} E_S`. -/
theorem averaging_eq_sum (L : Finset ι) :
    averaging (F := F) L = ∑ S ∈ L.powerset, tensorIdempotent S := by
  ext x y
  rw [Matrix.sum_apply]
  have h := sum_prod_ite (R := ℝ)
    (fun t => if t ∈ L then (if x t = y t then 1 else 0) - (Fintype.card F : ℝ)⁻¹ else 0)
    (fun _ => (Fintype.card F : ℝ)⁻¹)
  have hL : ∀ S : Finset ι, (∏ t, if t ∈ S then
      (if t ∈ L then (if x t = y t then 1 else 0) - (Fintype.card F : ℝ)⁻¹ else 0)
      else (Fintype.card F : ℝ)⁻¹) =
      if S ⊆ L then tensorIdempotent S x y else 0 := by
    intro S
    split_ifs with hS
    · refine Finset.prod_congr rfl fun t _ => ?_
      by_cases ht : t ∈ S
      · simp [ht, hS ht, factor]
      · simp [ht, factor]
    · obtain ⟨t, htS, htL⟩ := Finset.not_subset.mp hS
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [htS, htL])
  simp_rw [hL] at h
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero] at h
  have hfilter : (univ.filter fun S : Finset ι => S ⊆ L) = L.powerset := by
    ext S
    simp
  rw [hfilter] at h
  rw [h]
  simp only [averaging, Matrix.of_apply]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases ht : t ∈ L <;> simp [ht]

/-- The averaging operator applied to a characteristic vector counts agreements. -/
theorem averaging_mulVec_apply (Y : Finset (ι → F)) (L : Finset ι) (x : ι → F) :
    (averaging L *ᵥ characteristic Y) x =
      ((Fintype.card F : ℝ)⁻¹) ^ Lᶜ.card * agreeCount Y L x := by
  have h : ∀ y : ι → F, averaging L x y =
      ((Fintype.card F : ℝ)⁻¹) ^ Lᶜ.card * (if ∀ t ∈ L, y t = x t then 1 else 0) := by
    intro y
    rw [averaging, Matrix.of_apply, ← Finset.prod_mul_prod_compl L]
    have h₁ : ∏ t ∈ L, (if t ∈ L then (if x t = y t then (1 : ℝ) else 0)
        else (Fintype.card F : ℝ)⁻¹) = if ∀ t ∈ L, y t = x t then 1 else 0 := by
      rw [Finset.prod_ite_of_true (fun t ht => ht), Finset.prod_boole]
      have e : (∀ t ∈ L, x t = y t) ↔ (∀ t ∈ L, y t = x t) :=
        ⟨fun h t ht => (h t ht).symm, fun h t ht => (h t ht).symm⟩
      simp only [e]
    have h₂ : ∏ t ∈ Lᶜ, (if t ∈ L then (if x t = y t then (1 : ℝ) else 0)
        else (Fintype.card F : ℝ)⁻¹) = ((Fintype.card F : ℝ)⁻¹) ^ Lᶜ.card := by
      rw [Finset.prod_ite_of_false (fun t ht => Finset.mem_compl.mp ht), Finset.prod_const]
    rw [h₁, h₂, mul_comm]
  simp only [Matrix.mulVec, dotProduct, characteristic, h, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_comm, agreeCount]

/-- `E_∅ = J / q^n`, so `E_∅ χ_Y` is the constant `|Y| / q^n`. -/
theorem tensorIdempotent_empty_mulVec_apply (Y : Finset (ι → F)) (x : ι → F) :
    (tensorIdempotent ∅ *ᵥ characteristic Y) x =
      ((Fintype.card F : ℝ)⁻¹) ^ Fintype.card ι * Y.card := by
  simp only [Matrix.mulVec, dotProduct, tensorIdempotent, Matrix.of_apply, factor,
    Finset.notMem_empty, ↓reduceIte, Finset.prod_const, Finset.card_univ, characteristic,
    mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr
  ext y
  simp

/-- `E_S E_{|S|} = E_S`. -/
theorem tensorIdempotent_mul_idempotent [Nonempty F] (S : Finset ι) :
    tensorIdempotent (F := F) S * idempotent (cardIndex S) = tensorIdempotent S := by
  rw [idempotent, Finset.mul_sum]
  simp_rw [tensorIdempotent_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- `E_S U_L = E_S` for `S ⊆ L`. -/
theorem tensorIdempotent_mul_averaging [Nonempty F] {S L : Finset ι} (h : S ⊆ L) :
    tensorIdempotent (F := F) S * averaging L = tensorIdempotent S := by
  rw [averaging_eq_sum, Finset.mul_sum]
  simp_rw [tensorIdempotent_mul]
  rw [Finset.sum_ite_eq]
  simp [h]

/-- The `T`-design index set `T = {1, …, τ}` of original (4.14). -/
def strengthSet (τ : ℕ) : Finset (Fin (Fintype.card ι + 1)) :=
  univ.filter fun j => 1 ≤ j.val ∧ j.val ≤ τ

variable [Nontrivial F]

/-- **Original Theorem 4.4.** For `τ ≤ n`, a nonempty code is a `{1, …, τ}`-design
of `H(n, q)` if and only if it is an orthogonal array of strength `τ`. -/
theorem isDesign_iff_isOrthogonalArray (Y : Finset (ι → F)) (hY : Y.Nonempty) (τ : ℕ)
    (hτ : τ ≤ Fintype.card ι) :
    (scheme (ι := ι) (F := F)).IsDesign (spectralData ι F).toSpectralData Y
      (strengthSet τ) ↔ IsOrthogonalArray Y τ := by
  rw [AssociationScheme.isDesign_iff_projection _ _ _ hY]
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro hdes L hL x
    -- every `E_S χ` with `∅ ≠ S ⊆ L` vanishes
    have hS : ∀ S ∈ L.powerset, S ≠ ∅ → tensorIdempotent S *ᵥ characteristic Y = 0 := by
      intro S hSL hne
      have hSL' := Finset.mem_powerset.mp hSL
      have hmem : cardIndex S ∈ strengthSet (ι := ι) τ := by
        simp only [strengthSet, Finset.mem_filter, Finset.mem_univ, true_and, cardIndex]
        exact ⟨Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hne),
          hL ▸ Finset.card_le_card hSL'⟩
      have := hdes _ hmem
      rw [← tensorIdempotent_mul_idempotent S, ← Matrix.mulVec_mulVec]
      exact (congrArg _ this).trans (Matrix.mulVec_zero _)
    have hU : averaging L *ᵥ characteristic Y = tensorIdempotent ∅ *ᵥ characteristic Y := by
      rw [averaging_eq_sum, Matrix.sum_mulVec,
        ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset L)]
      rw [Finset.sum_eq_zero fun S hS' => hS S (Finset.mem_of_mem_erase hS')
        (Finset.ne_of_mem_erase hS'), add_zero]
    have hx := congrFun hU x
    rw [averaging_mulVec_apply, tensorIdempotent_empty_mulVec_apply] at hx
    have hcard : Lᶜ.card + τ = Fintype.card ι := by
      rw [Finset.card_compl, hL, Nat.sub_add_cancel (hL ▸ hτ)]
    rw [← hcard, pow_add] at hx
    have hne : ((Fintype.card F : ℝ)⁻¹) ^ Lᶜ.card ≠ 0 := pow_ne_zero _ (inv_ne_zero hq)
    have hx' : (agreeCount Y L x : ℝ) = ((Fintype.card F : ℝ)⁻¹) ^ τ * Y.card := by
      rw [mul_assoc] at hx
      exact mul_left_cancel₀ hne hx
    have : ((agreeCount Y L x * Fintype.card F ^ τ : ℕ) : ℝ) = (Y.card : ℝ) := by
      push_cast
      rw [hx', inv_pow, mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq), one_mul]
    exact_mod_cast this
  · intro hoa j hj
    simp only [strengthSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    change idempotent j *ᵥ characteristic Y = 0
    rw [idempotent, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cardIndex, Fin.ext_iff] at hS
    -- choose `L ⊇ S` with `|L| = τ`
    obtain ⟨L, hSL, hL⟩ := Finset.exists_superset_card_eq (s := S) (n := τ)
      (by rw [hS]; exact hj.2) (by simpa using hτ)
    have hU : averaging L *ᵥ characteristic Y = tensorIdempotent ∅ *ᵥ characteristic Y := by
      funext x
      rw [averaging_mulVec_apply, tensorIdempotent_empty_mulVec_apply]
      have hx := hoa L hL x
      have hcard : Lᶜ.card + τ = Fintype.card ι := by
        rw [Finset.card_compl, hL, Nat.sub_add_cancel (hL ▸ hτ)]
      have hx' : (agreeCount Y L x : ℝ) * (Fintype.card F : ℝ) ^ τ = Y.card := by
        exact_mod_cast hx
      have hinv : ((Fintype.card F : ℝ)⁻¹) ^ τ * (Fintype.card F : ℝ) ^ τ = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hq)]
      rw [← hcard, pow_add, ← hx']
      linear_combination (-(((Fintype.card F : ℝ)⁻¹) ^ Lᶜ.card * (agreeCount Y L x : ℝ))) * hinv
    have hSne : S ≠ ∅ := by
      intro h
      rw [h, Finset.card_empty] at hS
      omega
    calc tensorIdempotent S *ᵥ characteristic Y
        = (tensorIdempotent S * averaging L) *ᵥ characteristic Y := by
          rw [tensorIdempotent_mul_averaging hSL]
      _ = (tensorIdempotent S * tensorIdempotent ∅) *ᵥ characteristic Y := by
          rw [← Matrix.mulVec_mulVec, hU, Matrix.mulVec_mulVec]
      _ = 0 := by simp [tensorIdempotent_mul, hSne]

end

end Delsarte.Hamming
