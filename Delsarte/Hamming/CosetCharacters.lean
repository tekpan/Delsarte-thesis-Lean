module
public import Delsarte.Hamming.Cosets

@[expose] public section

/-!
# The character matrix of an additive code (original Theorems 6.7 and 6.12)

Let `Y` be an additive code in `F^n` and `Y^⊥` its dual. For a word `x`, the vector
`ω_x = (⟨y, x⟩)_{y ∈ Y}` is a column of the character matrix `Ω` of `Y`. It depends
only on the coset of `x` modulo `Y^⊥`.

**Theorem 6.7.** A matrix on `Y` whose entries depend only on the weight,
`E(y, y') = α(w(y - y'))`, has every `ω_x` as an eigenvector. The eigenvalue is
`δ(x) = Σ_{u ∈ Y} α(w(u)) ⟨u, x⟩`, which Corollary 6.8 writes through the weight
distribution of the coset. Moreover `E = q^{-n} Σ_x δ(x) ω_x ω_x^†`. Grouping the
words `x` by cosets of `Y^⊥` gives the thesis's form `E = m^{-1} Ω Λ Ω^†`, with one
column per coset.

**Theorem 6.12.** The rows of `G_k = [H_0, …, H_k]`, the restriction of the
characters `y ↦ ⟨y, ·⟩` to words of weight at most `k`, are linearly independent
exactly when every word is within distance `k` of `Y^⊥`. So the smallest such `k` is
the covering radius (true external distance) of `Y^⊥`.
-/

namespace Delsarte.Hamming.InnerProduct
open Finset

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] (B : InnerProduct F)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
/-- The natural product is multiplicative in its first argument. -/
theorem natural_add_left (a b x : ι → F) :
    B.natural (a + b) x = B.natural a x * B.natural b x := by
  rw [B.natural_comm, B.natural_add_right, B.natural_comm x, B.natural_comm x]

omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
/-- `⟨-a, x⟩ ⟨a, x⟩ = 1`. -/
theorem natural_neg_mul (a x : ι → F) : B.natural (-a) x * B.natural a x = 1 := by
  rw [← B.natural_add_left, neg_add_cancel, B.natural_comm, B.natural_zero_right]

omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
/-- `⟨a, -x⟩ ⟨a, x⟩ = 1`. -/
theorem natural_neg_right_mul (a x : ι → F) : B.natural a (-x) * B.natural a x = 1 := by
  rw [← B.natural_add_right, neg_add_cancel, B.natural_zero_right]

omit [Fintype F] [DecidableEq ι] in
/-- The weight is invariant under negation. -/
theorem hammingNorm_neg' (u : ι → F) : hammingNorm (-u) = hammingNorm u := by
  simp [hammingNorm]

/-- The columns of the character matrix only depend on cosets of the dual code:
`⟨y, x + z⟩ = ⟨y, x⟩` for `y ∈ Y` and `z ∈ Y^⊥`. -/
theorem natural_add_dual (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]
    {y : ι → F} (hy : y ∈ Y) (x : ι → F) {z : ι → F}
    (hz : z ∈ B.dualCode (univ.filter (· ∈ Y))) :
    B.natural y (x + z) = B.natural y x := by
  simp only [dualCode, mem_filter, mem_univ, true_and] at hz
  rw [B.natural_add_right, hz y (by simpa using hy), mul_one]

/-- Column orthogonality of the character matrix:
`Σ_{y ∈ Y} ⟨y, x⟩ ⟨-y, x'⟩ = |Y|` if `x - x' ∈ Y^⊥` and `0` otherwise. -/
theorem sum_natural_mul_natural_neg (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]
    (x x' : ι → F) :
    ∑ y ∈ univ.filter (· ∈ Y), B.natural y x * B.natural y (-x') =
      if x - x' ∈ B.dualCode (univ.filter (· ∈ Y)) then ((univ.filter (· ∈ Y)).card : ℂ)
      else 0 := by
  simp_rw [← B.natural_add_right, ← sub_eq_add_neg]
  exact B.sum_natural_subgroup Y (x - x')

/-- The eigenvalue `δ(x) = Σ_{u ∈ Y} α(w(u)) ⟨u, x⟩` of a weight matrix on `Y`. -/
noncomputable def charEigenvalue (Y : Finset (ι → F)) (f : ℕ → ℂ) (x : ι → F) : ℂ :=
  ∑ u ∈ Y, f (hammingNorm u) * B.natural u x

/-- **Original Theorem 6.7, eigenvectors.** For an additive code `Y` and any function
`α` of the weight, the column `ω_x = (⟨y, x⟩)_y` of the character matrix is an
eigenvector of `E(y, y') = α(w(y - y'))`, with eigenvalue `δ(x)`. -/
theorem weightMatrix_mul_natural (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]
    (f : ℕ → ℂ) (x : ι → F) {y : ι → F} (hy : y ∈ Y) :
    ∑ y' ∈ univ.filter (· ∈ Y), f (hammingNorm (y - y')) * B.natural y' x =
      B.charEigenvalue (univ.filter (· ∈ Y)) f x * B.natural y x := by
  -- substitute `y' = y - u`, then `u ↦ -u`
  have h1 : ∑ y' ∈ univ.filter (· ∈ Y), f (hammingNorm (y - y')) * B.natural y' x =
      ∑ u ∈ univ.filter (· ∈ Y), f (hammingNorm u) * B.natural (y - u) x := by
    refine sum_nbij' (fun y' => y - y') (fun u => y - u) ?_ ?_ ?_ ?_ ?_
    · intro y' hy'; simp only [mem_filter, mem_univ, true_and] at hy' ⊢
      exact Y.sub_mem hy hy'
    · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact Y.sub_mem hy hu
    · intro y' _; exact sub_sub_cancel y y'
    · intro u _; exact sub_sub_cancel y u
    · intro y' _; simp only [sub_sub_cancel]
  have h2 : ∑ u ∈ univ.filter (· ∈ Y), f (hammingNorm u) * B.natural (-u) x =
      B.charEigenvalue (univ.filter (· ∈ Y)) f x := by
    refine sum_nbij' (fun u => -u) (fun u => -u) ?_ ?_ ?_ ?_ ?_
    · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact Y.neg_mem hu
    · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact Y.neg_mem hu
    · intro u _; exact neg_neg u
    · intro u _; exact neg_neg u
    · intro u _
      simp only [hammingNorm_neg']
  rw [h1, ← h2, Finset.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [sub_eq_add_neg, B.natural_add_left]
  ring

/-- **Original Theorem 6.7, spectral decomposition.** For an additive code `Y` and any
function `α` of the weight, `α(w(y - y')) = q^{-n} Σ_x δ(x) ⟨y, x⟩ ⟨-y', x⟩` for
`y, y' ∈ Y`: the matrix `E^{(α)}` is diagonalized by the character matrix. -/
theorem weightMatrix_eq_sum (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]
    (f : ℕ → ℂ) {y y' : ι → F} (hy : y ∈ Y) (hy' : y' ∈ Y) :
    f (hammingNorm (y - y')) = ((Fintype.card F : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ x : ι → F, B.charEigenvalue (univ.filter (· ∈ Y)) f x *
        B.natural y x * B.natural (-y') x := by
  have hq : ((Fintype.card F : ℂ) ^ Fintype.card ι) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  rw [eq_inv_mul_iff_mul_eq₀ hq]
  simp only [charEigenvalue, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ u, ∑ x : ι → F, f (hammingNorm u) * B.natural u x * B.natural y x *
      B.natural (-y') x = f (hammingNorm u) *
        (if u + y + -y' = 0 then (Fintype.card F : ℂ) ^ Fintype.card ι else 0) := by
    intro u
    rw [← B.sum_natural, Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [B.natural_add_left, B.natural_add_left]
    ring
  simp only [hterm, mul_ite, mul_zero]
  have hcond : ∀ u, (u + y + -y' = 0) ↔ (y' - y = u) := fun u => by
    constructor
    · intro h
      calc y' - y = u + y + -y' + y' - y := by rw [h, zero_add]
        _ = u := by abel
    · intro h; rw [← h]; abel
  simp only [hcond]
  rw [Finset.sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and, Y.sub_mem hy' hy, ↓reduceIte]
  rw [show y' - y = -(y - y') by abel, hammingNorm_neg', mul_comm]

/-- The eigenvalue `δ(x)` only depends on the coset of `x` modulo `Y^⊥`. -/
theorem charEigenvalue_add_dual (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]
    (f : ℕ → ℂ) (x : ι → F) {z : ι → F}
    (hz : z ∈ B.dualCode (univ.filter (· ∈ Y))) :
    B.charEigenvalue (univ.filter (· ∈ Y)) f (x + z) =
      B.charEigenvalue (univ.filter (· ∈ Y)) f x := by
  refine sum_congr rfl fun u hu => ?_
  rw [B.natural_add_dual Y (by simpa using hu) x hz]

/-- **Original Theorem 6.7, coset form (6.13).** Let `R` contain exactly one word of
each coset of `Y^⊥`; these are the columns of the character matrix `Ω`, `m = |Y|` of
them. Then `α(w(y - y')) = m⁻¹ Σ_{r ∈ R} δ(r) ⟨y, r⟩ ⟨-y', r⟩` for `y, y' ∈ Y`, that
is, `E^{(α)} = m⁻¹ Ω Λ^{(α)} Ω^†`, where by Corollary 6.8 the eigenvalue `δ(r)` is
`|Y| Σ_k α_k v_k` for the weight distribution `v` of the coset of `r`. -/
theorem weightMatrix_eq_sum_cosets (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]
    (f : ℕ → ℂ) (R : Finset (ι → F))
    (hR : ∀ x, ∃! r, r ∈ R ∧ x - r ∈ B.dualCode (univ.filter (· ∈ Y)))
    {y y' : ι → F} (hy : y ∈ Y) (hy' : y' ∈ Y) :
    f (hammingNorm (y - y')) = ((univ.filter (· ∈ Y)).card : ℂ)⁻¹ *
      ∑ r ∈ R, B.charEigenvalue (univ.filter (· ∈ Y)) f r *
        B.natural y r * B.natural (-y') r := by
  set D := B.dualCode (univ.filter (· ∈ Y))
  set g : (ι → F) → ℂ := fun x => B.charEigenvalue (univ.filter (· ∈ Y)) f x *
    B.natural y x * B.natural (-y') x with hg
  have hginv : ∀ x z, z ∈ D → g (x + z) = g x := by
    intro x z hz
    simp only [hg]
    rw [B.charEigenvalue_add_dual Y f x hz, B.natural_add_dual Y hy x hz,
      B.natural_add_dual Y (Y.neg_mem hy') x hz]
  have hsum : ∑ x : ι → F, g x = (D.card : ℂ) * ∑ r ∈ R, g r := by
    have hprod : ∑ x : ι → F, g x = ∑ p ∈ R ×ˢ D, g (p.1 + p.2) := by
      symm
      refine sum_bij (fun p _ => p.1 + p.2) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro p hp p' hp' h
        simp only [mem_product] at hp hp'
        have h1 : p.1 + p.2 - p.1 ∈ D := by simpa using hp.2
        have h2 : p.1 + p.2 - p'.1 ∈ D := by rw [h]; simpa using hp'.2
        have heq := (hR (p.1 + p.2)).unique ⟨hp.1, h1⟩ ⟨hp'.1, h2⟩
        refine Prod.ext heq ?_
        have := h
        rw [heq] at this
        exact add_left_cancel this
      · intro x _
        obtain ⟨r, ⟨hr, hxr⟩, -⟩ := hR x
        exact ⟨(r, x - r), mem_product.mpr ⟨hr, hxr⟩, by simp⟩
    rw [hprod, sum_product, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_congr rfl fun z hz => hginv r z hz, sum_const, nsmul_eq_mul]
  have hcard := B.card_mul_card_dual Y
  have hq : ((Fintype.card F : ℂ) ^ Fintype.card ι) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  have hm : ((univ.filter (· ∈ Y)).card : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨0, by simp [Y.zero_mem]⟩).ne'
  rw [B.weightMatrix_eq_sum Y f hy hy', hsum]
  have hcard' : ((univ.filter (· ∈ Y)).card : ℂ) * (D.card : ℂ) =
      (Fintype.card F : ℂ) ^ Fintype.card ι := by exact_mod_cast hcard
  have hD : (D.card : ℂ) ≠ 0 := fun h => hq (by rw [← hcard', h, mul_zero])
  rw [← hcard']
  field_simp

omit [Fintype F] [DecidableEq ι] in
/-- `d(x, z) = w(x - z)`. -/
theorem hammingDist_eq_norm_sub (x z : ι → F) : hammingDist x z = hammingNorm (x - z) := by
  rw [hammingDist_eq_hammingNorm, show -x + z = -(x - z) by abel, hammingNorm_neg']

/-- **Original Theorem 6.12.** For an additive code `Y`, the rows `y ↦ (⟨y, x⟩)_{w(x) ≤ k}`
of `G_k = [H_0, …, H_k]` are linearly independent if and only if every word lies within
distance `k` of the dual code `Y^⊥`. Hence the smallest such `k` is the covering radius
(true external distance) of `Y^⊥`. -/
theorem linearIndependent_rows_iff (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]
    (k : ℕ) :
    LinearIndependent ℂ (fun y : {y : ι → F // y ∈ Y} =>
        fun x : {x : ι → F // hammingNorm x ≤ k} => B.natural y.1 x.1) ↔
      ∀ x : ι → F, ∃ z ∈ B.dualCode (univ.filter (· ∈ Y)), hammingDist x z ≤ k := by
  set D := B.dualCode (univ.filter (· ∈ Y))
  have hneg : ∀ {z}, z ∈ D → -z ∈ D := fun {z} hz =>
    (B.mem_dualSubgroup _ _).mp ((B.dualSubgroup _).neg_mem ((B.mem_dualSubgroup _ _).mpr hz))
  have hsub : ∀ (g : (ι → F) → ℂ), ∑ y : {y : ι → F // y ∈ Y}, g y.1 =
      ∑ y ∈ univ.filter (· ∈ Y), g y := fun g =>
    (Finset.sum_subtype (univ.filter (· ∈ Y)) (p := (· ∈ Y)) (by simp) g).symm
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hind
    by_contra hcov
    push Not at hcov
    obtain ⟨x₀, hx₀⟩ := hcov
    have hzero := hind (fun y => B.natural y.1 (-x₀)) (by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hsub (fun y => B.natural y (-x₀) * B.natural y x.1)]
      simp_rw [← B.natural_add_right]
      rw [B.sum_natural_subgroup Y, ite_eq_right_iff.mpr]
      intro hD
      have hz : -(-x₀ + x.1) ∈ D := hneg hD
      have := hx₀ _ hz
      rw [hammingDist_eq_norm_sub, show x₀ - -(-x₀ + x.1) = x.1 by abel] at this
      exact absurd x.2 (not_le.mpr this)) ⟨0, Y.zero_mem⟩
    exact one_ne_zero ((show B.natural 0 (-x₀) = 1 by
      rw [B.natural_comm, B.natural_zero_right]).symm.trans hzero)
  · intro hcov c hc
    have hS : ∀ x : ι → F, ∑ y : {y : ι → F // y ∈ Y}, c y * B.natural y.1 x = 0 := by
      intro x
      obtain ⟨z, hz, hdist⟩ := hcov x
      have h := congrFun hc ⟨x - z, by rwa [← hammingDist_eq_norm_sub]⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [← h]
      refine sum_congr rfl fun y _ => ?_
      rw [sub_eq_add_neg, B.natural_add_dual Y y.2 x (hneg hz)]
    intro y₀
    have hq : ((Fintype.card F : ℂ) ^ Fintype.card ι) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
    have hcalc : ∑ x : ι → F, (∑ y : {y : ι → F // y ∈ Y}, c y * B.natural y.1 x) *
        B.natural (-y₀.1) x = (Fintype.card F : ℂ) ^ Fintype.card ι * c y₀ := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ y : {y : ι → F // y ∈ Y}, ∑ x : ι → F,
          c y * B.natural y.1 x * B.natural (-y₀.1) x =
            c y * (if y.1 + -y₀.1 = 0 then (Fintype.card F : ℂ) ^ Fintype.card ι else 0) := by
        intro y
        rw [← B.sum_natural, Finset.mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [B.natural_add_left]
        ring
      simp only [hterm]
      rw [Finset.sum_eq_single y₀]
      · simp [mul_comm]
      · intro y _ hy
        have : y.1 + -y₀.1 ≠ 0 := fun h =>
          hy (Subtype.ext (by rw [← sub_eq_add_neg, sub_eq_zero] at h; exact h))
        simp [this]
      · simp
    simp only [hS, zero_mul, sum_const_zero] at hcalc
    exact (mul_eq_zero.mp hcalc.symm).resolve_left hq

end Delsarte.Hamming.InnerProduct
