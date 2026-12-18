module
public import Delsarte.Perfect.Lloyd
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# The Lloyd polynomial and its zeros

The Lloyd number `Ψ_e(i) = ∑_{j ≤ e} K_j(i)` is the value at `i` of a rational
polynomial of degree `e` with leading coefficient `(-q)^e / e!`. When `e` distinct
integers in `[0, n]` are zeros of `Ψ_e`, the polynomial is that leading coefficient
times `∏ (X - w)`. Evaluating at `0`, `1` and `n` gives the product identities used in
the nonexistence proofs:

* `q^e ∏ w = e! ∑_{j ≤ e} (n choose j)(q - 1)^j`,
* `q^e ∏ (w - 1) = (q - 1)^e (n - 1)(n - 2)⋯(n - e)`,
* `q^e ∏ (n - w) = (n - 1)(n - 2)⋯(n - e)`.
-/

open Finset Polynomial

namespace Delsarte.Perfect

open Delsarte.Hamming

/-- The binomial polynomial `p (p - 1) ⋯ (p - a + 1) / a!`. -/
noncomputable def binomPoly (a : ℕ) (p : ℚ[X]) : ℚ[X] :=
  C ((a.factorial : ℚ)⁻¹) * (descPochhammer ℚ a).comp p

theorem eval_binomPoly_X (a i : ℕ) : (binomPoly a X).eval (i : ℚ) = i.choose a := by
  simp only [binomPoly, eval_mul, eval_C, eval_comp, eval_X,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem eval_binomPoly_sub (a n i : ℕ) (h : i ≤ n) :
    (binomPoly a (C (n : ℚ) - X)).eval (i : ℚ) = (n - i).choose a := by
  have : (n : ℚ) - i = ((n - i : ℕ) : ℚ) := by push_cast [h]; ring
  simp only [binomPoly, eval_mul, eval_C, eval_comp, eval_sub, eval_X, this,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem natDegree_binomPoly_X (a : ℕ) : (binomPoly a X).natDegree ≤ a := by
  unfold binomPoly
  rw [comp_X]
  exact (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℚ a).le

theorem coeff_binomPoly_X (a : ℕ) : (binomPoly a X).coeff a = (a.factorial : ℚ)⁻¹ := by
  unfold binomPoly
  rw [comp_X, coeff_C_mul]
  have h := (monic_descPochhammer ℚ a).leadingCoeff
  rw [leadingCoeff, descPochhammer_natDegree] at h
  rw [h, mul_one]

theorem natDegree_sub_X (n : ℕ) : (C (n : ℚ) - X).natDegree = 1 := by
  rw [sub_eq_neg_add, natDegree_add_C, natDegree_neg, natDegree_X]

theorem natDegree_binomPoly_sub (a n : ℕ) : (binomPoly a (C (n : ℚ) - X)).natDegree ≤ a := by
  unfold binomPoly
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  rw [descPochhammer_natDegree, natDegree_sub_X, mul_one]

theorem coeff_binomPoly_sub (a n : ℕ) :
    (binomPoly a (C (n : ℚ) - X)).coeff a = (-1) ^ a * (a.factorial : ℚ)⁻¹ := by
  unfold binomPoly
  rw [coeff_C_mul]
  have h := coeff_comp_degree_mul_degree (p := descPochhammer ℚ a) (q := C (n : ℚ) - X)
    (by rw [natDegree_sub_X]; exact one_ne_zero)
  rw [descPochhammer_natDegree, natDegree_sub_X, mul_one] at h
  rw [h, (monic_descPochhammer ℚ a).leadingCoeff, one_mul]
  have hl : (C (n : ℚ) - X).leadingCoeff = -1 := by
    rw [leadingCoeff, natDegree_sub_X]
    simp
  rw [hl]
  ring

/-- The Krawtchouk polynomial `K_j(x)` for length `n` and alphabet size `q`. -/
noncomputable def kPoly (n q j : ℕ) : ℚ[X] :=
  ∑ p ∈ antidiagonal j, C ((-1 : ℚ) ^ p.1 * ((q : ℚ) - 1) ^ p.2) *
    (binomPoly p.1 X * binomPoly p.2 (C (n : ℚ) - X))

theorem eval_kPoly (n q j i : ℕ) (h : i ≤ n) :
    (kPoly n q j).eval (i : ℚ) = krawtchouk n q j i := by
  simp only [kPoly, eval_finsetSum, eval_mul, eval_C, eval_binomPoly_X,
    eval_binomPoly_sub _ _ _ h, krawtchouk]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem natDegree_kPoly (n q j : ℕ) : (kPoly n q j).natDegree ≤ j := by
  unfold kPoly
  refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
  rw [mem_antidiagonal] at hp
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have := natDegree_binomPoly_X p.1
  have := natDegree_binomPoly_sub p.2 n
  omega

theorem coeff_kPoly (n q j : ℕ) :
    (kPoly n q j).coeff j = (-(q : ℚ)) ^ j * (j.factorial : ℚ)⁻¹ := by
  unfold kPoly
  rw [finsetSum_coeff]
  have hterm : ∀ p ∈ antidiagonal j, (C ((-1 : ℚ) ^ p.1 * ((q : ℚ) - 1) ^ p.2) *
      (binomPoly p.1 X * binomPoly p.2 (C (n : ℚ) - X))).coeff j =
      (-1) ^ j * (((q : ℚ) - 1) ^ p.2 * (j.choose p.1 : ℚ)) * (j.factorial : ℚ)⁻¹ := by
    intro p hp
    rw [mem_antidiagonal] at hp
    rw [coeff_C_mul, ← hp, coeff_mul_add_eq_of_natDegree_le (natDegree_binomPoly_X _)
      (natDegree_binomPoly_sub _ _), coeff_binomPoly_X, coeff_binomPoly_sub]
    have hc : ((p.1 + p.2).choose p.1 : ℚ) =
        ((p.1 + p.2).factorial : ℚ) / (p.1.factorial * p.2.factorial) := by
      rw [eq_div_iff (by positivity)]
      have h := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
      rw [← Nat.choose_symm_add] at h
      rw [← mul_assoc]
      exact_mod_cast h
    rw [hc, pow_add]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only
  have hq : ∑ k ∈ range j.succ, ((q : ℚ) - 1) ^ (j - k) * (j.choose k : ℚ) = (q : ℚ) ^ j := by
    have := add_pow (1 : ℚ) ((q : ℚ) - 1) j
    rw [show (1 : ℚ) + ((q : ℚ) - 1) = q by ring] at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hq]
  ring

/-- The Lloyd polynomial `Ψ_e(x) = ∑_{j ≤ e} K_j(x)`. -/
noncomputable def lloydPoly (n q e : ℕ) : ℚ[X] := ∑ j ∈ range (e + 1), kPoly n q j

theorem eval_lloydPoly (n q e i : ℕ) (h : i ≤ n) :
    (lloydPoly n q e).eval (i : ℚ) = lloydNum n q e i := by
  simp only [lloydPoly, eval_finsetSum, eval_kPoly _ _ _ _ h, lloydNum]
  push_cast
  rfl

theorem natDegree_lloydPoly (n q e : ℕ) : (lloydPoly n q e).natDegree ≤ e := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  exact (natDegree_kPoly n q j).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

theorem coeff_lloydPoly (n q e : ℕ) :
    (lloydPoly n q e).coeff e = (-(q : ℚ)) ^ e * (e.factorial : ℚ)⁻¹ := by
  unfold lloydPoly
  rw [finsetSum_coeff, Finset.sum_range_succ, coeff_kPoly]
  rw [Finset.sum_eq_zero fun j hj => coeff_eq_zero_of_natDegree_lt
    ((natDegree_kPoly n q j).trans_lt (Finset.mem_range.mp hj)), zero_add]

/-- `Ψ_e` has at most `e` zeros among the naturals `w ≤ n`. -/
theorem card_le_of_lloydNum_eq_zero {n q e : ℕ} (hq : q ≠ 0) (W : Finset ℕ)
    (hWn : ∀ w ∈ W, w ≤ n) (hroot : ∀ w ∈ W, lloydNum n q e w = 0) : W.card ≤ e := by
  set p := lloydPoly n q e
  have hlc : p.coeff e ≠ 0 := by
    rw [coeff_lloydPoly]
    have : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr this))
      (inv_ne_zero (by exact_mod_cast (Nat.factorial_pos e).ne'))
  have hp0 : p ≠ 0 := fun h => hlc (by rw [h, coeff_zero])
  set M : Multiset ℚ := W.val.map fun w : ℕ => (w : ℚ)
  have hMnd : M.Nodup := W.nodup.map fun a b h => by exact_mod_cast h
  have hMle : M ≤ p.roots := by
    rw [Multiset.le_iff_subset hMnd]
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    rw [mem_roots hp0, IsRoot, eval_lloydPoly n q e w (hWn w hw), hroot w hw]
    simp
  have h1 := Multiset.card_le_card hMle
  have h2 := card_roots' p
  have h3 : p.natDegree ≤ e := natDegree_lloydPoly n q e
  simp only [M, Multiset.card_map] at h1
  change W.card ≤ e
  rw [Finset.card_def]
  omega

/-- **Factorization of the Lloyd polynomial.** If `e` distinct naturals `w ≤ n` are
zeros of `Ψ_e`, then `Ψ_e = ((-q)^e / e!) ∏ (X - w)`. -/
theorem lloydPoly_eq_prod {n q e : ℕ} (hq : q ≠ 0) (W : Finset ℕ) (hW : W.card = e)
    (hWn : ∀ w ∈ W, w ≤ n) (hroot : ∀ w ∈ W, lloydNum n q e w = 0) :
    lloydPoly n q e = C ((-(q : ℚ)) ^ e * (e.factorial : ℚ)⁻¹) *
      ∏ w ∈ W, (X - C (w : ℚ)) := by
  set p := lloydPoly n q e
  have hlc : p.coeff e ≠ 0 := by
    rw [coeff_lloydPoly]
    have : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr this))
      (inv_ne_zero (by exact_mod_cast (Nat.factorial_pos e).ne'))
  have hdeg : p.natDegree = e :=
    le_antisymm (natDegree_lloydPoly n q e) (le_natDegree_of_ne_zero hlc)
  have hp0 : p ≠ 0 := fun h => hlc (by rw [h, coeff_zero])
  set M : Multiset ℚ := W.val.map fun w : ℕ => (w : ℚ)
  have hMnd : M.Nodup := W.nodup.map fun a b h => by exact_mod_cast h
  have hMle : M ≤ p.roots := by
    rw [Multiset.le_iff_subset hMnd]
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    rw [mem_roots hp0, IsRoot, eval_lloydPoly n q e w (hWn w hw), hroot w hw]
    simp
  have hMcard : M.card = e := by simp [M, hW]
  have hroots : p.roots = M :=
    (Multiset.eq_of_le_of_card_le hMle (by rw [hMcard, ← hdeg]; exact card_roots' p)).symm
  have hfact := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := p) (by rw [hroots, hMcard, hdeg])
  rw [hroots] at hfact
  rw [← hfact, leadingCoeff, hdeg, coeff_lloydPoly]
  congr 1
  rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

/-- The values of `Ψ_e` at a natural `i ≤ n` in terms of its zeros. -/
theorem lloydNum_eq_prod {n q e : ℕ} (hq : q ≠ 0) (W : Finset ℕ) (hW : W.card = e)
    (hWn : ∀ w ∈ W, w ≤ n) (hroot : ∀ w ∈ W, lloydNum n q e w = 0) {i : ℕ} (hi : i ≤ n) :
    (lloydNum n q e i : ℚ) =
      (-(q : ℚ)) ^ e * (e.factorial : ℚ)⁻¹ * ∏ w ∈ W, ((i : ℚ) - w) := by
  rw [← eval_lloydPoly n q e i hi, lloydPoly_eq_prod hq W hW hWn hroot]
  simp [eval_prod]

theorem lloydNum_zero (n q e : ℕ) :
    lloydNum n q e 0 = ∑ j ∈ range (e + 1), ((q : ℤ) - 1) ^ j * (n.choose j : ℤ) := by
  simp [lloydNum, krawtchouk_zero_right]

theorem krawtchouk_self (n q j : ℕ) : krawtchouk n q j n = (-1) ^ j * (n.choose j : ℤ) := by
  unfold krawtchouk
  rw [Finset.sum_eq_single (j, 0)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have hb : b ≠ 0 := by
      intro h
      subst h
      simp only [mem_antidiagonal, add_zero] at hab
      exact hne (by rw [hab])
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb)]
  · simp

theorem lloydNum_self (n q e : ℕ) :
    lloydNum (n + 1) q e (n + 1) = (-1) ^ e * (n.choose e : ℤ) := by
  simp only [lloydNum, krawtchouk_self]
  exact Int.alternating_sum_range_choose_eq_choose

theorem krawtchouk_one_right (n q j : ℕ) :
    krawtchouk (n + 1) q (j + 1) 1 =
      ((q : ℤ) - 1) ^ (j + 1) * (n.choose (j + 1) : ℤ) - ((q : ℤ) - 1) ^ j * (n.choose j : ℤ) := by
  unfold krawtchouk
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp
    ring
  · intro k _
    simp [Nat.choose_eq_zero_of_lt (show 1 < k + 1 + 1 by omega)]

theorem lloydNum_one (n q e : ℕ) :
    lloydNum (n + 1) q e 1 = ((q : ℤ) - 1) ^ e * (n.choose e : ℤ) := by
  induction e with
  | zero => simp [lloydNum]
  | succ e ih =>
    rw [lloydNum, Finset.sum_range_succ, ← lloydNum, ih, krawtchouk_one_right]
    ring

end Delsarte.Perfect
