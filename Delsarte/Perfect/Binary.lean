module
public import Delsarte.Perfect.DualWeights
public import Delsarte.Perfect.Golay
public import Delsarte.Perfect.BinaryCheck
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# Binary perfect additive codes (Theorem 6.6 for `q = 2`)

A binary perfect additive code of order `e` with `1 < e < (n - 1)/2` has the
parameters `(n, e) = (23, 3)` of the binary Golay code. The proof follows
van Lint (*Introduction to Coding Theory*, Theorem 7.5.1) with a fully checked
treatment of the small cases.

Let `W` be the set of nonzero dual weights; it has `e` elements, the zeros of the
Lloyd polynomial. Put `N = n - 1`.

* **Sizes.** `2^e ∏ (w - 1) = 2^e ∏ (n - w) = N(N - 1)⋯(N - e + 1)` and
  `2^e ∏ w = e! 2^r`. Comparing odd parts, two zeros have the same odd part, so some
  zero is at least twice another. Since `4(w - 1)(n - w) ≤ N²` with a definite loss
  for that pair, `N ≤ 6e(e - 1)`.
* **Parity.** `(w - 1)(w - 2)` is even and `2^e ∏ (w - 2) = (N - 1)⋯(N - e + 1)(N - 2e)`,
  so `2^(3e)` divides `(N)_e (N - 1)_(e - 1) (N - 2e)`. Counting factors of two gives
  `2^(e + 1) ≤ N³`, impossible for `e ≥ 39`.
* **Small cases.** For `e ≤ 38` the kernel checks every `n ≤ 6e(e - 1) + 1`: only
  `(e, n) = (3, 23)` passes the parity test with a sphere size that is a power of two.
-/

open Finset

namespace Delsarte.Perfect

open Delsarte.Hamming

section Counting

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup F] [Fintype F]
  [DecidableEq F]

/-- **The sphere-packing equality.** A perfect additive code of order `e` satisfies
`|Y| ∑_{j ≤ e} (n choose j)(q - 1)^j = q^n`. -/
theorem card_mul_sphere [Nontrivial F] (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]
    {e : ℕ} (hP : IsPerfect (Y : Set (ι → F)) e) :
    (univ.filter (· ∈ Y)).card * ∑ j ∈ range (e + 1), (Fintype.card ι).choose j *
      (Fintype.card F - 1) ^ j = Fintype.card F ^ Fintype.card ι := by
  have h := sum_eq_sum_code_ball Y hP (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fun] at h
  rw [h]
  congr 1
  rw [← card_ball (0 : ι → F) e]
  congr 1
  ext z
  simp [ball, hammingDist_zero_left]

end Counting

/-- `K_1(2) = (q - 1) m - 2` for length `m + 2`. -/
theorem krawtchouk_two_succ (m q j : ℕ) :
    krawtchouk (m + 2) q (j + 2) 2 = ((q : ℤ) - 1) ^ (j + 2) * (m.choose (j + 2) : ℤ) -
      2 * (((q : ℤ) - 1) ^ (j + 1) * (m.choose (j + 1) : ℤ)) +
        ((q : ℤ) - 1) ^ j * (m.choose j : ℤ) := by
  unfold krawtchouk
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp only [Nat.add_sub_cancel, show m + 2 - 2 = m by omega]
    simp [show j + 2 - (0 + 1) = j + 1 by omega]
    ring
  · intro k _
    simp [Nat.choose_eq_zero_of_lt (show 2 < k + 1 + 1 + 1 by omega)]

/-- **The Lloyd number at 2.** `Ψ_(e+1)(2) = (q - 1)^(e+1) (m choose e+1) - (q - 1)^e
(m choose e)` for length `m + 2`. -/
theorem lloydNum_two (m q e : ℕ) :
    lloydNum (m + 2) q (e + 1) 2 =
      ((q : ℤ) - 1) ^ (e + 1) * (m.choose (e + 1) : ℤ) - ((q : ℤ) - 1) ^ e * (m.choose e : ℤ) := by
  induction e with
  | zero =>
    simp [lloydNum, Finset.sum_range_succ, krawtchouk_one_left]
    ring
  | succ e ih =>
    rw [lloydNum, Finset.sum_range_succ, ← lloydNum, ih, krawtchouk_two_succ]
    ring

/-- Distinct positive naturals: their product is at least the factorial of their number. -/
theorem factorial_card_le_prod (S : Finset ℕ) (hS : ∀ s ∈ S, 0 < s) :
    S.card.factorial ≤ ∏ s ∈ S, s := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hlt ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem haS, Finset.prod_insert haS, Nat.factorial_succ]
    have hsub : S ⊆ Finset.Ioo 0 a := fun s hs =>
      Finset.mem_Ioo.mpr ⟨hS s (Finset.mem_insert_of_mem hs), hlt s hs⟩
    have hcard : S.card + 1 ≤ a := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Ioo] at this
      have ha := hS a (Finset.mem_insert_self a S)
      omega
    exact Nat.mul_le_mul hcard (ih fun s hs => hS s (Finset.mem_insert_of_mem hs))

theorem ordCompl_prod (W : Finset ℕ) :
    ordCompl[2] (∏ w ∈ W, w) = ∏ w ∈ W, ordCompl[2] w := by
  induction W using Finset.induction_on with
  | empty => simp
  | insert a W ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.ordCompl_mul, ih]

/-- If `2^e ∏ w = e! 2^r` for `e ≥ 2` positive naturals `w`, then one of them is at
least twice another. -/
theorem exists_two_mul_le (W : Finset ℕ) (hpos : ∀ w ∈ W, 0 < w) {e r : ℕ}
    (hc : W.card = e) (he : 2 ≤ e) (h : 2 ^ e * ∏ w ∈ W, w = e.factorial * 2 ^ r) :
    ∃ x ∈ W, ∃ y ∈ W, 2 * x ≤ y := by
  have h2 := congrArg (fun m => ordCompl[2] m) h
  simp only [Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two, one_mul, mul_one,
    ordCompl_prod] at h2
  by_contra hno
  push Not at hno
  -- the odd parts are distinct
  have hinj : Set.InjOn (fun w => ordCompl[2] w) W := by
    intro x hx y hy hxy
    simp only at hxy
    by_contra hne
    have hx' := Nat.ordProj_mul_ordCompl_eq_self x 2
    have hy' := Nat.ordProj_mul_ordCompl_eq_self y 2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : x.factorization 2 < y.factorization 2 := by
        by_contra hle
        push Not at hle
        have := Nat.pow_le_pow_right two_pos hle
        have := Nat.mul_le_mul_right (ordCompl[2] y) this
        rw [hxy] at hx'
        omega
      have hp : 2 * 2 ^ x.factorization 2 ≤ 2 ^ y.factorization 2 := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos this
      have := hno x hx y hy
      have := Nat.mul_le_mul_right (ordCompl[2] x) hp
      rw [← hxy] at hy'
      nlinarith
    · have : y.factorization 2 < x.factorization 2 := by
        by_contra hle
        push Not at hle
        have := Nat.pow_le_pow_right two_pos hle
        have := Nat.mul_le_mul_right (ordCompl[2] y) this
        rw [hxy] at hx'
        omega
      have hp : 2 * 2 ^ y.factorization 2 ≤ 2 ^ x.factorization 2 := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos this
      have := hno y hy x hx
      have := Nat.mul_le_mul_right (ordCompl[2] y) hp
      rw [hxy] at hx'
      nlinarith
  have hprod : ∏ w ∈ W, ordCompl[2] w = ∏ v ∈ W.image (fun w => ordCompl[2] w), v :=
    (Finset.prod_image (f := fun v => v) hinj).symm
  have hle := factorial_card_le_prod (W.image fun w => ordCompl[2] w) (by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact Nat.ordCompl_pos 2 (hpos w hw).ne')
  rw [Finset.card_image_of_injOn hinj, hc, ← hprod, h2] at hle
  -- but the odd part of `e!` is smaller than `e!`
  have h2dvd : 2 ∣ e.factorial := Nat.dvd_factorial two_pos he
  have hfac : 1 ≤ e.factorial.factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (Nat.factorial_ne_zero e)).mp h2dvd
  have hself := Nat.ordProj_mul_ordCompl_eq_self e.factorial 2
  have : 2 ≤ 2 ^ e.factorial.factorization 2 := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right two_pos hfac
  have hpos' : 0 < ordCompl[2] e.factorial := Nat.ordCompl_pos 2 (Nat.factorial_ne_zero e)
  nlinarith

/-- The key two-point inequality: if `2X ≤ Y ≤ N` then
`96 X (N - X) Y (N - Y) ≤ 5 N^4`. -/
theorem pair_ineq (X Y N : ℚ) (hX : 0 ≤ X) (hXY : 2 * X ≤ Y) (hY : Y ≤ N) :
    96 * (X * (N - X)) * (Y * (N - Y)) ≤ 5 * N ^ 4 := by
  have hN : 0 ≤ N := by linarith
  have hY0 : 0 ≤ Y * (N - Y) := mul_nonneg (by linarith) (by linarith)
  have hYmax : Y * (N - Y) ≤ N ^ 2 / 4 := by nlinarith [sq_nonneg (2 * Y - N)]
  by_cases h4 : 4 * X ≤ N
  · have hX1 : X * (N - X) ≤ 3 * N ^ 2 / 16 := by nlinarith
    have hX0 : 0 ≤ X * (N - X) := mul_nonneg hX (by linarith)
    calc 96 * (X * (N - X)) * (Y * (N - Y)) ≤ 96 * (3 * N ^ 2 / 16) * (N ^ 2 / 4) := by
          gcongr
      _ ≤ 5 * N ^ 4 := by nlinarith [sq_nonneg N, sq_nonneg (N ^ 2)]
  · push Not at h4
    have hNpos : 0 < N := by linarith
    -- `Y(N - Y)` decreases past `N/2`, and `Y ≥ 2X > N/2`
    have hYle : Y * (N - Y) ≤ 2 * X * (N - 2 * X) := by nlinarith
    have hX0 : 0 ≤ X * (N - X) := mul_nonneg hX (by linarith)
    set t := X / N
    have ht1 : 1 / 4 ≤ t := by rw [le_div_iff₀ hNpos]; linarith
    have ht2 : t ≤ 1 / 2 := by rw [div_le_iff₀ hNpos]; linarith
    have hpoly : 192 * t ^ 2 * (1 - t) * (1 - 2 * t) ≤ 5 := by
      nlinarith [sq_nonneg (t - 7/20), mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ht2),
        sq_nonneg (t ^ 2 - 7/20 * t), mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1)
          (sub_nonneg.mpr ht2)) (sq_nonneg (t - 7/20))]
    have hXt : X = t * N := by simp [t, div_mul_cancel₀ X hNpos.ne']
    calc 96 * (X * (N - X)) * (Y * (N - Y)) ≤ 96 * (X * (N - X)) * (2 * X * (N - 2 * X)) := by
          gcongr
      _ = 192 * t ^ 2 * (1 - t) * (1 - 2 * t) * N ^ 4 := by rw [hXt]; ring
      _ ≤ 5 * N ^ 4 := by gcongr

/-- `N (N - 1) ⋯ (N - k) ≥ N^k (N - k(k + 1)/2)`. -/
theorem descFactorial_lower (N k : ℕ) :
    (N : ℚ) ^ k * ((N : ℚ) - (k + 1) * k / 2) ≤ (N.descFactorial (k + 1) : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    by_cases hNk : k + 1 ≤ N
    · push_cast [hNk]
      set D := (N.descFactorial (k + 1) : ℚ)
      have hN : (0 : ℚ) ≤ N := by positivity
      have hk : ((k : ℚ) + 1) ≤ N := by exact_mod_cast hNk
      have hpow : (0 : ℚ) ≤ (N : ℚ) ^ k := by positivity
      by_cases hc : (0 : ℚ) ≤ (N : ℚ) - (k + 1) * k / 2
      · have h1 : ((N : ℚ) - (k + 1)) * ((N : ℚ) ^ k * ((N : ℚ) - (k + 1) * k / 2)) ≤
            ((N : ℚ) - (k + 1)) * D := mul_le_mul_of_nonneg_left ih (by linarith)
        have h2 : (N : ℚ) ^ (k + 1) * ((N : ℚ) - ((k : ℚ) + 1 + 1) * ((k : ℚ) + 1) / 2) ≤
            ((N : ℚ) - (k + 1)) * ((N : ℚ) ^ k * ((N : ℚ) - (k + 1) * k / 2)) := by
          rw [pow_succ]
          have : 0 ≤ (N : ℚ) ^ k * ((k + 1) * ((k + 1) * k / 2)) := by positivity
          nlinarith
        linarith
      · push Not at hc
        have hD : 0 ≤ ((N : ℚ) - (k + 1)) * D := mul_nonneg (by linarith) (by positivity)
        have : (N : ℚ) ^ (k + 1) * ((N : ℚ) - ((k : ℚ) + 1 + 1) * ((k : ℚ) + 1) / 2) ≤ 0 := by
          rw [pow_succ]
          apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
          nlinarith
        linarith
    · push Not at hNk
      rw [Nat.sub_eq_zero_of_le hNk.le, zero_mul, Nat.cast_zero]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      have : (N : ℚ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp hNk
      push_cast
      nlinarith

/-- `216 e^6 < 2^(e + 1)` for `e ≥ 39`. -/
theorem pow_lt_two_pow (e : ℕ) (he : 39 ≤ e) : 216 * e ^ 6 < 2 ^ (e + 1) := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    have h1 : (e + 1) ^ 6 ≤ 2 * e ^ 6 := by
      have h : 9 * (e + 1) ≤ 10 * e := by omega
      have h6 : (9 * (e + 1)) ^ 6 ≤ (10 * e) ^ 6 := Nat.pow_le_pow_left h 6
      rw [mul_pow, mul_pow] at h6
      have h7 : 10 ^ 6 * e ^ 6 ≤ 9 ^ 6 * (2 * e ^ 6) := by
        rw [← mul_assoc]; apply Nat.mul_le_mul_right; norm_num
      exact Nat.le_of_mul_le_mul_left (h6.trans h7) (by norm_num)
    rw [pow_succ 2 (e + 1)]
    linarith

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup F] [Fintype F]
  [DecidableEq F] [Nontrivial F]

/-- **Theorem 6.6, binary case.** A binary perfect additive code of order `e` with
`1 < e < (n - 1)/2` has length `23` and order `3`, the parameters of the binary
Golay code. -/
theorem binary_perfect (B : InnerProduct F) (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]
    (hF : Fintype.card F = 2) {e : ℕ} (hP : IsPerfect (Y : Set (ι → F)) e) (he : 2 ≤ e)
    (hn : 2 * e + 2 ≤ Fintype.card ι) : e = 3 ∧ Fintype.card ι = 23 := by
  set n := Fintype.card ι with hn_def
  set W := dualWeights B Y with hW
  have hen : e ≤ n := by omega
  have hc : W.card = e := card_dualWeights B Y hP hen
  -- the sphere size is a power of two
  have hsph := card_mul_sphere Y hP
  rw [hF] at hsph
  simp only [show 2 - 1 = 1 from rfl, one_pow, mul_one] at hsph
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ hsph)
  -- the product identities
  have h0 := prod_dualWeights B Y hP hen
  have h1 := prod_dualWeights_sub_one B Y hP hen (by omega)
  have hN := prod_card_sub_dualWeights B Y hP hen (by omega)
  rw [hF] at h0 h1 hN
  simp only [show 2 - 1 = 1 from rfl, one_pow, mul_one, one_mul] at h0 h1
  rw [← hn_def] at h0 h1 hN
  rw [← hW] at h0 h1 hN
  have hDpos : 0 < (n - 1).descFactorial e := Nat.descFactorial_pos.mpr (by omega)
  have hw2 : ∀ w ∈ W, 2 ≤ w := by
    intro w hw
    by_contra hlt
    have : ∏ w ∈ W, (w - 1) = 0 :=
      Finset.prod_eq_zero hw (by have := one_le_of_mem_dualWeights hw; omega)
    rw [this, mul_zero] at h1
    omega
  have hwn : ∀ w ∈ W, w < n := by
    intro w hw
    by_contra hlt
    have : ∏ w ∈ W, (n - w) = 0 := Finset.prod_eq_zero hw (by omega)
    rw [this, mul_zero] at hN
    omega
  -- the identity at 2
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have h2 : 2 ^ e * ∏ w ∈ W, (w - 2) = (n - 2).descFactorial (e - 1) * (n - 1 - 2 * e) := by
    have h := lloydNum_eq_prod_dualWeights B Y hP hen (i := 2) (by omega)
    rw [hF, ← hn_def, hm, he', lloydNum_two] at h
    simp only [Nat.cast_ofNat, show ((2 : ℤ) - 1) = 1 by norm_num, one_pow, one_mul] at h
    have hprod : ∏ w ∈ W, ((2 : ℚ) - (w : ℚ)) = (-1) ^ (e' + 1) *
        ∏ w ∈ W, (((w - 2 : ℕ)) : ℚ) := by
      rw [← he', ← hc, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w hw => ?_
      push_cast [hw2 w hw]
      ring
    rw [hprod, neg_pow (2 : ℚ)] at h
    push_cast at h
    rw [hm, he', show m + 2 - 2 = m by omega, show e' + 1 - 1 = e' by omega,
      show m + 2 - 1 - 2 * (e' + 1) = m - 2 * e' - 1 by omega]
    have hm2 : 2 * e' + 1 ≤ m := by omega
    have key : ((2 ^ (e' + 1) * ∏ w ∈ W, (w - 2) : ℕ) : ℚ) =
        ((m.descFactorial e' * (m - 2 * e' - 1) : ℕ) : ℚ) := by
      have hf : ((e' + 1).factorial : ℚ) * ((e' + 1).factorial : ℚ)⁻¹ = 1 :=
        mul_inv_cancel₀ (by exact_mod_cast (Nat.factorial_pos _).ne')
      have hs : ((-1 : ℚ) ^ (e' + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have hd1 : ((e' + 1).factorial : ℚ) * (m.choose (e' + 1) : ℚ) =
          (m.descFactorial e' : ℚ) * ((m : ℚ) - e') := by
        rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
          Nat.descFactorial_succ]
        push_cast [show e' ≤ m by omega]
        ring
      have hd2 : ((e' + 1).factorial : ℚ) * (m.choose e' : ℚ) =
          ((e' : ℚ) + 1) * (m.descFactorial e' : ℚ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ]
        push_cast
        ring
      push_cast [show 1 ≤ m - 2 * e' by omega, show 2 * e' ≤ m by omega, Nat.cast_prod]
      set P := ∏ w ∈ W, (((w - 2 : ℕ)) : ℚ)
      set f := ((e' + 1).factorial : ℚ)
      linear_combination (-f) * h + hd1 - hd2 +
        (-((2 : ℚ) ^ (e' + 1) * P)) * hs +
        (-((2 : ℚ) ^ (e' + 1) * P * ((-1 : ℚ) ^ (e' + 1)) ^ 2)) * hf
    exact_mod_cast key
  -- parity: `2^(3e)` divides the product
  have hdiv : 2 ^ (3 * e) ∣ (n - 1).descFactorial e * (n - 2).descFactorial (e - 1) *
      (n - 1 - 2 * e) := by
    have heven : 2 ^ e ∣ ∏ w ∈ W, ((w - 1) * (w - 2)) := by
      rw [← hc, ← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro w hw
      have := hw2 w hw
      obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
      simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
      exact (Nat.even_mul_succ_self k).two_dvd.trans (by rw [mul_comm])
    rw [← h1, mul_assoc, ← h2, show 3 * e = e + e + e by ring, pow_add, pow_add]
    rw [show (2 ^ e * ∏ w ∈ W, (w - 1)) * (2 ^ e * ∏ w ∈ W, (w - 2)) =
      2 ^ e * 2 ^ e * ∏ w ∈ W, ((w - 1) * (w - 2)) by rw [Finset.prod_mul_distrib]; ring]
    exact Nat.mul_dvd_mul_left _ heven
  -- a zero at least twice another
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_two_mul_le W (fun w hw => by have := hw2 w hw; omega)
    hc he (by rw [h0, ← hr])
  have hxney : x ≠ y := by have := hw2 x hx; omega
  -- the size bound `n - 1 ≤ 6 e (e - 1)`
  have hsize : n ≤ 6 * e * (e - 1) + 1 := by
    by_contra hbig
    push Not at hbig
    set N := n - 1 with hN_def
    have hfw : ∀ w ∈ W, 4 * ((w - 1) * (n - w)) ≤ N ^ 2 := by
      intro w hw
      have := hw2 w hw
      have := hwn w hw
      obtain ⟨a, ha⟩ : ∃ a, w - 1 + a = N := ⟨n - w, by omega⟩
      rw [show n - w = a by omega, ← ha]
      nlinarith [sq_nonneg ((w - 1 : ℕ) - (a : ℤ))]
    have hprod : ∏ w ∈ W, (4 * ((w - 1) * (n - w))) = (N.descFactorial e) ^ 2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, hc,
        show (4 : ℕ) ^ e = 2 ^ e * 2 ^ e by rw [← mul_pow]; norm_num]
      rw [show 2 ^ e * 2 ^ e * ((∏ w ∈ W, (w - 1)) * ∏ w ∈ W, (n - w)) =
        (2 ^ e * ∏ w ∈ W, (w - 1)) * (2 ^ e * ∏ w ∈ W, (n - w)) by ring, h1, hN, sq]
    -- the pair loses a definite factor
    have hpair : 6 * ((4 * ((x - 1) * (n - x))) * (4 * ((y - 1) * (n - y)))) ≤ 5 * N ^ 4 := by
      have hx2 := hw2 x hx
      have hy2 := hw2 y hy
      have hyn := hwn y hy
      have := pair_ineq ((x - 1 : ℕ) : ℚ) ((y - 1 : ℕ) : ℚ) (N : ℚ) (by positivity)
        (by push_cast [show 1 ≤ x by omega, show 1 ≤ y by omega]
            have : (2 : ℚ) * x ≤ y := by exact_mod_cast hxy
            linarith)
        (by exact_mod_cast (show y - 1 ≤ N by omega))
      have hcast : ((6 * ((4 * ((x - 1) * (n - x))) * (4 * ((y - 1) * (n - y)))) : ℕ) : ℚ) ≤
          ((5 * N ^ 4 : ℕ) : ℚ) := by
        push_cast [show x ≤ n by omega, show y ≤ n by omega, show 1 ≤ x by omega,
          show 1 ≤ y by omega, show N = n - 1 from rfl, show 1 ≤ n by omega]
        push_cast [show 1 ≤ x by omega, show 1 ≤ y by omega, show 1 ≤ n by omega] at this
        have hNc : (N : ℚ) = (n : ℚ) - 1 := by
          rw [hN_def]; push_cast [show 1 ≤ n by omega]; ring
        rw [hNc] at this
        linarith
      exact_mod_cast hcast
    have hrest : ∏ w ∈ (W.erase x).erase y, (4 * ((w - 1) * (n - w))) ≤ (N ^ 2) ^ (e - 2) := by
      have hcard : ((W.erase x).erase y).card = e - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxney.symm, hy⟩),
          Finset.card_erase_of_mem hx, hc]
        omega
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod fun w hw =>
        hfw w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
    have hsplit : ∏ w ∈ W, (4 * ((w - 1) * (n - w))) = (4 * ((x - 1) * (n - x))) *
        ((4 * ((y - 1) * (n - y))) * ∏ w ∈ (W.erase x).erase y, (4 * ((w - 1) * (n - w)))) := by
      rw [← Finset.mul_prod_erase W _ hx, ← Finset.mul_prod_erase (W.erase x) _
        (Finset.mem_erase.mpr ⟨hxney.symm, hy⟩)]
    have hupper : 6 * (N.descFactorial e) ^ 2 ≤ 5 * N ^ (2 * e) := by
      rw [← hprod, hsplit]
      calc 6 * ((4 * ((x - 1) * (n - x))) * ((4 * ((y - 1) * (n - y))) *
            ∏ w ∈ (W.erase x).erase y, (4 * ((w - 1) * (n - w)))))
          = 6 * ((4 * ((x - 1) * (n - x))) * (4 * ((y - 1) * (n - y)))) *
            ∏ w ∈ (W.erase x).erase y, (4 * ((w - 1) * (n - w))) := by ring
        _ ≤ 5 * N ^ 4 * (N ^ 2) ^ (e - 2) := Nat.mul_le_mul hpair hrest
        _ = 5 * N ^ (2 * e) := by
          rw [← pow_mul, mul_assoc, ← pow_add]
          congr 2
          omega
    -- but `(N)_e > (11/12) N^e`
    have hlow := descFactorial_lower N (e - 1)
    rw [show e - 1 + 1 = e by omega] at hlow
    have hNpos : (0 : ℚ) < N := by
      have : 1 ≤ N := by omega
      exact_mod_cast this
    have hbigQ : (6 : ℚ) * e * (e - 1) + 1 ≤ N := by
      have : 6 * e * (e - 1) + 1 ≤ N := by omega
      have h' : ((6 * e * (e - 1) + 1 : ℕ) : ℚ) ≤ N := by exact_mod_cast this
      push_cast [show 1 ≤ e by omega] at h'
      linarith
    have hcoef : ((e - 1 : ℕ) : ℚ) + 1 = e := by push_cast [show 1 ≤ e by omega]; ring
    rw [hcoef] at hlow
    have hgood : (11 / 12 : ℚ) * N ^ e < N.descFactorial e := by
      have hc1 : (e : ℚ) * ((e - 1 : ℕ) : ℚ) / 2 < N / 12 := by
        push_cast [show 1 ≤ e by omega]
        linarith
      have hpow : (N : ℚ) ^ e = (N : ℚ) ^ (e - 1) * N := by
        rw [← pow_succ]; congr 1; omega
      have hpos : (0 : ℚ) < (N : ℚ) ^ (e - 1) := by positivity
      calc (11 / 12 : ℚ) * N ^ e = (N : ℚ) ^ (e - 1) * (N - N / 12) := by rw [hpow]; ring
        _ < (N : ℚ) ^ (e - 1) * (N - e * ((e - 1 : ℕ) : ℚ) / 2) := by
          apply mul_lt_mul_of_pos_left _ hpos
          linarith
        _ ≤ _ := hlow
    have hupQ : (6 : ℚ) * (N.descFactorial e : ℚ) ^ 2 ≤ 5 * (N : ℚ) ^ (2 * e) := by
      exact_mod_cast hupper
    have h0le : (0 : ℚ) ≤ 11 / 12 * N ^ e := by positivity
    have hsq : ((11 / 12 : ℚ) * N ^ e) ^ 2 < (N.descFactorial e : ℚ) ^ 2 := by
      exact pow_lt_pow_left₀ hgood h0le two_ne_zero
    rw [pow_mul'] at hupQ
    nlinarith [pow_pos hNpos e]
  -- large `e` is impossible by counting factors of two
  have hsmall : e ≤ 38 := by
    by_contra hbig
    push Not at hbig
    set N := n - 1 with hN_def
    have hNe : 2 * e + 1 ≤ N := by omega
    have hP0 : N.descFactorial e * (N - 1).descFactorial (e - 1) * (N - 2 * e) ≠ 0 := by
      have h1' : 0 < N.descFactorial e := Nat.descFactorial_pos.mpr (by omega)
      have h2' : 0 < (N - 1).descFactorial (e - 1) := Nat.descFactorial_pos.mpr (by omega)
      have h3' : 0 < N - 2 * e := by omega
      positivity
    have hdiv' : 2 ^ (3 * e) ∣ N.descFactorial e * (N - 1).descFactorial (e - 1) *
        (N - 2 * e) := by
      rw [show N - 1 = n - 2 by omega, show N - 2 * e = n - 1 - 2 * e by omega]
      exact hdiv
    have hval := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hP0).mp hdiv'
    have hlog : ∀ m : ℕ, m ≠ 0 → m ≤ N → m.factorization 2 ≤ Nat.log 2 N := fun m hm hmN =>
      (Nat.le_log_of_pow_le one_lt_two ((Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
        (Nat.ordProj_dvd m 2)).trans hmN))
    have hfa : ∀ k M : ℕ, k ≤ M → M ≤ N →
        (M.descFactorial k).factorization 2 ≤ k + Nat.log 2 N := by
      intro k M hkM hMN
      rw [Nat.descFactorial_eq_factorial_mul_choose,
        Nat.factorization_mul (Nat.factorial_ne_zero k)
          (Nat.choose_pos hkM).ne', FunLike.coe_add, Pi.add_apply]
      have h1' := Nat.factorization_factorial_le_div_pred Nat.prime_two k
      have h2' := @Nat.factorization_choose_le_log 2 M k
      have h3' : Nat.log 2 M ≤ Nat.log 2 N := Nat.log_mono_right hMN
      simp only [show 2 - 1 = 1 from rfl, Nat.div_one] at h1'
      omega
    have hA := hfa e N (by omega) le_rfl
    have hB := hfa (e - 1) (N - 1) (by omega) (by omega)
    have hC := hlog (N - 2 * e) (by omega) (by omega)
    have hd1 : N.descFactorial e ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
    have hd2 : (N - 1).descFactorial (e - 1) ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
    rw [Nat.factorization_mul (mul_ne_zero hd1 hd2) (by omega), FunLike.coe_add,
      Pi.add_apply, Nat.factorization_mul hd1 hd2, FunLike.coe_add, Pi.add_apply] at hval
    · have hL : e + 1 ≤ 3 * Nat.log 2 N := by omega
      have h2L : 2 ^ (e + 1) ≤ N ^ 3 := by
        calc 2 ^ (e + 1) ≤ 2 ^ (3 * Nat.log 2 N) := Nat.pow_le_pow_right two_pos hL
          _ = (2 ^ Nat.log 2 N) ^ 3 := by rw [← pow_mul, mul_comm]
          _ ≤ N ^ 3 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 3
      have hN6 : N ≤ 6 * e * e := by
        have : 6 * e * (e - 1) ≤ 6 * e * e := Nat.mul_le_mul_left _ (by omega)
        omega
      have hN3 : N ^ 3 ≤ 216 * e ^ 6 := by
        calc N ^ 3 ≤ (6 * e * e) ^ 3 := Nat.pow_le_pow_left hN6 3
          _ = 216 * e ^ 6 := by ring
      have := pow_lt_two_pow e (by omega)
      omega
  -- the finite check
  rcases BinaryCheck.good e n he hsmall hn hsize with hgood | hgood | hgood
  · exact absurd hdiv hgood
  · exact absurd ⟨r, hr⟩ hgood
  · exact hgood

end Delsarte.Perfect
