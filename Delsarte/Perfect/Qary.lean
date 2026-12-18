module
public import Delsarte.Perfect.Binary
public import Delsarte.Perfect.QaryCheck
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-!
# Perfect additive codes over alphabets of size `q = p^m ≥ 3` with `e ≥ p`

Let `Y` be a perfect additive code of order `e` over an alphabet of size `q = p^m ≥ 3`,
with `2 ≤ e`, `p ≤ e` and `2e + 2 ≤ n`. Then no such code exists. Put `N = n - 1`,
`a_w = w - 1` and `b_w = n - w` for the nonzero dual weights `w`.

* **A small zero.** Since `p ≤ e`, the `p`-free parts of the zeros multiply to the
  `p`-free part of `e!`, which is smaller than `e!`. So one zero is at least `p` times
  another, and the smaller one satisfies `a ≤ b`.
* **Sizes.** By the product identities,
  `q^(eq) ∏ a^(q-1) b = (q - 1)^(e(q-1)) (N)_e^q`. Weighted AM-GM bounds each factor by
  `(q - 1)^(q-1) N^q / q^q`, and the small zero by `N^q / 2^q`. This gives
  `32 (N)_e^q ≤ 27 N^(eq)`, and with `(N)_e ≥ N^e (1 - e(e - 1)/(2N))` and Bernoulli's
  inequality, `5N ≤ 16 q e (e - 1)`.
* **Divisibility.** `q^e` divides `(N)_e`, so `p^(me - ⌊e/(p - 1)⌋) ≤ N` by Legendre's
  formula and the bound on binomial coefficients.
* The two bounds confine `(p, m, e)` to a finite box, where the kernel check
  `QaryCheck.goodQ` finishes the proof.
-/

open Finset

namespace Delsarte.Perfect

open Delsarte.Hamming

theorem ordCompl_prod' (p : ℕ) (W : Finset ℕ) :
    ordCompl[p] (∏ w ∈ W, w) = ∏ w ∈ W, ordCompl[p] w := by
  induction W using Finset.induction_on with
  | empty => simp
  | insert a W ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.ordCompl_mul, ih]

/-- If `p^a ∏ w = e! p^b` for `e ≥ p` positive naturals `w`, then one of them is at
least `p` times another. -/
theorem exists_prime_mul_le {p : ℕ} (hp : p.Prime) (W : Finset ℕ) (hpos : ∀ w ∈ W, 0 < w)
    {e a b : ℕ} (hc : W.card = e) (he : p ≤ e)
    (h : p ^ a * ∏ w ∈ W, w = e.factorial * p ^ b) :
    ∃ x ∈ W, ∃ y ∈ W, p * x ≤ y := by
  have hp2 := hp.two_le
  have h2 := congrArg (fun m => ordCompl[p] m) h
  simp only [Nat.ordCompl_mul, Nat.ordCompl_self_pow hp, one_mul, mul_one,
    ordCompl_prod'] at h2
  by_contra hno
  push Not at hno
  have hinj : Set.InjOn (fun w => ordCompl[p] w) W := by
    intro x hx y hy hxy
    simp only at hxy
    by_contra hne
    have hx' := Nat.ordProj_mul_ordCompl_eq_self x p
    have hy' := Nat.ordProj_mul_ordCompl_eq_self y p
    wlog hlt : x < y generalizing x y
    · exact this hy hx hxy.symm (Ne.symm hne) hy' hx'
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have : x.factorization p < y.factorization p := by
      by_contra hle
      push Not at hle
      have := Nat.pow_le_pow_right hp.pos hle
      have := Nat.mul_le_mul_right (ordCompl[p] y) this
      rw [hxy] at hx'
      omega
    have hpp : p * p ^ x.factorization p ≤ p ^ y.factorization p := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right hp.pos this
    have := hno x hx y hy
    have := Nat.mul_le_mul_right (ordCompl[p] x) hpp
    rw [← hxy] at hy'
    nlinarith
  have hprod : ∏ w ∈ W, ordCompl[p] w = ∏ v ∈ W.image (fun w => ordCompl[p] w), v :=
    (Finset.prod_image (f := fun v => v) hinj).symm
  have hle := factorial_card_le_prod (W.image fun w => ordCompl[p] w) (by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact Nat.ordCompl_pos p (hpos w hw).ne')
  rw [Finset.card_image_of_injOn hinj, hc, ← hprod, h2] at hle
  have hpdvd : p ∣ e.factorial := Nat.dvd_factorial hp.pos he
  have hfac : 1 ≤ e.factorial.factorization p :=
    (Nat.Prime.dvd_iff_one_le_factorization hp (Nat.factorial_ne_zero e)).mp hpdvd
  have hself := Nat.ordProj_mul_ordCompl_eq_self e.factorial p
  have : 2 ≤ p ^ e.factorial.factorization p := by
    calc 2 ≤ p ^ 1 := by simpa using hp2
      _ ≤ _ := Nat.pow_le_pow_right hp.pos hfac
  have hpos' : 0 < ordCompl[p] e.factorial := Nat.ordCompl_pos p (Nat.factorial_ne_zero e)
  nlinarith

/-- Weighted AM-GM: `(k + 1)^(k+1) a^k b ≤ k^k (a + b)^(k+1)`. -/
theorem amgm_pow (k : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((k : ℝ) + 1) ^ (k + 1) * a ^ k * b ≤ (k : ℝ) ^ k * (a + b) ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < k + 1 := by linarith
  set w₁ : ℝ := k / (k + 1)
  set w₂ : ℝ := 1 / (k + 1)
  have hw : w₁ + w₂ = 1 := by simp only [w₁, w₂]; field_simp
  have hAM := Real.geom_mean_le_arith_mean2_weighted (w₁ := w₁) (w₂ := w₂) (p₁ := a / k)
    (p₂ := b) (by positivity) (by positivity) (by positivity) hb hw
  have hL : 0 ≤ (a / k) ^ w₁ * b ^ w₂ := by positivity
  have hpow := pow_le_pow_left₀ hL hAM (k + 1)
  have hl : ((a / k) ^ w₁ * b ^ w₂) ^ (k + 1) = (a / k) ^ k * b := by
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast hb]
    have e1 : w₁ * ((k + 1 : ℕ) : ℝ) = (k : ℝ) := by
      simp only [w₁]; push_cast; field_simp
    have e2 : w₂ * ((k + 1 : ℕ) : ℝ) = 1 := by
      simp only [w₂]; push_cast; field_simp
    rw [e1, e2, Real.rpow_natCast, Real.rpow_one]
  have hr : w₁ * (a / k) + w₂ * b = (a + b) / (k + 1) := by
    simp only [w₁, w₂]; field_simp
  rw [hl, hr, div_pow, div_pow] at hpow
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)] at hpow
  nlinarith [hpow]

/-- If `a ≤ b` and `k ≥ 1`, then `2^(k+1) a^k b ≤ (a + b)^(k+1)`. -/
theorem half_pow (k : ℕ) (hk : 1 ≤ k) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (2 : ℝ) ^ (k + 1) * a ^ k * b ≤ (a + b) ^ (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : a ^ j ≤ ((a + b) / 2) ^ j := pow_le_pow_left₀ ha (by linarith) j
  have h2 : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h3 : a ^ (j + 1) * b = a ^ j * (a * b) := by ring
  calc (2 : ℝ) ^ (j + 1 + 1) * a ^ (j + 1) * b = 2 ^ (j + 2) * (a ^ j * (a * b)) := by ring
    _ ≤ 2 ^ (j + 2) * (((a + b) / 2) ^ j * ((a + b) / 2) ^ 2) := by
        have : 0 ≤ ((a + b) / 2) ^ j := pow_nonneg (by linarith) j
        have : 0 ≤ a * b := mul_nonneg ha (by linarith)
        gcongr
    _ = (a + b) ^ (j + 1 + 1) := by
        rw [← pow_add, div_pow]; field_simp

/-- `32 q^q ≤ 27 · 2^q (q - 1)^(q-1)` for `q ≥ 3`. -/
theorem cq_bound (q : ℕ) (hq : 3 ≤ q) : 32 * q ^ q ≤ 27 * 2 ^ q * (q - 1) ^ (q - 1) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [show q + 1 - 1 = q by omega]
    -- `(q + 1)^(q+1) (q - 1)^(q-1) ≤ 2 q^(2q)`
    have key : (q + 1) ^ (q + 1) * (q - 1) ^ (q - 1) ≤ 2 * (q ^ q * q ^ q) := by
      have h1 : (q + 1) ^ (q + 1) * (q - 1) ^ (q - 1) =
          ((q + 1) * (q - 1)) ^ (q - 1) * (q + 1) ^ 2 := by
        rw [mul_pow, show q + 1 = q - 1 + 2 by omega, pow_add]; ring
      have h2 : (q + 1) * (q - 1) ≤ q * q := by
        obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; nlinarith
      have h3 : ((q + 1) * (q - 1)) ^ (q - 1) ≤ (q * q) ^ (q - 1) := Nat.pow_le_pow_left h2 _
      have h4 : (q + 1) ^ 2 ≤ 2 * (q * q) := by nlinarith
      have h5 : (q * q) ^ (q - 1) * (q * q) = q ^ q * q ^ q := by
        rw [← pow_succ, show q - 1 + 1 = q by omega, mul_pow]
      rw [h1]
      calc ((q + 1) * (q - 1)) ^ (q - 1) * (q + 1) ^ 2 ≤ (q * q) ^ (q - 1) * (2 * (q * q)) :=
            Nat.mul_le_mul h3 h4
        _ = 2 * (q ^ q * q ^ q) := by rw [← h5]; ring
    have hpos : 0 < (q - 1) ^ (q - 1) := Nat.pow_pos (by omega)
    have : 32 * (q + 1) ^ (q + 1) * (q - 1) ^ (q - 1) ≤
        27 * 2 ^ (q + 1) * q ^ q * (q - 1) ^ (q - 1) := by
      calc 32 * (q + 1) ^ (q + 1) * (q - 1) ^ (q - 1) = 32 * ((q + 1) ^ (q + 1) *
            (q - 1) ^ (q - 1)) := by ring
        _ ≤ 32 * (2 * (q ^ q * q ^ q)) := Nat.mul_le_mul_left _ key
        _ = 2 * q ^ q * (32 * q ^ q) := by ring
        _ ≤ 2 * q ^ q * (27 * 2 ^ q * (q - 1) ^ (q - 1)) := Nat.mul_le_mul_left _ ih
        _ = 27 * 2 ^ (q + 1) * q ^ q * (q - 1) ^ (q - 1) := by ring
    exact Nat.le_of_mul_le_mul_right this hpos

/-- Algebra used to simplify the right-hand side of the size bound. -/
theorem aux_rhs (K c N : ℝ) (hK : K ≠ 0) (a t : ℕ) :
    K ^ ((t + 1) * a) * (N ^ a / 2 ^ a * (c * N ^ a / K ^ a) ^ t) =
      K ^ a / 2 ^ a * c ^ t * N ^ ((t + 1) * a) := by
  rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, show (t + 1) * a = a * t + a by ring, pow_add,
    pow_add]
  field_simp

/-- `2^(e - 2) > 16 e^4` for `e ≥ 41`. -/
theorem pow_gt_e4 (e : ℕ) (he : 41 ≤ e) : 16 * e ^ 4 < 2 ^ (e - 2) := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    have h1 : (e + 1) ^ 4 ≤ 2 * e ^ 4 := by
      have h : 6 * (e + 1) ≤ 7 * e := by omega
      have h6 : (6 * (e + 1)) ^ 4 ≤ (7 * e) ^ 4 := Nat.pow_le_pow_left h 4
      rw [mul_pow, mul_pow] at h6
      have h7 : 7 ^ 4 * e ^ 4 ≤ 6 ^ 4 * (2 * e ^ 4) := by
        rw [← mul_assoc]; apply Nat.mul_le_mul_right; norm_num
      exact Nat.le_of_mul_le_mul_left (h6.trans h7) (by norm_num)
    rw [show e + 1 - 2 = e - 2 + 1 by omega, pow_succ]
    calc 16 * (e + 1) ^ 4 ≤ 16 * (2 * e ^ 4) := Nat.mul_le_mul_left _ h1
      _ = 2 * (16 * e ^ 4) := by ring
      _ < 2 * 2 ^ (e - 2) := by omega
      _ = 2 ^ (e - 2) * 2 := by ring

/-- Exponent bookkeeping: `m e - ⌊e/(p-1)⌋ = m + E` with `e ≤ 2E + 2` and `m ≤ E + 2`. -/
theorem exp_box (p m e : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m) (he : 2 ≤ e) (hpe : p ≤ e)
    (hq : 3 ≤ p ^ m) : ∃ E, m * e - e / (p - 1) = m + E ∧ e ≤ 2 * E + 2 ∧ m ≤ E + 2 := by
  obtain ⟨b, rfl⟩ : ∃ b, e = b + 2 := ⟨e - 2, by omega⟩
  rcases Nat.lt_or_ge p 3 with hp3 | hp3
  · obtain rfl : p = 2 := by omega
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 2 := by
      refine ⟨m - 2, ?_⟩
      by_contra h
      obtain rfl : m = 1 := by omega
      norm_num at hq
    simp only [show 2 - 1 = 1 from rfl, Nat.div_one]
    have hx : (a + 2) * (b + 2) = a * b + 2 * a + 2 * b + 4 := by ring
    refine ⟨a * b + a + b, ?_, ?_, ?_⟩ <;> omega
  · obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
    have hd : (b + 2) / (p - 1) ≤ (b + 2) / 2 := Nat.div_le_div_left (by omega) (by norm_num)
    have hd2 : 2 * ((b + 2) / 2) ≤ b + 2 := Nat.mul_div_le (b + 2) 2
    have hx : (a + 1) * (b + 2) = a * b + 2 * a + b + 2 := by ring
    refine ⟨(a + 1) * (b + 2) - (b + 2) / (p - 1) - (a + 1), ?_, ?_, ?_⟩ <;> omega

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup F] [Fintype F]
  [DecidableEq F] [Nontrivial F]

set_option maxHeartbeats 2000000 in
/-- **Theorem 6.6, alphabets `q = p^m ≥ 3` with `e ≥ p`.** There is no perfect additive
code of order `e` with `2 ≤ e`, `p ≤ e` and `e < (n - 1)/2`. -/
theorem qary_perfect_of_le (B : InnerProduct F) (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] {p m : ℕ} (hp : p.Prime) (hF : Fintype.card F = p ^ m)
    (hq3 : 3 ≤ p ^ m) {e : ℕ} (hP : IsPerfect (Y : Set (ι → F)) e) (he : 2 ≤ e)
    (hpe : p ≤ e) (hn : 2 * e + 2 ≤ Fintype.card ι) : False := by
  set n := Fintype.card ι with hn_def
  set q := p ^ m with hq_def
  set W := dualWeights B Y with hW
  have hp2 := hp.two_le
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [q, h] at hq3
    · exact h
  have hen : e ≤ n := by omega
  have hc : W.card = e := card_dualWeights B Y hP hen
  -- the sphere size is a power of `p`
  have hsph := card_mul_sphere Y hP
  rw [hF, ← pow_mul] at hsph
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left _ hsph)
  -- product identities
  have h0 := prod_dualWeights B Y hP hen
  have h1 := prod_dualWeights_sub_one B Y hP hen (by omega)
  have hN := prod_card_sub_dualWeights B Y hP hen (by omega)
  rw [hF] at h0 h1 hN
  rw [← hn_def, ← hW] at h0 h1 hN
  set N := n - 1 with hN_def
  have hDpos : 0 < N.descFactorial e := Nat.descFactorial_pos.mpr (by omega)
  have hwn : ∀ w ∈ W, w < n := by
    intro w hw
    by_contra hlt
    have : ∏ w ∈ W, (n - w) = 0 := Finset.prod_eq_zero hw (by omega)
    rw [this, mul_zero] at hN
    omega
  have hw1 : ∀ w ∈ W, 1 ≤ w := fun w hw => one_le_of_mem_dualWeights hw
  -- a zero at least `p` times another
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_prime_mul_le hp W (fun w hw => hw1 w hw) hc hpe
    (a := m * e) (b := r) (by rw [pow_mul, h0, hr])
  have hx2 : 2 * x ≤ n + 1 := by
    have := hwn y hy
    have : 2 * x ≤ p * x := Nat.mul_le_mul_right _ hp2
    omega
  -- the size bound `5 N ≤ 16 q e (e - 1)`
  have hsize : 5 * N ≤ 16 * q * e * (e - 1) := by
    by_contra hbig
    push Not at hbig
    set k := q - 1 with hk
    have hq1 : q = k + 1 := by omega
    have hk1 : 2 ≤ k := by omega
    -- real-valued data
    set a : ℕ → ℝ := fun w => ((w - 1 : ℕ) : ℝ)
    set b : ℕ → ℝ := fun w => ((n - w : ℕ) : ℝ)
    have hab : ∀ w ∈ W, a w + b w = N := by
      intro w hw
      have := hw1 w hw
      have := hwn w hw
      simp only [a, b]
      rw [← Nat.cast_add, show w - 1 + (n - w) = N by omega]
    have hbnd : ∀ w ∈ W, a w ^ k * b w ≤ (k : ℝ) ^ k * (N : ℝ) ^ (k + 1) / (k + 1) ^ (k + 1) := by
      intro w hw
      have := amgm_pow k (a w) (b w) (by positivity) (by positivity)
      rw [hab w hw] at this
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hbx : a x ^ k * b x ≤ (N : ℝ) ^ (k + 1) / 2 ^ (k + 1) := by
      have hle : a x ≤ b x := by
        simp only [a, b]
        exact_mod_cast (show x - 1 ≤ n - x by omega)
      have := half_pow k (by omega) (a x) (b x) (by positivity) hle
      rw [hab x hx] at this
      rw [le_div_iff₀ (by positivity)]
      linarith
    -- the product over all zeros
    have hprod : ∏ w ∈ W, (a w ^ k * b w) ≤ (N : ℝ) ^ (k + 1) / 2 ^ (k + 1) *
        ((k : ℝ) ^ k * (N : ℝ) ^ (k + 1) / (k + 1) ^ (k + 1)) ^ (e - 1) := by
      rw [← Finset.mul_prod_erase W _ hx]
      have hcard : (W.erase x).card = e - 1 := by rw [Finset.card_erase_of_mem hx, hc]
      apply mul_le_mul hbx _ (by positivity) (by positivity)
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun w _ => by positivity)
        fun w hw => hbnd w (Finset.mem_of_mem_erase hw)
    -- the product identity
    have hid : ((k : ℝ) + 1) ^ (e * (k + 1)) * ∏ w ∈ W, (a w ^ k * b w) =
        (k : ℝ) ^ (e * k) * (N.descFactorial e : ℝ) ^ (k + 1) := by
      have h1' : (q : ℝ) ^ e * ∏ w ∈ W, a w = (k : ℝ) ^ e * N.descFactorial e := by
        simp only [a]; exact_mod_cast h1
      have hN' : (q : ℝ) ^ e * ∏ w ∈ W, b w = N.descFactorial e := by
        simp only [b]; exact_mod_cast hN
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      calc ((k : ℝ) + 1) ^ (e * (k + 1)) * ((∏ w ∈ W, a w) ^ k * ∏ w ∈ W, b w)
          = ((((k : ℝ) + 1) ^ e * ∏ w ∈ W, a w)) ^ k * (((k : ℝ) + 1) ^ e * ∏ w ∈ W, b w) := by
            ring
        _ = ((k : ℝ) ^ e * N.descFactorial e) ^ k * N.descFactorial e := by
            rw [show ((k : ℝ) + 1) = (q : ℝ) by rw [hq1]; push_cast; ring, h1', hN']
        _ = (k : ℝ) ^ (e * k) * (N.descFactorial e : ℝ) ^ (k + 1) := by ring
    -- combine: `32 (N)_e^q ≤ 27 N^(eq)`
    have hcq := cq_bound q hq3
    rw [hq1, show k + 1 - 1 = k by omega] at hcq
    have hcqR : (32 : ℝ) * ((k : ℝ) + 1) ^ (k + 1) ≤ 27 * 2 ^ (k + 1) * (k : ℝ) ^ k := by
      exact_mod_cast hcq
    have hNpos : (0 : ℝ) < N := by
      have : 1 ≤ N := by omega
      exact_mod_cast this
    have hmain : 32 * (N.descFactorial e : ℝ) ^ (k + 1) ≤ 27 * (N : ℝ) ^ (e * (k + 1)) := by
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have step1 : (k : ℝ) ^ (e * k) * (N.descFactorial e : ℝ) ^ (k + 1) ≤
          ((k : ℝ) + 1) ^ (e * (k + 1)) * ((N : ℝ) ^ (k + 1) / 2 ^ (k + 1) *
            ((k : ℝ) ^ k * (N : ℝ) ^ (k + 1) / (k + 1) ^ (k + 1)) ^ (e - 1)) := by
        rw [← hid]
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
      have he1 : e = e - 1 + 1 := by omega
      -- simplify the right-hand side
      have hrhs : ((k : ℝ) + 1) ^ (e * (k + 1)) * ((N : ℝ) ^ (k + 1) / 2 ^ (k + 1) *
            ((k : ℝ) ^ k * (N : ℝ) ^ (k + 1) / (k + 1) ^ (k + 1)) ^ (e - 1)) =
          ((k : ℝ) + 1) ^ (k + 1) / 2 ^ (k + 1) * (k : ℝ) ^ (k * (e - 1)) *
            (N : ℝ) ^ (e * (k + 1)) := by
        have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
        have := aux_rhs ((k : ℝ) + 1) ((k : ℝ) ^ k) N hk0 (k + 1) (e - 1)
        rw [show e - 1 + 1 = e by omega, ← pow_mul] at this
        exact this
      rw [hrhs] at step1
      have hkk : (k : ℝ) ^ (e * k) = (k : ℝ) ^ k * (k : ℝ) ^ (k * (e - 1)) := by
        rw [← pow_add]; congr 1
        obtain ⟨t, ht⟩ : ∃ t, e = t + 1 := ⟨e - 1, by omega⟩
        rw [ht, Nat.add_sub_cancel]; ring
      rw [hkk] at step1
      have hpos2 : (0 : ℝ) < (k : ℝ) ^ (k * (e - 1)) := by positivity
      have step2 : (k : ℝ) ^ k * (N.descFactorial e : ℝ) ^ (k + 1) ≤
          ((k : ℝ) + 1) ^ (k + 1) / 2 ^ (k + 1) * (N : ℝ) ^ (e * (k + 1)) := by
        have := step1
        nlinarith [mul_pos hpos2 (pow_pos hkpos k)]
      have hpow2 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hpow2] at step2
      have hDN : 0 ≤ (N : ℝ) ^ (e * (k + 1)) := by positivity
      have hkpow : (0 : ℝ) < (k : ℝ) ^ k := by positivity
      have hc := mul_le_mul_of_nonneg_right hcqR hDN
      have hmul : (2 ^ (k + 1) * (k : ℝ) ^ k) * (32 * (N.descFactorial e : ℝ) ^ (k + 1)) ≤
          (2 ^ (k + 1) * (k : ℝ) ^ k) * (27 * (N : ℝ) ^ (e * (k + 1))) := by
        linarith
      exact le_of_mul_le_mul_left hmul (by positivity)
    -- lower bound `(N)_e ≥ N^e (1 - s)`
    have hlow := descFactorial_lower N (e - 1)
    rw [show e - 1 + 1 = e by omega] at hlow
    have hcoef : ((e - 1 : ℕ) : ℝ) + 1 = e := by push_cast [show 1 ≤ e by omega]; ring
    set s : ℝ := (e : ℝ) * ((e - 1 : ℕ) : ℝ) / (2 * N)
    have hlowR : (N : ℝ) ^ e * (1 - s) ≤ (N.descFactorial e : ℝ) := by
      have hQ := (Rat.cast_le (K := ℝ)).mpr hlow
      push_cast at hQ
      have hpe1 : (N : ℝ) ^ e = (N : ℝ) ^ (e - 1) * N := by
        rw [← pow_succ]; congr 1; omega
      have heq : (N : ℝ) ^ (e - 1) * N * (1 - s) = (N : ℝ) ^ (e - 1) * ((N : ℝ) -
            (((e - 1 : ℕ) : ℝ) + 1) * ((e - 1 : ℕ) : ℝ) / 2) := by
        simp only [s]; rw [hcoef]; field_simp
      rw [hpe1, heq]
      exact hQ
    have hs : s < 5 / (32 * q) := by
      simp only [s]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : ((16 * q * e * (e - 1) : ℕ) : ℝ) < ((5 * N : ℕ) : ℝ) := by exact_mod_cast hbig
      push_cast [show 1 ≤ e by omega] at this ⊢
      nlinarith
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by
      have : (5 : ℝ) / (32 * q) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (3 : ℝ) ≤ q := by exact_mod_cast hq3
        linarith
      linarith
    -- Bernoulli
    have hbern : 1 - (q : ℝ) * s ≤ (1 - s) ^ q := by
      have := one_add_mul_le_pow (a := -s) (by linarith) q
      simpa [sub_eq_add_neg, mul_neg] using this
    have hq' : (q : ℝ) = k + 1 := by rw [hq1]; push_cast; ring
    have hpowle : ((N : ℝ) ^ e * (1 - s)) ^ q ≤ (N.descFactorial e : ℝ) ^ q :=
      pow_le_pow_left₀ (by positivity) hlowR q
    rw [mul_pow, ← pow_mul] at hpowle
    have hqs : (q : ℝ) * s < 5 / 32 := by
      have hqpos : (0 : ℝ) < q := by positivity
      calc (q : ℝ) * s < q * (5 / (32 * q)) := mul_lt_mul_of_pos_left hs hqpos
        _ = 5 / 32 := by field_simp
    have hNpow : (0 : ℝ) < (N : ℝ) ^ (e * q) := by positivity
    rw [show k + 1 = q by omega] at hmain
    have c1 := mul_le_mul_of_nonneg_left hbern hNpow.le
    have c3 := mul_lt_mul_of_pos_left hqs hNpow
    nlinarith
  -- the divisibility lower bound `p^(me - ⌊e/(p-1)⌋) ≤ N`
  have hlo : p ^ (m * e - e / (p - 1)) ≤ N := by
    have hdvd : p ^ (m * e) ∣ N.descFactorial e := by
      rw [pow_mul, ← hN]; exact Dvd.intro _ rfl
    have hval := (Nat.Prime.pow_dvd_iff_le_factorization hp hDpos.ne').mp hdvd
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero e) (Nat.choose_pos (by omega)).ne',
      FunLike.coe_add, Pi.add_apply] at hval
    have h1' := Nat.factorization_factorial_le_div_pred hp e
    have h2' := @Nat.factorization_choose_le_log p N e
    calc p ^ (m * e - e / (p - 1)) ≤ p ^ Nat.log p N := Nat.pow_le_pow_right hp.pos (by omega)
      _ ≤ N := Nat.pow_log_le_self p (by omega)
  -- the box
  have hhi : 5 * (n - 1) ≤ 16 * p ^ m * e * (e - 1) := hsize
  have hX : 16 * q * e * (e - 1) ≤ 16 * (q * (e * e)) := by
    have : e - 1 ≤ e := Nat.sub_le e 1
    calc 16 * q * e * (e - 1) = 16 * (q * (e * (e - 1))) := by ring
      _ ≤ 16 * (q * (e * e)) := by gcongr
  have hQ : 0 < q * (e * e) := by positivity
  have hE : p ^ (m * e - e / (p - 1)) < 4 * (q * (e * e)) := by omega
  obtain ⟨E, hEdef, hE1, hE2⟩ := exp_box p m e hp2 hm1 he hpe hq3
  have hpE : p ^ E < 4 * (e * e) := by
    have h' : q * p ^ E < q * (4 * (e * e)) := by
      calc q * p ^ E = p ^ (m + E) := by rw [pow_add]
        _ < 4 * (q * (e * e)) := by rw [← hEdef]; exact hE
        _ = q * (4 * (e * e)) := by ring
    exact Nat.lt_of_mul_lt_mul_left h'
  have h2E : 2 ^ E ≤ p ^ E := Nat.pow_le_pow_left hp2 E
  have h5 : 2 ^ E < 4 * (e * e) := lt_of_le_of_lt h2E hpE
  have he40 : e ≤ 40 := by
    by_contra h
    push Not at h
    have h1 := pow_gt_e4 e (by omega)
    have h3 : 2 ^ (e - 2) ≤ 2 ^ (2 * E) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ (2 * E) < 16 * e ^ 4 := by
      rw [pow_mul']
      calc (2 ^ E) ^ 2 < (4 * (e * e)) ^ 2 := Nat.pow_lt_pow_left h5 (by norm_num)
        _ = 16 * e ^ 4 := by ring
    omega
  have hm14 : m ≤ 14 := by
    by_contra h
    push Not at h
    have : 2 ^ 13 ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : e * e ≤ 40 * 40 := Nat.mul_le_mul he40 he40
    omega
  have hgood := QaryCheck.goodQ p m e n hp2 (by omega) hm1 hm14 hpe he40 hq3 hn hlo hhi
  apply hgood
  refine ⟨?_, r, ?_⟩
  · rw [← hN]; exact Dvd.intro _ rfl
  · exact hr

end Delsarte.Perfect
