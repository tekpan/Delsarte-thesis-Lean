module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
# A finite check for perfect codes over larger alphabets

For a prime `p ≤ 40`, `1 ≤ m ≤ 14` with `q = p^m ≥ 3`, and `max(2, p) ≤ e ≤ 40`, no
length `n ≥ 2e + 2` with `p^(me - ⌊e/(p - 1)⌋) ≤ n - 1 ≤ 16 q e (e - 1)/5` satisfies
both `q^e ∣ (n - 1)(n - 2)⋯(n - e)` and "the sphere size `∑_{j ≤ e} (n choose j)(q - 1)^j`
is a power of `p`". The check runs in the Lean kernel.
-/

namespace Delsarte.Perfect.QaryCheck

open Finset

/-- `(n choose j, ∑_{i ≤ j} (n choose i)(q - 1)^i)`. -/
def sphq (n q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | j + 1 => ((sphq n q j).1 * (n - j) / (j + 1),
      (sphq n q j).2 + (sphq n q j).1 * (n - j) / (j + 1) * (q - 1) ^ (j + 1))

theorem sphq_eq (n q j : ℕ) :
    sphq n q j = (n.choose j, ∑ i ∈ range (j + 1), n.choose i * (q - 1) ^ i) := by
  induction j with
  | zero => simp [sphq]
  | succ j ih =>
    have hc : n.choose j * (n - j) / (j + 1) = n.choose (j + 1) := by
      rw [← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos j)
    simp only [sphq, ih, hc, Finset.sum_range_succ _ (j + 1)]

/-- Strip factors of `q`, with fuel. -/
def strip (q : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | k + 1, v => if v % q = 0 ∧ v ≠ 0 then strip q k (v / q) else v

theorem strip_pow (q : ℕ) (hq : 2 ≤ q) (k r : ℕ) (h : r ≤ k) : strip q k (q ^ r) = 1 := by
  induction k generalizing r with
  | zero => simp [Nat.le_zero.mp h, strip]
  | succ k ih =>
    rcases r with _ | r
    · simp [strip, Nat.mod_eq_of_lt (show 1 < q by omega)]
    · have h0 : q ^ (r + 1) % q = 0 := by simp [pow_succ]
      have hne : q ^ (r + 1) ≠ 0 := by positivity
      simp only [strip, h0, ne_eq, hne, not_false_eq_true, and_self, ↓reduceIte]
      rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
      exact ih r (by omega)

/-- The test for one length, given `A = (n - 1)(n - 2)⋯(n - e)`. -/
def testq (p q e n A : ℕ) : Bool :=
  A % q ^ e != 0 || strip p (sphq n q e).2 (sphq n q e).2 != 1

/-- The property established for one length. -/
def GoodQ (p q e n : ℕ) : Prop :=
  ¬ (q ^ e ∣ (n - 1).descFactorial e ∧
    ∃ r, ∑ j ∈ range (e + 1), n.choose j * (q - 1) ^ j = p ^ r)

theorem goodQ_of_test {p q e n : ℕ} (hp : 2 ≤ p)
    (h : testq p q e n ((n - 1).descFactorial e) = true) : GoodQ p q e n := by
  rintro ⟨hd, r, hr⟩
  unfold testq at h
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with h | h
  · exact h (Nat.mod_eq_zero_of_dvd hd)
  · apply h
    rw [sphq_eq, hr]
    exact strip_pow p hp _ _ (Nat.lt_pow_self (by omega)).le

/-- Slide `n` over `k` consecutive values. -/
def loopq (p q e : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, A => testq p q e n A && loopq p q e k (n + 1) (A * n / (n - e))

theorem descFactorial_step (n e : ℕ) (h : e < n) :
    (n - 1).descFactorial e * n / (n - e) = n.descFactorial e := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := Nat.succ_descFactorial m e
  rw [Nat.add_sub_cancel, mul_comm, ← this]
  exact Nat.mul_div_cancel_left _ (by omega)

theorem goodQ_of_loop (p q e : ℕ) (hp : 2 ≤ p) (k : ℕ) : ∀ n, e < n →
    loopq p q e k n ((n - 1).descFactorial e) = true →
    ∀ m, n ≤ m → m < n + k → GoodQ p q e m := by
  induction k with
  | zero => intro n _ _ m h1 h2; omega
  | succ k ih =>
    intro n hen h m h1 h2
    simp only [loopq, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact goodQ_of_test hp h.1
    · rw [descFactorial_step n e hen, show n = n + 1 - 1 by omega] at h
      rw [show n + 1 - 1 = n by omega] at h
      exact ih (n + 1) (by omega) (by simpa using h.2) m (by omega) (by omega)

/-- The check for one triple `(p, m, e)`. -/
def tripleOK (p m e : ℕ) : Bool :=
  decide (p ^ m < 3) || decide (16 * p ^ m * e * (e - 1) / 5 < p ^ (m * e - e / (p - 1))) ||
    loopq p (p ^ m) e (16 * p ^ m * e * (e - 1) / 5 + 2 - max (2 * e + 2) (p ^ (m * e - e / (p - 1)) + 1))
      (max (2 * e + 2) (p ^ (m * e - e / (p - 1)) + 1))
      ((max (2 * e + 2) (p ^ (m * e - e / (p - 1)) + 1) - 1).descFactorial e)

theorem goodQ_of_tripleOK {p m e n : ℕ} (h : tripleOK p m e = true) (hp : 2 ≤ p)
    (hq : 3 ≤ p ^ m) (hn : 2 * e + 2 ≤ n) (hlo : p ^ (m * e - e / (p - 1)) ≤ n - 1)
    (hhi : 5 * (n - 1) ≤ 16 * p ^ m * e * (e - 1)) : GoodQ p (p ^ m) e n := by
  unfold tripleOK at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  have hhi' : n - 1 ≤ 16 * p ^ m * e * (e - 1) / 5 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]; linarith
  rcases h with (h | h) | h
  · omega
  · omega
  · exact goodQ_of_loop p (p ^ m) e hp _ _ (by omega) h n (by omega) (by omega)

/-- The whole check. -/
def checkQ : Bool :=
  (List.range 39).all fun p => (List.range 14).all fun m => (List.range 39).all fun e =>
    tripleOK (p + 2) (m + 1) (e + 2) || decide (e + 2 < p + 2)

set_option maxRecDepth 1000000 in
theorem checkQ_eq : checkQ = true := by decide +kernel

/-- **The finite part of the nonexistence proof for `q ≥ 3`.** -/
theorem goodQ (p m e n : ℕ) (hp : 2 ≤ p) (hp40 : p ≤ 40) (hm1 : 1 ≤ m) (hm : m ≤ 14)
    (hpe : p ≤ e) (he : e ≤ 40) (hq : 3 ≤ p ^ m) (hn : 2 * e + 2 ≤ n)
    (hlo : p ^ (m * e - e / (p - 1)) ≤ n - 1)
    (hhi : 5 * (n - 1) ≤ 16 * p ^ m * e * (e - 1)) : GoodQ p (p ^ m) e n := by
  have h := checkQ_eq
  unfold checkQ at h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  have h' := h (p - 2) (by omega) (m - 1) (by omega) (e - 2) (by omega)
  rw [show p - 2 + 2 = p by omega, show m - 1 + 1 = m by omega,
    show e - 2 + 2 = e by omega] at h'
  rcases h' with h' | h'
  · exact goodQ_of_tripleOK h' hp hq hn hlo hhi
  · omega

end Delsarte.Perfect.QaryCheck
