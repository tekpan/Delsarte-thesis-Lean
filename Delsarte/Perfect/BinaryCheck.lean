module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
# A finite check for binary perfect codes

For `2 ≤ e ≤ 38` and `2e + 2 ≤ n ≤ 6e(e - 1) + 1`, the only pair satisfying both

* `2^(3e)` divides `(n - 1)(n - 2)⋯(n - e) · (n - 2)⋯(n - e) · (n - 1 - 2e)`, and
* `∑_{j ≤ e} (n choose j)` is a power of `2`,

is `(e, n) = (3, 23)`. The check runs in the Lean kernel (`decide +kernel`, no extra
axioms). It slides along `n`, updating the two falling factorials by one
multiplication and one exact division each, and computes the sphere size only for
the few pairs that pass the `2`-adic test.
-/

namespace Delsarte.Perfect.BinaryCheck

open Finset

/-- The binomial coefficient `n choose j` and the partial sum `∑_{i ≤ j} (n choose i)`. -/
def sph (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | j + 1 => ((sph n j).1 * (n - j) / (j + 1), (sph n j).2 + (sph n j).1 * (n - j) / (j + 1))

theorem sph_eq (n j : ℕ) : sph n j = (n.choose j, ∑ i ∈ range (j + 1), n.choose i) := by
  induction j with
  | zero => simp [sph]
  | succ j ih =>
    have hc : n.choose j * (n - j) / (j + 1) = n.choose (j + 1) := by
      rw [← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos j)
    simp only [sph, ih, hc, Finset.sum_range_succ _ (j + 1)]

/-- Strip factors of two, with fuel. -/
def oddPart : ℕ → ℕ → ℕ
  | 0, v => v
  | k + 1, v => if v % 2 = 0 ∧ v ≠ 0 then oddPart k (v / 2) else v

theorem oddPart_two_pow (k r : ℕ) (h : r ≤ k) : oddPart k (2 ^ r) = 1 := by
  induction k generalizing r with
  | zero => simp [Nat.le_zero.mp h, oddPart]
  | succ k ih =>
    rcases r with _ | r
    · simp [oddPart]
    · have : 2 ^ (r + 1) % 2 = 0 := by simp [pow_succ]
      simp only [oddPart, this, ne_eq, pow_eq_zero_iff', OfNat.ofNat_ne_zero, false_and,
        not_false_eq_true, and_self, ↓reduceIte]
      rw [pow_succ, Nat.mul_div_cancel _ two_pos]
      exact ih r (by omega)

/-- The property checked for a single pair `(e, n)`. -/
def Good (e n : ℕ) : Prop :=
  ¬ 2 ^ (3 * e) ∣ (n - 1).descFactorial e * (n - 2).descFactorial (e - 1) * (n - 1 - 2 * e) ∨
    (¬ ∃ r, ∑ j ∈ range (e + 1), n.choose j = 2 ^ r) ∨ (e = 3 ∧ n = 23)

/-- The test for one pair, given the two falling factorials. -/
def test (e n A B : ℕ) : Bool :=
  (A * B * (n - 1 - 2 * e)) % 2 ^ (3 * e) != 0 ||
    oddPart ((sph n e).2) ((sph n e).2) != 1 || (e == 3 && n == 23)

theorem good_of_test {e n : ℕ} (h : test e n ((n - 1).descFactorial e)
    ((n - 2).descFactorial (e - 1)) = true) : Good e n := by
  unfold test at h
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with (h | h) | h
  · exact Or.inl fun hd => h (Nat.mod_eq_zero_of_dvd hd)
  · refine Or.inr (Or.inl ?_)
    rintro ⟨r, hr⟩
    apply h
    rw [sph_eq, hr]
    exact oddPart_two_pow _ _ (Nat.lt_two_pow_self).le
  · exact Or.inr (Or.inr h)

/-- Slide `n` over `k` consecutive values. -/
def loop (e : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, n, A, B => test e n A B && loop e k (n + 1) (A * n / (n - e)) (B * (n - 1) / (n - e))

theorem descFactorial_step (n e : ℕ) (h : e < n) :
    (n - 1).descFactorial e * n / (n - e) = n.descFactorial e := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := Nat.succ_descFactorial m e
  rw [Nat.add_sub_cancel, mul_comm, ← this]
  exact Nat.mul_div_cancel_left _ (by omega)

theorem good_of_loop (e : ℕ) (k : ℕ) : ∀ n, e < n → 1 ≤ e →
    loop e k n ((n - 1).descFactorial e) ((n - 2).descFactorial (e - 1)) = true →
    ∀ m, n ≤ m → m < n + k → Good e m := by
  induction k with
  | zero => intro n _ _ _ m h1 h2; omega
  | succ k ih =>
    intro n hen he1 h m h1 h2
    simp only [loop, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact good_of_test h.1
    · have hA : (n - 1).descFactorial e * n / (n - e) = (n + 1 - 1).descFactorial e := by
        rw [Nat.add_sub_cancel]; exact descFactorial_step n e hen
      have hB : (n - 2).descFactorial (e - 1) * (n - 1) / (n - e) =
          (n + 1 - 2).descFactorial (e - 1) := by
        have := descFactorial_step (n - 1) (e - 1) (by omega)
        rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - (e - 1) = n - e by omega] at this
        rw [this, show n + 1 - 2 = n - 1 by omega]
      rw [hA, hB] at h
      exact ih (n + 1) (by omega) he1 h.2 m (by omega) (by omega)

/-- The check for one `e`, over `2e + 2 ≤ n ≤ 6e(e - 1) + 1`. -/
def checkE (e : ℕ) : Bool :=
  loop e (6 * e * (e - 1) + 1 + 1 - (2 * e + 2)) (2 * e + 2)
    ((2 * e + 2 - 1).descFactorial e) ((2 * e + 2 - 2).descFactorial (e - 1))

/-- The check for all `2 ≤ e ≤ E`. -/
def checkAll : ℕ → Bool
  | 0 => true
  | k + 1 => checkAll k && (decide (k + 1 < 2) || checkE (k + 1))

theorem good_of_checkAll (E : ℕ) (h : checkAll E = true) (e n : ℕ) (he : 2 ≤ e)
    (hE : e ≤ E) (hn1 : 2 * e + 2 ≤ n) (hn2 : n ≤ 6 * e * (e - 1) + 1) : Good e n := by
  induction E with
  | zero => omega
  | succ E ih =>
    simp only [checkAll, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le hE with heq | hlt
    · subst heq
      rcases h.2 with h2 | h2
      · omega
      · exact good_of_loop _ _ _ (by omega) (by omega) h2 n hn1 (by omega)
    · exact ih h.1 (by omega)

set_option maxRecDepth 1000000 in
/-- The kernel check up to `e = 38`. -/
theorem checkAll_38 : checkAll 38 = true := by decide +kernel

/-- **The finite part of the binary nonexistence proof.** -/
theorem good (e n : ℕ) (he : 2 ≤ e) (hE : e ≤ 38) (hn1 : 2 * e + 2 ≤ n)
    (hn2 : n ≤ 6 * e * (e - 1) + 1) : Good e n :=
  good_of_checkAll 38 checkAll_38 e n he hE hn1 hn2

end Delsarte.Perfect.BinaryCheck
