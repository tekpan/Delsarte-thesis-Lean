module
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

@[expose] public section

/-!
# Krawtchouk numbers (original Section 4.1)

For a length `n` and an alphabet size `q`, the Krawtchouk number

`K_k(i) = ∑_{h + l = k} (-1)^h (i choose h) (q - 1)^l (n - i choose l)`

is the coefficient of `z^k` in `(1 - z)^i (1 + (q - 1) z)^(n - i)` (original (4.3)).
It is an integer, so we define it over `ℤ`; this makes exact numerical
certificates decidable by the kernel.

The main combinatorial identity, `sum_powersetCard_prod_eq_krawtchouk`, evaluates
`∑_{|S| = k} ∏_{t ∈ S} c_t` where `c_t = -1` on a set `D` of size `i` and
`c_t = q - 1` outside `D`. It is the common source of the formulas `Q = K` and
`P = K` for the Hamming scheme.
-/

namespace Delsarte.Hamming
open Finset Polynomial

/-- The Krawtchouk number `K_k(i)` for length `n` over an alphabet of size `q`. -/
def krawtchouk (n q k i : ℕ) : ℤ :=
  ∑ p ∈ antidiagonal k,
    (-1) ^ p.1 * (i.choose p.1 : ℤ) * (((q : ℤ) - 1) ^ p.2 * ((n - i).choose p.2 : ℤ))

/-- `K_0(i) = 1`. -/
@[simp] theorem krawtchouk_zero_left (n q i : ℕ) : krawtchouk n q 0 i = 1 := by
  simp [krawtchouk]

/-- `K_k(0) = (n choose k) (q - 1)^k`, the valency of the `k`th Hamming relation. -/
theorem krawtchouk_zero_right (n q k : ℕ) :
    krawtchouk n q k 0 = ((q : ℤ) - 1) ^ k * (n.choose k : ℤ) := by
  unfold krawtchouk
  rw [Finset.sum_eq_single (0, k)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have ha : a ≠ 0 := by
      intro h
      subst h
      simp only [mem_antidiagonal, zero_add] at hab
      exact hne (by rw [hab])
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ha)]
  · simp

/-- `K_1(i) = (q - 1)(n - i) - i`. -/
theorem krawtchouk_one_left (n q i : ℕ) :
    krawtchouk n q 1 i = ((q : ℤ) - 1) * ((n - i : ℕ) : ℤ) - i := by
  simp [krawtchouk, Finset.Nat.antidiagonal_succ]
  ring

variable {R : Type*} [CommRing R]

/-- The coefficients of `(1 + a z)^m`. -/
theorem coeff_one_add_C_mul_X_pow (a : R) (m k : ℕ) :
    ((1 + C a * X) ^ m).coeff k = a ^ k * (m.choose k : R) := by
  rw [add_comm, add_pow, finsetSum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C,
    coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hk)]

/-- Expanding `∏ (1 + c_t z)` gives the elementary symmetric sums as coefficients. -/
theorem coeff_prod_one_add {ι : Type*} (s : Finset ι) (c : ι → R) (k : ℕ) :
    (∏ t ∈ s, (1 + C (c t) * X)).coeff k = ∑ T ∈ s.powersetCard k, ∏ t ∈ T, c t := by
  classical
  have h : ∏ t ∈ s, (1 + C (c t) * X) =
      ∑ T ∈ s.powerset, C (∏ t ∈ T, c t) * X ^ T.card := by
    rw [show (∏ t ∈ s, (1 + C (c t) * X)) = ∏ t ∈ s, (C (c t) * X + 1) by
      simp [add_comm]]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, map_prod]
  rw [h, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext T
  simp [Finset.mem_powersetCard, eq_comm]

/-- The generating polynomial of the Krawtchouk numbers. -/
theorem coeff_krawtchouk_generating (n q k i : ℕ) :
    ((1 + C (-1 : R) * X) ^ i * (1 + C ((q : R) - 1) * X) ^ (n - i)).coeff k =
      (krawtchouk n q k i : R) := by
  rw [coeff_mul]
  simp only [coeff_one_add_C_mul_X_pow, krawtchouk]
  push_cast
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- **The Krawtchouk counting identity.** If `c_t = -1` on `D` and `c_t = q - 1`
off `D`, then `∑_{|S| = k} ∏_{t ∈ S} c_t = K_k(|D|)`. -/
theorem sum_powersetCard_prod_eq_krawtchouk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Finset ι) (q k : ℕ) :
    ∑ S ∈ (univ : Finset ι).powersetCard k,
        ∏ t ∈ S, (if t ∈ D then (-1 : R) else (q : R) - 1) =
      (krawtchouk (Fintype.card ι) q k D.card : R) := by
  rw [← coeff_prod_one_add, ← coeff_krawtchouk_generating]
  congr 1
  simp only [apply_ite C, apply_ite (fun r : R[X] => 1 + r * X)]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  congr 2
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]

end Delsarte.Hamming
