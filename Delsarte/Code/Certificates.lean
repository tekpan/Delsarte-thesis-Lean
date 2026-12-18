module
public import Delsarte.LinearProgramming

@[expose] public section

/-! # An exact rational LP certificate

The matrix is specified by the Johnson Eberlein formula. Its identification
with a constructed Johnson association scheme is not asserted in this module.
-/
namespace Delsarte.Certificates
open Finset

/-- The finite Eberlein expression, evaluated at natural indices. -/
def eberlein (n v k j : ℕ) : ℚ :=
  ∑ t ∈ range (k + 1), (-1 : ℚ) ^ (k - t) *
    (Nat.choose (n - t) (k - t) : ℚ) *
    (Nat.choose (n - j) t : ℚ) * (Nat.choose (v - n + t - j) t : ℚ)

/-- The multiplicity expression; the special case avoids truncated subtraction at zero. -/
def multiplicity (v j : ℕ) : ℚ :=
  if j = 0 then 1 else (Nat.choose v j : ℚ) - (Nat.choose v (j - 1) : ℚ)

/-- The six-by-six rational matrix specified by the parameters `J(5,12)`. -/
def johnsonQ (i j : Fin 6) : ℚ :=
  multiplicity 12 j.val * eberlein 5 12 i.val j.val /
    ((Nat.choose 5 i.val : ℚ) * (Nat.choose 7 i.val : ℚ))

/-- The allowed distances in the source's numerical example. -/
def allowed (i : Fin 6) : Prop := i = 0 ∨ 3 ≤ i.val

/-- An explicit feasible distribution of objective `396/25`. -/
def primal : Fin 6 → ℚ := ![1, 0, 0, 14, 0, 21 / 25]

/-- The exact matching dual certificate. -/
def dual : Fin 6 → ℚ := ![1, 77 / 125, 56 / 375, 0, 0, 0]

/-- The source's real LP objective must not be confused with its integer floor. -/
theorem objective : (∑ i, primal i) = 396 / 25 := by
  norm_num [primal, Fin.sum_univ_succ]

/-- Every primal entry and every transform entry is nonnegative. -/
theorem primal_feasible :
    primal 0 = 1 ∧ (∀ i, 0 ≤ primal i) ∧
    (∀ i, ¬ allowed i → primal i = 0) ∧
    (∀ j, 0 ≤ ∑ i, primal i * johnsonQ i j) := by
  unfold allowed
  decide +kernel

/-- The dual coefficients are nonnegative and satisfy all allowed-distance inequalities. -/
theorem dual_feasible :
    dual 0 = 1 ∧ (∀ j, 0 ≤ dual j) ∧
    (∀ i, allowed i → i ≠ 0 → (∑ j, dual j * johnsonQ i j) ≤ 0) ∧
    (∑ j, dual j * johnsonQ 0 j) = 396 / 25 := by
  unfold allowed
  decide +kernel

/-- The rational feasible value is strictly larger than fifteen. -/
theorem objective_gt_fifteen : (15 : ℚ) < ∑ i, primal i := by
  rw [objective]
  norm_num

/-- The first column of the specified Johnson matrix is constant one. -/
theorem johnsonQ_zero : ∀ i, johnsonQ i 0 = 1 := by
  decide +kernel

/-- No real-valued optimization is used: weak duality gives the rational
upper bound for every feasible rational vector, and `primal` attains it. -/
theorem upper_bound (a : Fin 6 → ℚ) (ha0 : a 0 = 1)
    (ha : ∀ i, 0 ≤ a i) (hsupport : ∀ i, ¬ allowed i → a i = 0)
    (htransform : ∀ j, 0 ≤ ∑ i, a i * johnsonQ i j) :
    (∑ i, a i) ≤ 396 / 25 := by
  have hd := dual_feasible
  have h := Delsarte.LinearProgramming.weak_duality johnsonQ a dual
    johnsonQ_zero ha0 hd.1 hd.2.1 htransform ?_
  · simpa only [Delsarte.LinearProgramming.dualValue, hd.2.2.2] using h
  · intro i hi
    by_cases him : allowed i
    · exact mul_nonpos_of_nonneg_of_nonpos (ha i) (hd.2.2.1 i him hi)
    · rw [hsupport i him, zero_mul]

end Delsarte.Certificates
