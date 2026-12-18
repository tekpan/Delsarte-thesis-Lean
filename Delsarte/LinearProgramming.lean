module
public import Mathlib.Tactic

@[expose] public section

/-! # The finite weak-duality argument used in Delsarte's bound -/
namespace Delsarte.LinearProgramming
open Finset
variable {I R : Type*} [Fintype I] [CommRing R]

/-- The row transform of a distribution by an eigenmatrix. -/
def transform (Q : I → I → R) (a : I → R) (j : I) : R := ∑ i, a i * Q i j

/-- Values of a dual certificate on the relation indices. -/
def dualValue (Q : I → I → R) (β : I → R) (i : I) : R := ∑ j, β j * Q i j

/-- The bilinear pairing can be evaluated by summing over either index first. -/
theorem pairing_identity (Q : I → I → R) (a β : I → R) :
    ∑ i, a i * dualValue Q β i = ∑ j, β j * transform Q a j := by
  simp only [dualValue, transform, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [DecidableEq I] [Zero I] [LinearOrder R] [IsStrictOrderedRing R]

/-- Weak LP duality. Support restrictions are expressed by the signed products
`a i * dualValue Q β i ≤ 0`, so forbidden coordinates need no artificial variables. -/
theorem weak_duality (Q : I → I → R) (a β : I → R)
    (hQ : ∀ i, Q i 0 = 1) (ha0 : a 0 = 1) (hβ0 : β 0 = 1)
    (hβ : ∀ j, 0 ≤ β j) (htransform : ∀ j, 0 ≤ transform Q a j)
    (hdual : ∀ i, i ≠ 0 → a i * dualValue Q β i ≤ 0) :
    ∑ i, a i ≤ dualValue Q β 0 := by
  have lower : (∑ i, a i) ≤ ∑ j, β j * transform Q a j := by
    calc
      (∑ i, a i) = β 0 * transform Q a 0 := by simp [transform, hQ, hβ0]
      _ ≤ ∑ j, β j * transform Q a j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hβ j) (htransform j)) (mem_univ 0)
  have upper : (∑ i, a i * dualValue Q β i) ≤ dualValue Q β 0 := by
    calc
      _ ≤ ∑ i : I, if i = 0 then dualValue Q β 0 else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i = 0
        · simp [hi, ha0]
        · simpa [hi] using hdual i hi
      _ = _ := by simp
  rw [pairing_identity] at upper
  exact lower.trans upper

end Delsarte.LinearProgramming
