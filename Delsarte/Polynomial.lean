module
public import Delsarte.AssociationScheme.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-! # Polynomial presentations and the annihilator kernel -/
namespace Delsarte.PolynomialTheory
open Polynomial Finset
noncomputable section

/-- The polynomial presentation used in the definition of a polynomial scheme.
Orthogonality is not a field of this structure and must be proved separately. -/
structure Presentation {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) where
  /-- Spectral or relation nodes, in the chosen order. -/
  node : Fin (n + 1) → ℝ
  /-- The principal node is zero. -/
  node_zero : node 0 = 0
  /-- All nodes are nonnegative. -/
  node_nonneg : ∀ i, 0 ≤ node i
  /-- Distinct indices specify distinct nodes. -/
  node_injective : Function.Injective node
  /-- The polynomial associated with each column. -/
  poly : Fin (n + 1) → ℝ[X]
  /-- No column polynomial is the zero polynomial, including the zeroth column. -/
  nonzero : ∀ j, poly j ≠ 0
  /-- The column index is the actual degree, not merely a degree bound. -/
  degree : ∀ j, (poly j).natDegree = j.val
  /-- Polynomial evaluation recovers the matrix entry. -/
  values : ∀ i j, (poly j).eval (node i) = Q i j

/-- The annihilator polynomial, normalized to the prescribed value at zero. -/
def annihilator (w : ℝ) (nodes : Finset ℝ) : ℝ[X] :=
  C w * ∏ z ∈ nodes, (1 - C z⁻¹ * X)

/-- The annihilator has value `w` at zero. -/
theorem annihilator_eval_zero (w : ℝ) (nodes : Finset ℝ) :
    (annihilator w nodes).eval 0 = w := by
  classical
  simp [annihilator, eval_prod]

/-- Every specified nonzero node is a root of the annihilator. -/
theorem annihilator_eval_mem (w z : ℝ) (nodes : Finset ℝ)
    (hz : z ∈ nodes) (hne : z ≠ 0) :
    (annihilator w nodes).eval z = 0 := by
  classical
  simp only [annihilator, eval_mul, eval_C, eval_prod]
  have hp : (∏ a ∈ nodes, eval z (1 - C a⁻¹ * X)) = 0 := by
    apply Finset.prod_eq_zero hz
    simp [hne]
  rw [hp, mul_zero]

/-- The entrywise annihilator identity underlying original Theorem 5.20.
The characteristic-matrix expansion and absolute rank bound remain separate. -/
theorem annihilator_kernel {A : Type*} [DecidableEq A] (Y : Finset A)
    (z : A → A → ℝ) (nodes : Finset ℝ) (w : ℝ)
    (hdiag : ∀ x ∈ Y, z x x = 0)
    (hoff : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → z x y ∈ nodes ∧ z x y ≠ 0) :
    (fun x y : Y => (annihilator w nodes).eval (z x y)) =
      w • (1 : Matrix Y Y ℝ) := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [hdiag x x.property, annihilator_eval_zero]
  · have hne : (x : A) ≠ y := by
      intro h
      exact hxy (Subtype.ext h)
    obtain ⟨hn, hz⟩ := hoff x x.property y y.property hne
    simp [annihilator_eval_mem w (z x y) nodes hn hz, hxy]

end
end Delsarte.PolynomialTheory
