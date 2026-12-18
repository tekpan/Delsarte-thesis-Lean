module
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic

@[expose] public section

/-! # Exact finite interpolation in an algebra of block-constant functions -/
namespace Delsarte.FiniteFunctionAlgebra
open Finset
noncomputable section
variable {X K R : Type*} [Field R]

/-- Functions constant on the fibers of a map form a subalgebra. -/
def blockAlgebra (q : X → K) : Subalgebra R (X → R) where
  carrier := {f | ∀ x y, q x = q y → f x = f y}
  zero_mem' := by
    change ∀ x y, q x = q y → (0 : R) = 0
    intros; rfl
  add_mem' hf hg x y h := by simp [hf x y h, hg x y h]
  mul_mem' hf hg x y h := by simp [hf x y h, hg x y h]
  algebraMap_mem' r := by
    change ∀ x y, q x = q y → r = r
    intros; rfl

/-- The zero-one indicator of one fiber. -/
def blockIndicator (q : X → K) (k : K) : X → R := by
  classical
  exact fun x => if q x = k then 1 else 0

/-- Choose one representative of each nonempty fiber. -/
def representative (q : X → K) (hq : Function.Surjective q) (k : K) : X :=
  Classical.choose (hq k)

/-- The chosen representative has its specified fiber label. -/
theorem representative_spec (q : X → K) (hq : Function.Surjective q) (k : K) :
    q (representative q hq k) = k := Classical.choose_spec (hq k)

variable [Fintype K]

/-- Evaluation on one representative per fiber identifies the block algebra with `K → R`. -/
def blockEquiv (q : X → K) (hq : Function.Surjective q) :
    blockAlgebra (R := R) q ≃ₐ[R] (K → R) where
  toFun f k := f.val (representative q hq k)
  invFun f := ⟨fun x => f (q x), by intro x y h; simp [h]⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    exact f.property (representative q hq (q x)) x (representative_spec q hq (q x))
  right_inv f := by ext k; simp [representative_spec]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dimension of the fiber-constant algebra equals the number of fibers. -/
theorem blockAlgebra_finrank (q : X → K) (hq : Function.Surjective q) :
    Module.finrank R (blockAlgebra (R := R) q) = Fintype.card K := by
  simpa using (blockEquiv (R := R) q hq).toLinearEquiv.finrank_eq

/-- An exact finite form of the separating-algebra argument: all fiber indicators
belong to any subalgebra that separates different fibers and is constant within them. -/
theorem blockIndicator_mem (q : X → K) (hq : Function.Surjective q)
    (A : Subalgebra R (X → R)) (hconst : A ≤ blockAlgebra q)
    (hsep : ∀ x y, q x ≠ q y → ∃ f ∈ A, f x ≠ f y) (k : K) :
    blockIndicator (R := R) q k ∈ A := by
  classical
  let L := {l : K // l ≠ k}
  have hex (l : L) : ∃ f ∈ A,
      f (representative q hq k) ≠ f (representative q hq l.val) := by
    apply hsep
    simpa [representative_spec] using l.property.symm
  let f (l : L) : X → R := (hex l).choose
  have hfa (l : L) : f l ∈ A := (hex l).choose_spec.1
  have hfd (l : L) : f l (representative q hq k) -
      f l (representative q hq l.val) ≠ 0 :=
    sub_ne_zero.mpr (hex l).choose_spec.2
  let g (l : L) : X → R :=
    (f l (representative q hq k) - f l (representative q hq l.val))⁻¹ •
      (f l - algebraMap R (X → R) (f l (representative q hq l.val)))
  have hg (l : L) : g l ∈ A :=
    A.smul_mem (A.sub_mem (hfa l) (A.algebraMap_mem _)) _
  have hprod : (∏ l : L, g l) ∈ A := A.prod_mem (fun l _ => hg l)
  have heq : (∏ l : L, g l) = blockIndicator (R := R) q k := by
    funext x
    simp only [Finset.prod_apply, blockIndicator]
    by_cases hx : q x = k
    · rw [ite_eq_left hx]
      apply Finset.prod_eq_one
      intro l _
      have hf := hconst (hfa l) x (representative q hq k) (by simpa [representative_spec] using hx)
      simpa [g, Pi.smul_apply, smul_eq_mul, hf] using inv_mul_cancel₀ (hfd l)
    · rw [ite_eq_right hx]
      let l : L := ⟨q x, hx⟩
      apply Finset.prod_eq_zero (mem_univ l)
      have hf := hconst (hfa l) x (representative q hq l.val) (by simp [l, representative_spec])
      simp [g, Pi.smul_apply, smul_eq_mul, hf]
  rwa [heq] at hprod

/-- A finite subalgebra separating the fibers consists of every fiber-constant function. -/
theorem eq_blockAlgebra (q : X → K) (hq : Function.Surjective q)
    (A : Subalgebra R (X → R)) (hconst : A ≤ blockAlgebra q)
    (hsep : ∀ x y, q x ≠ q y → ∃ f ∈ A, f x ≠ f y) : A = blockAlgebra q := by
  classical
  apply le_antisymm hconst
  intro f hf
  have heq : (∑ k, f (representative q hq k) • blockIndicator (R := R) q k) = f := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, blockIndicator, mul_ite,
      mul_one, mul_zero]
    simpa [eq_comm] using hf (representative q hq (q x)) x (representative_spec q hq (q x))
  rw [← heq]
  apply A.sum_mem
  intro k _
  exact A.smul_mem (blockIndicator_mem q hq A hconst hsep k) _

end
end Delsarte.FiniteFunctionAlgebra
