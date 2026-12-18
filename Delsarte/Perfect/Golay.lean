module
public import Delsarte.Perfect.Lenstra
public import Delsarte.Hamming.SpherePacking
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# The Golay codes are perfect

The two exceptional perfect codes of Theorem 6.6 are the ternary Golay code, an
additive code of length 11 and order 2 over `ZMod 3`, and the binary Golay code,
an additive code of length 23 and order 3 over `ZMod 2`. Both are cyclic codes; we
take as generator matrix the shifts of the generator polynomials
`x^5 + x^4 + 2x^3 + x^2 + 2` and `x^11 + x^9 + x^7 + x^6 + x^5 + x + 1`.

Perfectness follows by counting. The minimum weights (5 and 7) are checked by the
kernel, and the sphere-packing equalities `3^6 (1 + 22 + 220) = 3^11` and
`2^12 (1 + 23 + 253 + 1771) = 2^23` show that the disjoint balls around the codewords
fill the whole space.
-/

open Finset

namespace Delsarte.Perfect

section Counting

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]

/-- The Hamming ball of radius `e` around `x`. -/
def ball (x : ι → F) (e : ℕ) : Finset (ι → F) := univ.filter fun y => hammingDist x y ≤ e

theorem mem_ball {x y : ι → F} {e : ℕ} : y ∈ ball x e ↔ hammingDist x y ≤ e := by
  simp [ball]

/-- The size of a Hamming ball: `∑_{i ≤ e} (n choose i) (q - 1)^i`. -/
theorem card_ball [Nontrivial F] (x : ι → F) (e : ℕ) :
    (ball x e).card =
      ∑ i ∈ range (e + 1), (Fintype.card ι).choose i * (Fintype.card F - 1) ^ i := by
  rw [← Delsarte.Hamming.card_ball x e]
  congr 1
  ext y
  simp [ball, AssociationScheme.crown, Delsarte.Hamming.scheme_relation]

/-- **Perfectness by counting.** If distinct codewords are at distance greater than
`2e` and `|C| · |B_e| = q^n`, then the balls of radius `e` around the codewords
cover every word, so `C` is perfect of order `e`. -/
theorem isPerfect_of_card [Nontrivial F] (C : Finset (ι → F)) (e : ℕ)
    (hd : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → 2 * e < hammingDist c c')
    (hcard : C.card * ∑ i ∈ range (e + 1), (Fintype.card ι).choose i *
      (Fintype.card F - 1) ^ i = Fintype.card F ^ Fintype.card ι) :
    IsPerfect (C : Set (ι → F)) e := by
  refine ⟨fun c hc c' hc' hne => hd c hc c' hc' hne, fun x => ?_⟩
  have hdisj : (C : Set (ι → F)).PairwiseDisjoint fun c => ball c e := by
    intro c hc c' hc' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy hy'
    rw [mem_ball] at hy hy'
    have h1 := hammingDist_triangle c y c'
    have h2 := hd c hc c' hc' hne
    rw [hammingDist_comm y c'] at h1
    omega
  have hcardU : (C.biUnion fun c => ball c e).card = Fintype.card (ι → F) := by
    rw [Finset.card_biUnion hdisj, Fintype.card_fun, ← hcard]
    simp [card_ball]
  have hU : C.biUnion (fun c => ball c e) = univ := Finset.eq_univ_of_card _ hcardU
  have hx : x ∈ C.biUnion fun c => ball c e := hU ▸ Finset.mem_univ x
  obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
  exact ⟨c, hc, by rw [hammingDist_comm]; exact mem_ball.mp hxc⟩

end Counting

section Linear

variable {k ι R : Type*} [Fintype k] [DecidableEq k] [Fintype ι] [DecidableEq ι]
  [CommRing R] [Fintype R] [DecidableEq R]

/-- The additive code spanned by the rows of a matrix `G`. -/
def rowCode (G : Matrix k ι R) : AddSubgroup (ι → R) :=
  (LinearMap.range (Matrix.vecMulLinear G)).toAddSubgroup

omit [Fintype ι] [Fintype R] [DecidableEq k] [DecidableEq ι] [DecidableEq R] in
theorem mem_rowCode {G : Matrix k ι R} {x : ι → R} :
    x ∈ rowCode G ↔ ∃ v, Matrix.vecMul v G = x := by
  simp [rowCode, Matrix.coe_vecMulLinear]

/-- If every nonzero combination of the rows of `G` has weight greater than `2e`, and the
sphere-packing equality `q^k |B_e| = q^n` holds, then the row code of `G` is perfect of
order `e`. -/
theorem rowCode_isPerfect [Nontrivial R] (G : Matrix k ι R) (e : ℕ)
    (hw : ∀ v : k → R, v ≠ 0 → 2 * e < hammingNorm (Matrix.vecMul v G))
    (hcard : Fintype.card R ^ Fintype.card k * ∑ i ∈ range (e + 1),
      (Fintype.card ι).choose i * (Fintype.card R - 1) ^ i =
        Fintype.card R ^ Fintype.card ι) :
    IsPerfect (rowCode G : Set (ι → R)) e := by
  have hinj : Function.Injective fun v : k → R => Matrix.vecMul v G := by
    intro v v' h
    by_contra hne
    have := hw (v - v') (sub_ne_zero.mpr hne)
    simp only at h
    rw [Matrix.sub_vecMul, h, sub_self, hammingNorm_zero] at this
    omega
  have hC : (rowCode G : Set (ι → R)) = ↑(univ.image fun v : k → R => Matrix.vecMul v G) := by
    ext x
    simp [mem_rowCode]
  rw [hC]
  apply isPerfect_of_card
  · intro c hc c' hc' hne
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨v', -, rfl⟩ := Finset.mem_image.mp hc'
    have hsub : -Matrix.vecMul v G + Matrix.vecMul v' G = Matrix.vecMul (v' - v) G := by
      rw [Matrix.sub_vecMul]
      abel
    rw [hammingDist_eq_hammingNorm, hsub]
    exact hw _ (sub_ne_zero.mpr fun h => hne (h ▸ rfl))
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun]
    exact hcard

end Linear

/-- The generator matrix of the ternary Golay code: the six shifts of the coefficient
sequence `(2, 0, 1, 2, 1, 1)` of `x^5 + x^4 + 2x^3 + x^2 + 2`. -/
def ternaryGolayGen : Matrix (Fin 6) (Fin 11) (ZMod 3) :=
  fun i j => if i.val ≤ j.val then [2, 0, 1, 2, 1, 1].getD (j.val - i.val) 0 else 0

/-- The ternary Golay code, an additive code of length 11 over `ZMod 3` with `3^6`
words. -/
def ternaryGolay : AddSubgroup (Fin 11 → ZMod 3) := rowCode ternaryGolayGen

set_option maxRecDepth 100000 in
/-- Every nonzero word of the ternary Golay code has weight at least 5 (a kernel
computation over the `3^6` coefficient vectors). -/
theorem ternaryGolay_weight :
    ∀ v : Fin 6 → ZMod 3, v ≠ 0 → 5 ≤ hammingNorm (Matrix.vecMul v ternaryGolayGen) := by
  decide +kernel

/-- **The ternary Golay code is perfect of order 2.** -/
theorem ternaryGolay_isPerfect : IsPerfect (ternaryGolay : Set (Fin 11 → ZMod 3)) 2 := by
  apply rowCode_isPerfect
  · intro v hv
    have := ternaryGolay_weight v hv
    omega
  · simp [ZMod.card, Finset.sum_range_succ, Nat.choose]

/-- The generator matrix of the binary Golay code: the twelve shifts of the coefficient
sequence of `x^11 + x^9 + x^7 + x^6 + x^5 + x + 1`. -/
def binaryGolayGen : Matrix (Fin 12) (Fin 23) (ZMod 2) :=
  fun i j => if i.val ≤ j.val then [1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1].getD (j.val - i.val) 0
    else 0

/-- The binary Golay code, an additive code of length 23 over `ZMod 2` with `2^12`
words. -/
def binaryGolay : AddSubgroup (Fin 23 → ZMod 2) := rowCode binaryGolayGen

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The minimum-weight check for the binary Golay code, split by the first four
coefficients so that each kernel computation covers `2^8` vectors. -/
theorem binaryGolay_weight_aux : ∀ (a b c d : ZMod 2) (w : Fin 8 → ZMod 2),
    Fin.append ![a, b, c, d] w ≠ 0 →
      7 ≤ hammingNorm (Matrix.vecMul (Fin.append ![a, b, c, d] w) binaryGolayGen) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

/-- Every nonzero word of the binary Golay code has weight at least 7. -/
theorem binaryGolay_weight (v : Fin 12 → ZMod 2) (hv : v ≠ 0) :
    7 ≤ hammingNorm (Matrix.vecMul v binaryGolayGen) := by
  have h : v = Fin.append (m := 4) (n := 8) ![v 0, v 1, v 2, v 3]
      (fun i => v (Fin.natAdd 4 i)) := by
    ext i
    refine Fin.addCases (m := 4) (n := 8) (fun j => ?_) (fun j => ?_) i
    · fin_cases j <;> rfl
    · simp
  rw [h] at hv ⊢
  exact binaryGolay_weight_aux _ _ _ _ _ hv

/-- **The binary Golay code is perfect of order 3.** -/
theorem binaryGolay_isPerfect : IsPerfect (binaryGolay : Set (Fin 23 → ZMod 2)) 3 := by
  apply rowCode_isPerfect
  · intro v hv
    have := binaryGolay_weight v hv
    omega
  · simp [ZMod.card, Finset.sum_range_succ, Nat.choose]

end Delsarte.Perfect
