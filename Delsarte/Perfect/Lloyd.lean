module
public import Delsarte.Perfect.Lenstra
public import Delsarte.Hamming.Duality

@[expose] public section

/-!
# Lloyd's theorem for perfect additive codes

Let `Y` be an additive code in `F^n` that is perfect of order `e`. Every word is
uniquely `y + z` with `y ∈ Y` and `w(z) ≤ e`. Summing a character `⟨·, x'⟩` with
`x' ∈ Y^⊥`, `x' ≠ 0` over all words gives `0 = |Y| · ∑_{w(z) ≤ e} ⟨z, x'⟩`, and by
Theorem 4.1 the second factor is the Lloyd number `Ψ_e(w(x')) = ∑_{j ≤ e} K_j(w(x'))`.
So the weight of every nonzero dual codeword is a zero of the Lloyd polynomial.
-/

open Finset

namespace Delsarte.Perfect

open Delsarte.Hamming

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup F] [Fintype F]
  [DecidableEq F]

/-- The Lloyd number `Ψ_e(i) = ∑_{j ≤ e} K_j(i)` for length `n` and alphabet size `q`. -/
def lloydNum (n q e i : ℕ) : ℤ := ∑ j ∈ range (e + 1), krawtchouk n q j i

omit [DecidableEq ι] [Fintype F] in
theorem hammingDist_eq_of_add_eq {y₁ y₂ z₁ z₂ : ι → F} (h : y₁ + z₁ = y₂ + z₂) :
    hammingDist y₁ y₂ = hammingDist z₂ z₁ := by
  have h1 : y₁ = y₂ + z₂ - z₁ := by rw [← h]; abel
  have h2 : ∀ a b : ι → F, hammingDist a b = hammingNorm (a - b) := fun a b => by
    unfold hammingDist hammingNorm
    congr 1
    ext t
    simp [sub_eq_zero]
  rw [h2, h2, h1]
  congr 1
  abel

/-- A perfect additive code decomposes the space: summing a function over all words is
summing over pairs `(y, z)` with `y ∈ Y` and `w(z) ≤ e`. -/
theorem sum_eq_sum_code_ball {M : Type*} [AddCommMonoid M] (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] {e : ℕ} (hP : IsPerfect (Y : Set (ι → F)) e)
    (f : (ι → F) → M) :
    ∑ w, f w = ∑ y ∈ univ.filter (· ∈ Y), ∑ z ∈ univ.filter (hammingNorm · ≤ e),
      f (y + z) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 + p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · rintro ⟨y₁, z₁⟩ h₁ ⟨y₂, z₂⟩ h₂ h
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂ h
    have hd := hammingDist_eq_of_add_eq h
    have hz : hammingDist z₂ z₁ ≤ hammingDist z₂ (0 : ι → F) + hammingDist (0 : ι → F) z₁ :=
      hammingDist_triangle _ _ _
    rw [hammingDist_zero_right, hammingDist_zero_left] at hz
    have hy : y₁ = y₂ := by
      by_contra hne
      have := hP.dist y₁ h₁.1 y₂ h₂.1 hne
      omega
    subst hy
    have : z₁ = z₂ := add_left_cancel h
    rw [this]
  · intro w _
    obtain ⟨c, hc, hwc⟩ := hP.cover w
    refine ⟨(c, w - c), ?_, by simp⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hc, ?_⟩
    have : hammingNorm (w - c) = hammingDist w c := by
      unfold hammingDist hammingNorm
      congr 1
      ext t
      simp [sub_eq_zero]
    omega

/-- **Lloyd's theorem for perfect additive codes.** If `Y` is perfect of order `e`, the
weight of every nonzero codeword of the dual code is a zero of the Lloyd number
`Ψ_e(i) = ∑_{j ≤ e} K_j(i)`. -/
theorem lloydNum_dual_weight (B : InnerProduct F) (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] {e : ℕ} (hP : IsPerfect (Y : Set (ι → F)) e) {x' : ι → F}
    (hx' : x' ∈ B.dualCode (univ.filter (· ∈ Y))) (h0 : x' ≠ 0) :
    lloydNum (Fintype.card ι) (Fintype.card F) e (hammingNorm x') = 0 := by
  have hall := B.sum_natural x'
  simp only [h0, ↓reduceIte] at hall
  have hsplit := sum_eq_sum_code_ball Y hP (fun w => B.natural x' w)
  simp only [B.natural_add_right, ← Finset.sum_mul_sum] at hsplit
  rw [hall] at hsplit
  have hY : ∑ y ∈ univ.filter (· ∈ Y), B.natural x' y =
      ((univ.filter (· ∈ Y)).card : ℂ) := by
    have := B.sum_natural_subgroup Y x'
    simp only [hx', ↓reduceIte] at this
    rw [← this]
    exact Finset.sum_congr rfl fun y _ => B.natural_comm x' y
  have hball : ∑ z ∈ univ.filter (hammingNorm · ≤ e), B.natural x' z =
      (lloydNum (Fintype.card ι) (Fintype.card F) e (hammingNorm x') : ℂ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := hammingNorm) (t := range (e + 1))
      (fun z hz => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
                      exact Finset.mem_range.mpr (by omega))]
    unfold lloydNum
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← B.sum_natural_weight x' j]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by omega, h⟩
  rw [hY, hball] at hsplit
  have hcard : ((univ.filter (· ∈ Y)).card : ℂ) ≠ 0 := by
    have : (0 : ι → F) ∈ univ.filter (· ∈ Y) := by simp [Y.zero_mem]
    exact_mod_cast (Finset.card_pos.mpr ⟨_, this⟩).ne'
  have := (mul_eq_zero.mp hsplit.symm).resolve_left hcard
  exact_mod_cast this

end Delsarte.Perfect
