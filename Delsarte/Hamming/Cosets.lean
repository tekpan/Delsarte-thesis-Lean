module
public import Delsarte.Hamming.Duality
public import Delsarte.Hamming.LPBound

@[expose] public section

/-!
# Character sums over an additive code and coset weight distributions

Original Corollary 6.8 and the remark following it. For an additive code `Y` with
dual `Y^⊥` and a word `x`, the character sum

`δ(x) = ∑_{y ∈ Y} α(w(y)) ⟨y, x⟩`

only depends on the weight distribution of the coset `x + Y^⊥` (more precisely of
the coset `{x' | x' + x ∈ Y^⊥}`). The key identity is, for every `k`,

`∑_{y ∈ Y} K_k(w(y)) ⟨y, x⟩ = |Y| · #{x' | w(x') = k, x' + x ∈ Y^⊥}`,

which for `x ∈ Y^⊥` is the MacWilliams identity. A general weight function `α` is
reduced to this case by Krawtchouk inversion.
-/

namespace Delsarte.Hamming.InnerProduct
open Finset

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] (B : InnerProduct F)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of words `x'` of weight `k` with `x' + x ∈ Y^⊥`: the `k`-th entry of
the weight distribution of a coset of the dual code. -/
noncomputable def cosetWeight (Y : Finset (ι → F)) (x : ι → F) (k : ℕ) : ℕ :=
  #{x' | hammingNorm x' = k ∧ x' + x ∈ B.dualCode Y}

/-- **Remark after original Corollary 6.8.** For an additive code `Y`,
`∑_{y ∈ Y} K_k(w(y)) ⟨y, x⟩ = |Y| · #{x' | w(x') = k, x' + x ∈ Y^⊥}`. -/
theorem sum_krawtchouk_mul_natural (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]
    (x : ι → F) (k : ℕ) :
    ∑ y ∈ univ.filter (· ∈ Y),
        (krawtchouk (Fintype.card ι) (Fintype.card F) k (hammingNorm y) : ℂ) *
          B.natural y x =
      ((univ.filter (· ∈ Y)).card : ℂ) * B.cosetWeight (univ.filter (· ∈ Y)) x k := by
  simp_rw [← B.sum_natural_weight, Finset.sum_mul, ← B.natural_add_right]
  rw [Finset.sum_comm]
  simp_rw [B.sum_natural_subgroup Y]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_comm, Finset.filter_filter]
  rfl

variable [Nontrivial F]

omit [AddCommGroup F] in
/-- Krawtchouk inversion: every function of the weight is a combination of
Krawtchouk numbers, `f(i) = q^{-n} ∑_k (∑_j f(j) K_j(k)) K_k(i)` for `i ≤ n`. -/
theorem eq_sum_krawtchouk (f : ℕ → ℂ) (i : ℕ) (hi : i ≤ Fintype.card ι) :
    f i = ∑ k : Fin (Fintype.card ι + 1),
      ((Fintype.card F : ℂ) ^ Fintype.card ι)⁻¹ *
        (∑ j : Fin (Fintype.card ι + 1),
          f j * (krawtchouk (Fintype.card ι) (Fintype.card F) j k : ℂ)) *
        (krawtchouk (Fintype.card ι) (Fintype.card F) k i : ℂ) := by
  have hq : ((Fintype.card F : ℂ) ^ Fintype.card ι) ≠ 0 := by
    have : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact pow_ne_zero _ this
  set i' : Fin (Fintype.card ι + 1) := ⟨i, by omega⟩
  have hinv (j : Fin (Fintype.card ι + 1)) :
      ∑ k : Fin (Fintype.card ι + 1),
          (krawtchouk (Fintype.card ι) (Fintype.card F) j k : ℂ) *
            (krawtchouk (Fintype.card ι) (Fintype.card F) k i : ℂ) =
        if i' = j then (Fintype.card F : ℂ) ^ Fintype.card ι else 0 := by
    have h := sum_krawtchouk_mul_krawtchouk (ι := ι) (F := F) i' j
    have h2 : ∑ k : Fin (Fintype.card ι + 1),
          (krawtchouk (Fintype.card ι) (Fintype.card F) j k : ℂ) *
            (krawtchouk (Fintype.card ι) (Fintype.card F) k i : ℂ) =
        ((∑ k : Fin (Fintype.card ι + 1),
          (krawtchouk (Fintype.card ι) (Fintype.card F) k i' : ℝ) *
            (krawtchouk (Fintype.card ι) (Fintype.card F) j k : ℝ) : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h2, h]
    split_ifs <;> simp
  calc
    f i = ((Fintype.card F : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ j : Fin (Fintype.card ι + 1), f j *
          ∑ k : Fin (Fintype.card ι + 1),
            (krawtchouk (Fintype.card ι) (Fintype.card F) j k : ℂ) *
              (krawtchouk (Fintype.card ι) (Fintype.card F) k i : ℂ) := by
      simp only [hinv, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [show ((i' : ℕ)) = i from rfl, mul_comm (f i), inv_mul_cancel_left₀ hq]
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The character sum `δ(x) = ∑_{y ∈ Y} f(w(y)) ⟨y, x⟩` expressed through the weight
distribution of the coset `{x' | x' + x ∈ Y^⊥}`. -/
theorem sum_weight_fun_mul_natural (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]
    (f : ℕ → ℂ) (x : ι → F) :
    ∑ y ∈ univ.filter (· ∈ Y), f (hammingNorm y) * B.natural y x =
      ∑ k : Fin (Fintype.card ι + 1),
        ((Fintype.card F : ℂ) ^ Fintype.card ι)⁻¹ *
          (∑ j : Fin (Fintype.card ι + 1),
            f j * (krawtchouk (Fintype.card ι) (Fintype.card F) j k : ℂ)) *
          (((univ.filter (· ∈ Y)).card : ℂ) *
            B.cosetWeight (univ.filter (· ∈ Y)) x k) := by
  simp_rw [← B.sum_krawtchouk_mul_natural Y x, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [eq_sum_krawtchouk (ι := ι) (F := F) f (hammingNorm y) hammingNorm_le_card_fintype,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **Original Corollary 6.8.** For an additive code `Y` and any function `f` of the
weight, `δ(x) = ∑_{y ∈ Y} f(w(y)) ⟨y, x⟩` depends only on the weight distribution of
the coset of `Y^⊥` determined by `x`. -/
theorem sum_weight_fun_mul_natural_eq (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]
    (f : ℕ → ℂ) (x₁ x₂ : ι → F)
    (h : ∀ k, B.cosetWeight (univ.filter (· ∈ Y)) x₁ k =
      B.cosetWeight (univ.filter (· ∈ Y)) x₂ k) :
    ∑ y ∈ univ.filter (· ∈ Y), f (hammingNorm y) * B.natural y x₁ =
      ∑ y ∈ univ.filter (· ∈ Y), f (hammingNorm y) * B.natural y x₂ := by
  rw [B.sum_weight_fun_mul_natural Y f x₁, B.sum_weight_fun_mul_natural Y f x₂]
  simp only [h]

end Delsarte.Hamming.InnerProduct
