module
public import Delsarte.PolynomialSchemes.Basic

@[expose] public section

/-!
# The sum polynomials of a P-polynomial scheme

Original Theorem 5.2. In a P-polynomial scheme with `P_k(i) = Φ_k(z_i)`, the *sum
polynomials* `Ψ_k = Φ_0 + Φ_1 + ⋯ + Φ_k` (`lloyd`) are orthogonal for the weight
`z_i μ_i`:

`Σ_i z_i μ_i Ψ_k(z_i) Ψ_j(z_i) = 0` for `j ≠ k`, and
`Σ_i z_i μ_i Ψ_k(z_i)² = γ_{k+1} σ_{k+1}²` with `σ_{k+1}² = |X| v_{k+1}` and
`γ_{k+1} = -c_k / c_{k+1}`, where `c_k` is the leading coefficient of `Φ_k`.

The thesis only sketches a proof through a three-term recurrence. Here the proof is
direct, through the *reproducing property* of the sum polynomials: for every
polynomial `g` of degree at most `k`,
`Σ_i μ_i Ψ_k(z_i) g(z_i) = |X| g(0)` (`sum_multiplicity_mul_lloyd_mul`).
Taking `g = z Ψ_j` with `j < k` gives orthogonality, since `z_0 = 0`.
-/

namespace Delsarte.AssociationScheme
open Finset Polynomial Delsarte.PolynomialTheory
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
variable {S : AssociationScheme X (Fin (n + 1))}

namespace CanonicalSpectralData
variable (D : S.CanonicalSpectralData)

/-- Pairing `Φ_m` with an expansion `Σ_l b_l Φ_l` against the weight `μ` picks out
`b_m σ_m²` (original Theorem 5.1). -/
theorem sum_multiplicity_mul_P_mul_eval (pres : D.PPolynomial) (b : Fin (n + 1) → ℝ)
    (m : Fin (n + 1)) :
    ∑ i, D.multiplicity i * D.P i m * (∑ l, C (b l) * pres.poly l).eval (pres.node i) =
      b m * ((Fintype.card X : ℝ) * S.valency m) := by
  simp only [eval_finsetSum, eval_mul, eval_C, pres.values, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ l, ∑ i, D.multiplicity i * D.P i m * (b l * D.P i l) =
      b l * (if m = l then (Fintype.card X : ℝ) * S.valency m else 0) := by
    intro l
    rw [← D.sum_multiplicity_mul_P_mul_P m l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Reproducing property** of the sum polynomials: for `deg g ≤ e`,
`Σ_i μ_i Ψ_e(z_i) g(z_i) = |X| g(0)`. -/
theorem sum_multiplicity_mul_lloyd_mul (pres : D.PPolynomial) (e : ℕ) (he : e ≤ n)
    (g : ℝ[X]) (hg : g.natDegree ≤ e) :
    ∑ i, D.multiplicity i * (D.lloyd pres e).eval (pres.node i) * g.eval (pres.node i) =
      (Fintype.card X : ℝ) * g.eval 0 := by
  obtain ⟨b, hb0, rfl⟩ := pres.exists_coeffs e he g hg
  simp only [D.lloyd_eval, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [D.sum_multiplicity_mul_P_mul_eval pres b]
  rw [← pres.node_zero]
  simp only [eval_finsetSum, eval_mul, eval_C, pres.values, D.P_principal]
  rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (ball (n := n) e))]
  · exact Finset.sum_congr rfl fun m _ => by ring
  · intro m _ hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm
    rw [hb0 m hm]
    ring

/-- **Original Theorem 5.2, orthogonality.** For `j < k ≤ n`,
`Σ_i z_i μ_i Ψ_k(z_i) Ψ_j(z_i) = 0`. -/
theorem lloyd_orthogonal (pres : D.PPolynomial) (j k : ℕ) (hjk : j < k) (hk : k ≤ n) :
    ∑ i, pres.node i * D.multiplicity i * (D.lloyd pres k).eval (pres.node i) *
      (D.lloyd pres j).eval (pres.node i) = 0 := by
  have hdeg : (Polynomial.X * D.lloyd pres j).natDegree ≤ k := by
    refine natDegree_mul_le.trans ?_
    have := D.lloyd_natDegree_le pres j
    rw [natDegree_X]
    omega
  have h := D.sum_multiplicity_mul_lloyd_mul pres k hk _ hdeg
  simp only [eval_mul, eval_X, zero_mul, mul_zero] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The leading coefficient of `Ψ_k` is that of `Φ_k`. -/
theorem coeff_lloyd (pres : D.PPolynomial) (k : ℕ) (hk : k ≤ n) :
    (D.lloyd pres k).coeff k = (pres.poly ⟨k, by omega⟩).coeff k := by
  rw [lloyd, finsetSum_coeff, Finset.sum_eq_single ⟨k, by omega⟩]
  · intro m hm hmk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hlt : m.val < k := lt_of_le_of_ne hm fun h => hmk (Fin.ext h)
    exact coeff_eq_zero_of_natDegree_lt (by rw [pres.degree]; exact hlt)
  · intro h
    simp at h

/-- The coefficient of `z^d` in `Σ_l b_l Φ_l`, for `b` supported on `l ≤ d`. -/
theorem coeff_sum_C_mul_poly (pres : D.PPolynomial) (b : Fin (n + 1) → ℝ) (d : Fin (n + 1))
    (hb : ∀ l : Fin (n + 1), d.val < l.val → b l = 0) :
    (∑ l, C (b l) * pres.poly l).coeff d.val = b d * (pres.poly d).coeff d.val := by
  rw [finsetSum_coeff, Finset.sum_eq_single d]
  · simp
  · intro l _ hld
    rw [coeff_C_mul]
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hld) with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [pres.degree]; exact h), mul_zero]
    · rw [hb l h, zero_mul]
  · simp

/-- **Original Theorem 5.2, norms.** For `k < n`,
`Σ_i z_i μ_i Ψ_k(z_i)² = γ_{k+1} σ_{k+1}²`, with `σ_{k+1}² = |X| v_{k+1}` and
`γ_{k+1} = -c_k / c_{k+1}` (`c_k` the leading coefficient of `Φ_k`). -/
theorem lloyd_norm (pres : D.PPolynomial) (k : ℕ) (hk : k < n) :
    ∑ i, pres.node i * D.multiplicity i * (D.lloyd pres k).eval (pres.node i) ^ 2 =
      -((pres.poly ⟨k, by omega⟩).leadingCoeff /
          (pres.poly ⟨k + 1, by omega⟩).leadingCoeff) *
        ((Fintype.card X : ℝ) * S.valency (⟨k + 1, by omega⟩ : Fin (n + 1))) := by
  set g : ℝ[X] := Polynomial.X * D.lloyd pres k with hg
  set m : Fin (n + 1) := ⟨k + 1, by omega⟩ with hm
  have hdeg : g.natDegree ≤ k + 1 := by
    refine natDegree_mul_le.trans ?_
    have := D.lloyd_natDegree_le pres k
    rw [natDegree_X]
    omega
  -- `Σ μ Ψ_{k+1} g = |X| g(0) = 0`
  have h1 := D.sum_multiplicity_mul_lloyd_mul pres (k + 1) (by omega) g hdeg
  have hg0 : g.eval 0 = 0 := by simp [g]
  rw [hg0, mul_zero] at h1
  -- `Ψ_{k+1} = Ψ_k + Φ_{k+1}` at every node
  have hsplit : ∀ i, (D.lloyd pres (k + 1)).eval (pres.node i) =
      (D.lloyd pres k).eval (pres.node i) + D.P i m := by
    intro i
    rw [D.lloyd_eval, D.lloyd_eval]
    have hball : ball (n := n) (k + 1) = insert m (ball k) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hm,
        Fin.ext_iff]
      omega
    rw [hball, Finset.sum_insert (by simp [hm])]
    ring
  -- expand `g` in the basis `Φ`
  obtain ⟨b, hb0, hb⟩ := pres.exists_coeffs (k + 1) (by omega) g hdeg
  have hΦ := D.sum_multiplicity_mul_P_mul_eval pres b m
  rw [← hb] at hΦ
  have hcoeff := D.coeff_sum_C_mul_poly pres b m (fun l hl => hb0 l hl)
  rw [← hb] at hcoeff
  have hgc : g.coeff (k + 1) = (pres.poly ⟨k, by omega⟩).coeff k := by
    rw [hg, coeff_X_mul, D.coeff_lloyd pres k (by omega)]
  have hlc : ∀ j : Fin (n + 1), (pres.poly j).leadingCoeff = (pres.poly j).coeff j.val :=
    fun j => by rw [leadingCoeff, pres.degree]
  have hne : (pres.poly m).coeff m.val ≠ 0 := by
    rw [← hlc]; exact leadingCoeff_ne_zero.mpr (pres.nonzero m)
  have hbm : b m = (pres.poly ⟨k, by omega⟩).coeff k / (pres.poly m).coeff m.val := by
    rw [eq_div_iff hne, ← hgc]
    exact hcoeff.symm
  rw [hlc, hlc]
  simp only [hsplit, add_mul, mul_add, Finset.sum_add_distrib] at h1
  have hkey : ∑ i, D.multiplicity i * (D.lloyd pres k).eval (pres.node i) *
      g.eval (pres.node i) =
      ∑ i, pres.node i * D.multiplicity i * (D.lloyd pres k).eval (pres.node i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by simp [g, eval_mul]; ring
  rw [← hkey]
  rw [hΦ, hbm] at h1
  simp only [hm] at h1 ⊢
  linarith

end CanonicalSpectralData
end
end Delsarte.AssociationScheme
