module
public import Delsarte.AssociationScheme.Subsets

@[expose] public section

/-!
# Optimal dual coefficients (original Lemma 3.6) and complementary slackness

For an eigenmatrix `A` (`P` or `Q`) of a symmetric scheme, a *program* of `(A, M)` is
a nonnegative `b` with `b_0 = 1`, `b_i = 0` off `M` and `∑_u b_u A_k(u) ≥ 0`; a
program of the dual `(A, M)'` is a nonnegative `β` with `β_0 = 1` and
`∑_k β_k A_k(i) ≤ 0` on `M \ {0}`. The values are `g = ∑ b_u` and
`γ = ∑_k β_k A_k(0)`.

* `optimal_of_slackness`, `slackness_of_optimal`: original Theorem 3.4(ii), a pair
  of programs has `g = γ` exactly when the complementary slackness conditions
  (3.15) and (3.16) hold.
* `dual_coeff_le_one`: original Lemma 3.6. For an optimal pair, `β_j ≤ 1`, with
  equality iff `c_{i,j}^{(k)} β_i (bA)_k = 0` for all `(i, k) ≠ (j, 0)`, where `c` are
  the intersection numbers (for `A = P`) or the Krein parameters (for `A = Q`).

The abstract statements only use the multiplication rule
`A_i(u) A_j(u) = ∑_k c_{i,j}^{(k)} A_k(u)` with `c ≥ 0`.
-/

namespace Delsarte.LinearProgramming
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] [Zero I]

/-- The gap `γ - g` between a dual and a primal program, written as a sum of the
two families of complementary-slackness terms. -/
theorem duality_gap (A : I → I → ℝ) (hA0 : ∀ u, A u 0 = 1) (b β : I → ℝ)
    (hb0 : b 0 = 1) (hβ0 : β 0 = 1) :
    dualValue A β 0 - ∑ u, b u =
      ∑ k ∈ univ.erase 0, β k * transform A b k +
        ∑ u ∈ univ.erase 0, (-(b u * dualValue A β u)) := by
  have hpair := pairing_identity A b β
  have hT0 : transform A b 0 = ∑ u, b u := by simp [transform, hA0]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hb0, hβ0, one_mul, one_mul, hT0]
    at hpair
  rw [Finset.sum_neg_distrib]
  linarith

/-- **Original Theorem 3.4(ii), first half.** If a primal and a dual program have
equal values, the complementary slackness conditions (3.15) and (3.16) hold. -/
theorem slackness_of_optimal (A : I → I → ℝ) (hA0 : ∀ u, A u 0 = 1) (b β : I → ℝ)
    (hb0 : b 0 = 1) (hβ0 : β 0 = 1) (hβ : ∀ k, 0 ≤ β k)
    (hT : ∀ k, 0 ≤ transform A b k) (hdual : ∀ u, u ≠ 0 → b u * dualValue A β u ≤ 0)
    (hopt : ∑ u, b u = dualValue A β 0) :
    (∀ k, k ≠ 0 → β k * transform A b k = 0) ∧
      (∀ u, u ≠ 0 → b u * dualValue A β u = 0) := by
  have hgap := duality_gap A hA0 b β hb0 hβ0
  rw [hopt, sub_self] at hgap
  have h1 : ∀ k ∈ univ.erase (0 : I), 0 ≤ β k * transform A b k :=
    fun k _ => mul_nonneg (hβ k) (hT k)
  have h2 : ∀ u ∈ univ.erase (0 : I), 0 ≤ -(b u * dualValue A β u) :=
    fun u hu => neg_nonneg.mpr (hdual u (Finset.ne_of_mem_erase hu))
  have hs1 := Finset.sum_nonneg h1
  have hs2 := Finset.sum_nonneg h2
  have e1 : ∑ k ∈ univ.erase (0 : I), β k * transform A b k = 0 := by linarith
  have e2 : ∑ u ∈ univ.erase (0 : I), -(b u * dualValue A β u) = 0 := by linarith
  refine ⟨fun k hk => ?_, fun u hu => ?_⟩
  · exact (Finset.sum_eq_zero_iff_of_nonneg h1).mp e1 k
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  · exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg h2).mp e2 u
      (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩))

/-- **Original Theorem 3.4(ii), converse.** Programs satisfying the complementary
slackness conditions (3.15) and (3.16) have equal values, hence are both extremal
by weak duality. -/
theorem optimal_of_slackness (A : I → I → ℝ) (hA0 : ∀ u, A u 0 = 1) (b β : I → ℝ)
    (hb0 : b 0 = 1) (hβ0 : β 0 = 1)
    (h1 : ∀ k, k ≠ 0 → β k * transform A b k = 0)
    (h2 : ∀ u, u ≠ 0 → b u * dualValue A β u = 0) :
    ∑ u, b u = dualValue A β 0 := by
  have hgap := duality_gap A hA0 b β hb0 hβ0
  have e1 : ∑ k ∈ univ.erase (0 : I), β k * transform A b k = 0 :=
    Finset.sum_eq_zero fun k hk => h1 k (Finset.ne_of_mem_erase hk)
  have e2 : ∑ u ∈ univ.erase (0 : I), -(b u * dualValue A β u) = 0 :=
    Finset.sum_eq_zero fun u hu => by rw [h2 u (Finset.ne_of_mem_erase hu), neg_zero]
  linarith

/-- **Original Lemma 3.6, abstract form.** Let `A` satisfy the multiplication rule
`A_i(u) A_j(u) = ∑_k c_{i,j}^{(k)} A_k(u)` with `c ≥ 0`, `A_0 = 1` and
`c_{j,j}^{(0)} = A_j(0) > 0`. For a primal program `b` and a dual program `β` of
equal value, `β_j ≤ 1`, and `β_j = 1` exactly when every term
`c_{i,j}^{(k)} β_i (bA)_k` with `(i, k) ≠ (j, 0)` vanishes. -/
theorem dual_coeff_le_one (A : I → I → ℝ) (c : I → I → I → ℝ)
    (hA0 : ∀ u, A u 0 = 1) (hmul : ∀ u i j, A u i * A u j = ∑ k, c i j k * A u k)
    (hc : ∀ i j k, 0 ≤ c i j k) (j : I) (hcj : c j j 0 = A 0 j) (hAj : 0 < A 0 j)
    (b β : I → ℝ) (hb0 : b 0 = 1) (hb : ∀ u, 0 ≤ b u) (hT : ∀ k, 0 ≤ transform A b k)
    (hβ0 : β 0 = 1) (hβ : ∀ k, 0 ≤ β k)
    (hdual : ∀ u, u ≠ 0 → b u * dualValue A β u ≤ 0)
    (hopt : ∑ u, b u = dualValue A β 0) :
    β j ≤ 1 ∧ (β j = 1 ↔
      ∀ p : I × I, p ≠ (j, 0) → c p.1 j p.2 * β p.1 * transform A b p.2 = 0) := by
  have hslack := (slackness_of_optimal A hA0 b β hb0 hβ0 hβ hT hdual hopt).2
  set γ := dualValue A β 0 with hγ
  set f : I × I → ℝ := fun p => c p.1 j p.2 * β p.1 * transform A b p.2 with hf
  -- `γ A_j(0) = ∑_{i,k} c_{i,j}^{(k)} β_i (bA)_k`
  have hkey : γ * A 0 j = ∑ p : I × I, f p := by
    have hL : ∑ u, b u * dualValue A β u * A u j = γ * A 0 j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hb0, one_mul,
        Finset.sum_eq_zero fun u hu => by rw [hslack u (Finset.ne_of_mem_erase hu), zero_mul],
        add_zero]
    have hR : ∑ u, b u * dualValue A β u * A u j = ∑ p : I × I, f p := by
      rw [Fintype.sum_prod_type]
      simp only [hf, transform, dualValue, Finset.mul_sum, Finset.sum_mul]
      have : ∀ u i, b u * (β i * A u i) * A u j =
          ∑ k, c i j k * β i * (b u * A u k) := by
        intro u i
        rw [mul_assoc, mul_assoc, hmul u i j, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [← hL, hR]
  have hsplit : ∑ p : I × I, f p = f (j, 0) + ∑ p ∈ univ.erase (j, 0), f p :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have hfj : f (j, 0) = A 0 j * β j * γ := by
    have hT0 : transform A b 0 = γ := by rw [← hopt]; simp [transform, hA0]
    simp only [hf, hT0, hcj]
  have hnn : ∀ p ∈ univ.erase (j, (0 : I)), 0 ≤ f p := fun p _ =>
    mul_nonneg (mul_nonneg (hc _ _ _) (hβ _)) (hT _)
  have hγpos : 0 < γ := by
    rw [← hopt, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hb0]
    have := Finset.sum_nonneg fun u (_ : u ∈ univ.erase (0 : I)) => hb u
    linarith
  have hrest : γ * A 0 j * (1 - β j) = ∑ p ∈ univ.erase (j, 0), f p := by
    rw [hsplit, hfj] at hkey; linear_combination hkey
  have hpos : 0 < γ * A 0 j := mul_pos hγpos hAj
  have hrest_nn := Finset.sum_nonneg hnn
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have : γ * A 0 j * (1 - β j) < 0 := mul_neg_of_pos_of_neg hpos (by linarith)
    linarith
  · constructor
    · intro h1 p hp
      rw [h1, sub_self, mul_zero] at hrest
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hrest.symm p
        (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩)
    · intro h
      have h0 : ∑ p ∈ univ.erase (j, 0), f p = 0 :=
        Finset.sum_eq_zero fun p hp => h p (Finset.ne_of_mem_erase hp)
      rw [h0] at hrest
      have := (mul_eq_zero.mp hrest).resolve_left hpos.ne'
      linarith

end Delsarte.LinearProgramming

namespace Delsarte.AssociationScheme.CanonicalSpectralData
open Finset
variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I} (D : S.CanonicalSpectralData)

/-- `p_{j,j}^{(0)} = v_j` for a symmetric scheme. -/
theorem intersection_self_zero (D : S.CanonicalSpectralData) (j : I) : (S.intersection j j 0 : ℝ) = S.valency j := by
  have := S.nonempty_points
  obtain ⟨x⟩ := this
  have h := congrFun (congrFun (S.adjacency_mul ℝ j j) x) x
  have hsym := D.adjacency_transpose_eq j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_single 0] at h
  · have hA0 : S.adjacency ℝ 0 x x = 1 := by simp [AssociationScheme.adjacency]
    rw [hA0, mul_one] at h
    rw [← h, Matrix.mul_apply]
    have : ∀ z, S.adjacency ℝ j x z * S.adjacency ℝ j z x = S.adjacency ℝ j x z := by
      intro z
      have hz : S.adjacency ℝ j z x = S.adjacency ℝ j x z := by
        rw [← Matrix.transpose_apply (S.adjacency ℝ j) x z, hsym]
      rw [hz]
      simp only [AssociationScheme.adjacency]
      split_ifs <;> simp
    simp_rw [this]
    simp only [AssociationScheme.adjacency, Finset.sum_boole]
    exact_mod_cast S.valency_count j x
  · intro k _ hk
    simp [AssociationScheme.adjacency, Ne.symm hk]
  · simp

/-- **Original Lemma 3.6 for `(P, M)`.** For an optimal pair of programs of
`(P, M)` and `(P, M)'`, `β_j ≤ 1`, with equality iff
`p_{i,j}^{(k)} β_i (bP)_k = 0` for all `(i, k) ≠ (j, 0)`. -/
theorem dual_coeff_le_one_P (j : I) (b β : I → ℝ) (hb0 : b 0 = 1) (hb : ∀ u, 0 ≤ b u)
    (hT : ∀ k, 0 ≤ LinearProgramming.transform D.P b k) (hβ0 : β 0 = 1)
    (hβ : ∀ k, 0 ≤ β k)
    (hdual : ∀ u, u ≠ 0 → b u * LinearProgramming.dualValue D.P β u ≤ 0)
    (hopt : ∑ u, b u = LinearProgramming.dualValue D.P β 0) :
    β j ≤ 1 ∧ (β j = 1 ↔ ∀ p : I × I, p ≠ (j, 0) →
      (S.intersection p.1 j p.2 : ℝ) * β p.1 * LinearProgramming.transform D.P b p.2 = 0) :=
  LinearProgramming.dual_coeff_le_one D.P (fun i j k => (S.intersection i j k : ℝ))
    D.P_zero D.P_mul_P (fun _ _ _ => Nat.cast_nonneg _) j
    (by rw [D.intersection_self_zero, D.P_principal])
    (by rw [D.P_principal]; exact_mod_cast S.valency_pos j)
    b β hb0 hb hT hβ0 hβ hdual hopt

/-- **Original Lemma 3.6 for `(Q, M)`.** For an optimal pair of programs of
`(Q, M)` and `(Q, M)'`, `β_j ≤ 1`, with equality iff
`q_{i,j}^{(k)} β_i (bQ)_k = 0` for all `(i, k) ≠ (j, 0)`. -/
theorem dual_coeff_le_one_Q (j : I) (b β : I → ℝ) (hb0 : b 0 = 1) (hb : ∀ u, 0 ≤ b u)
    (hT : ∀ k, 0 ≤ LinearProgramming.transform D.Q b k) (hβ0 : β 0 = 1)
    (hβ : ∀ k, 0 ≤ β k)
    (hdual : ∀ u, u ≠ 0 → b u * LinearProgramming.dualValue D.Q β u ≤ 0)
    (hopt : ∑ u, b u = LinearProgramming.dualValue D.Q β 0) :
    β j ≤ 1 ∧ (β j = 1 ↔ ∀ p : I × I, p ≠ (j, 0) →
      D.krein p.1 j p.2 * β p.1 * LinearProgramming.transform D.Q b p.2 = 0) :=
  LinearProgramming.dual_coeff_le_one D.Q D.krein D.Q_zero D.Q_mul_Q D.krein_nonneg j
    (by rw [D.krein_zero, ite_eq_left_of_eq_true _ _ (eq_true rfl), D.Q_principal])
    (by rw [D.Q_principal]; exact D.multiplicity_pos j)
    b β hb0 hb hT hβ0 hβ hdual hopt

end Delsarte.AssociationScheme.CanonicalSpectralData
