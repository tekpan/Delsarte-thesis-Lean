module
public import Delsarte.PolynomialSchemes.Basic
public import Delsarte.OrthogonalZeros

@[expose] public section

/-!
# Sum polynomials, their zeros, and Gaussian quadrature

Original Theorems 5.2–5.4. Let a matrix `A` carry a polynomial presentation
`A_{ik} = Φ_k(z_i)` (`deg Φ_k = k`) whose columns are orthogonal for weights `ω_i`:
`Σ_i ω_i A_{im} A_{il} = c A_{0m} δ_{ml}`. This covers both P-polynomial schemes
(`A = P`, `ω = μ`, `c = |X|`) and Q-polynomial schemes (`A = Q`, `ω = v`).

The *sum polynomials* `Ψ_k = Φ_0 + ⋯ + Φ_k` (`sumPoly`) have the reproducing
property `Σ_i ω_i Ψ_k(z_i) g(z_i) = c g(0)` for every `g` of degree at most `k`
(`sum_mul_sumPoly_mul`). Taking `g = z Ψ_j`, `j < k`, gives orthogonality for the
weight `z_i ω_i` (original Theorem 5.2), with norms
`γ_{k+1} σ_{k+1}²`, where `γ_{k+1} = -c_k / c_{k+1}` is minus the ratio of the
leading coefficients and `σ_{k+1}² = c A_{0,k+1}`. The thesis sketches a proof through
a three-term recurrence; the reproducing property avoids the recurrence.

For positive weights, `Ψ_e` with `e < n` is orthogonal to all lower-degree
polynomials on the `n` nodes `z_1, …, z_n`, so the general theory of
`Delsarte.OrthogonalZeros` applies: `Ψ_e` has `e` distinct zeros strictly inside
the range of the nodes (original Theorem 5.3, `sumPoly_roots`), and their
Christoffel numbers give a Gaussian quadrature of degree `2e - 1` (original
Theorem 5.4, `sumPoly_quadrature`), with the Christoffel formula
`w_k⁻¹ = Σ_{j < e} Ψ_j(p_k)² / σ'_j²` (`sumPoly_christoffel`).
-/

namespace Delsarte.PolynomialTheory
open Finset Polynomial
noncomputable section

namespace Presentation
variable {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (pres : Presentation A)

/-- The sum polynomial `Ψ_e = Φ_0 + Φ_1 + ⋯ + Φ_e` (original (5.7)). -/
def sumPoly (e : ℕ) : ℝ[X] := ∑ k ∈ univ.filter (fun k : Fin (n + 1) => k.val ≤ e), pres.poly k

theorem sumPoly_eval (e : ℕ) (i : Fin (n + 1)) :
    (pres.sumPoly e).eval (pres.node i) =
      ∑ k ∈ univ.filter (fun k : Fin (n + 1) => k.val ≤ e), A i k := by
  simp [sumPoly, eval_finsetSum, pres.values]

theorem sumPoly_natDegree_le (e : ℕ) : (pres.sumPoly e).natDegree ≤ e := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  rw [pres.degree]
  exact hk

/-- The coefficient of `z^k` in `Ψ_k` is the leading coefficient of `Φ_k`. -/
theorem coeff_sumPoly (k : ℕ) (hk : k ≤ n) :
    (pres.sumPoly k).coeff k = (pres.poly ⟨k, by omega⟩).coeff k := by
  rw [sumPoly, finsetSum_coeff, Finset.sum_eq_single ⟨k, by omega⟩]
  · intro m hm hmk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hlt : m.val < k := lt_of_le_of_ne hm fun h => hmk (Fin.ext h)
    exact coeff_eq_zero_of_natDegree_lt (by rw [pres.degree]; exact hlt)
  · intro h
    simp at h

theorem leadingCoeff_poly (j : Fin (n + 1)) :
    (pres.poly j).leadingCoeff = (pres.poly j).coeff j.val := by
  rw [leadingCoeff, pres.degree]

/-- `Ψ_e` has degree exactly `e`, for `e ≤ n`. -/
theorem sumPoly_natDegree (e : ℕ) (he : e ≤ n) : (pres.sumPoly e).natDegree = e := by
  apply le_antisymm (pres.sumPoly_natDegree_le e)
  apply le_natDegree_of_ne_zero
  rw [pres.coeff_sumPoly e he, ← pres.leadingCoeff_poly ⟨e, by omega⟩]
  exact leadingCoeff_ne_zero.mpr (pres.nonzero _)

theorem sumPoly_ne_zero (e : ℕ) (he : e ≤ n) : pres.sumPoly e ≠ 0 := by
  intro h
  have := pres.coeff_sumPoly e he
  rw [h, coeff_zero, ← pres.leadingCoeff_poly ⟨e, by omega⟩] at this
  exact leadingCoeff_ne_zero.mpr (pres.nonzero _) this.symm

/-- The coefficient of `z^d` in `Σ_l b_l Φ_l`, for `b` supported on `l ≤ d`. -/
theorem coeff_sum_C_mul_poly (b : Fin (n + 1) → ℝ) (d : Fin (n + 1))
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

/-- Distinct indices other than `0` have positive nodes. -/
theorem node_pos (i : Fin (n + 1)) (hi : i ≠ 0) : 0 < pres.node i :=
  lt_of_le_of_ne (pres.node_nonneg i) fun h =>
    hi (pres.node_injective (h.symm.trans pres.node_zero.symm))

/-- If `Σ_i d_i A_{ij} = 0` for all `j ≤ m ≤ n`, then
`Σ_{i ≥ 1} d_i z_i f(z_i) = 0` for every `f` of degree less than `m`. -/
theorem sum_mul_node_mul_eq_zero (d : Fin (n + 1) → ℝ) (m : ℕ) (hm : m ≤ n)
    (hd : ∀ j : Fin (n + 1), j.val ≤ m → ∑ i, d i * A i j = 0)
    (f : ℝ[X]) (hf : f.natDegree < m) :
    ∑ i : Fin n, d i.succ * pres.node i.succ * f.eval (pres.node i.succ) = 0 := by
  have hdeg : (Polynomial.X * f).natDegree ≤ m := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    omega
  obtain ⟨b, hb0, hb⟩ := pres.exists_coeffs m hm _ hdeg
  have h : ∑ i, d i * (Polynomial.X * f).eval (pres.node i) = 0 := by
    rw [hb]
    simp only [eval_finsetSum, eval_mul, eval_C, pres.values, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.val ≤ m
    · calc ∑ i, d i * (b j * A i j) = b j * ∑ i, d i * A i j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hd j hj, mul_zero]
    · simp [hb0 j (by omega)]
  rw [Fin.sum_univ_succ, pres.node_zero] at h
  simp only [eval_mul, eval_X, zero_mul, mul_zero, zero_add] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by ring

variable (ω : Fin (n + 1) → ℝ) (c : ℝ)
  (horth : ∀ m l, ∑ i, ω i * A i m * A i l = if m = l then c * A 0 m else 0)
include horth

/-- Pairing `Φ_m` with `Σ_l b_l Φ_l` against the weight `ω` picks out `b_m c A_{0m}`. -/
theorem sum_mul_eval (b : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    ∑ i, ω i * A i m * (∑ l, C (b l) * pres.poly l).eval (pres.node i) =
      b m * (c * A 0 m) := by
  simp only [eval_finsetSum, eval_mul, eval_C, pres.values, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ l, ∑ i, ω i * A i m * (b l * A i l) =
      b l * (if m = l then c * A 0 m else 0) := by
    intro l
    rw [← horth m l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Reproducing property** of the sum polynomials: for `deg g ≤ e ≤ n`,
`Σ_i ω_i Ψ_e(z_i) g(z_i) = c g(0)`. -/
theorem sum_mul_sumPoly_mul (e : ℕ) (he : e ≤ n) (g : ℝ[X]) (hg : g.natDegree ≤ e) :
    ∑ i, ω i * (pres.sumPoly e).eval (pres.node i) * g.eval (pres.node i) =
      c * g.eval 0 := by
  obtain ⟨b, hb0, rfl⟩ := pres.exists_coeffs e he g hg
  simp only [pres.sumPoly_eval, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [pres.sum_mul_eval ω c horth b]
  rw [← pres.node_zero]
  simp only [eval_finsetSum, eval_mul, eval_C, pres.values]
  rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ
    (univ.filter fun k : Fin (n + 1) => k.val ≤ e))]
  · exact Finset.sum_congr rfl fun m _ => by ring
  · intro m _ hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm
    rw [hb0 m hm]
    ring

/-- **Original Theorem 5.2, orthogonality.** For `j < k ≤ n`,
`Σ_i z_i ω_i Ψ_k(z_i) Ψ_j(z_i) = 0`. -/
theorem sumPoly_orthogonal (j k : ℕ) (hjk : j < k) (hk : k ≤ n) :
    ∑ i, pres.node i * ω i * (pres.sumPoly k).eval (pres.node i) *
      (pres.sumPoly j).eval (pres.node i) = 0 := by
  have hdeg : (Polynomial.X * pres.sumPoly j).natDegree ≤ k := by
    refine natDegree_mul_le.trans ?_
    have := pres.sumPoly_natDegree_le j
    rw [natDegree_X]
    omega
  have h := pres.sum_mul_sumPoly_mul ω c horth k hk _ hdeg
  simp only [eval_mul, eval_X, zero_mul, mul_zero] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Original Theorem 5.2, norms.** For `k < n`,
`Σ_i z_i ω_i Ψ_k(z_i)² = γ_{k+1} σ_{k+1}²` with `σ_{k+1}² = c A_{0,k+1}` and
`γ_{k+1} = -c_k / c_{k+1}` (`c_k` the leading coefficient of `Φ_k`). -/
theorem sumPoly_norm (k : ℕ) (hk : k < n) :
    ∑ i, pres.node i * ω i * (pres.sumPoly k).eval (pres.node i) ^ 2 =
      -((pres.poly ⟨k, by omega⟩).leadingCoeff /
          (pres.poly ⟨k + 1, by omega⟩).leadingCoeff) * (c * A 0 ⟨k + 1, by omega⟩) := by
  set g : ℝ[X] := Polynomial.X * pres.sumPoly k with hg
  set m : Fin (n + 1) := ⟨k + 1, by omega⟩ with hm
  have hdeg : g.natDegree ≤ k + 1 := by
    refine natDegree_mul_le.trans ?_
    have := pres.sumPoly_natDegree_le k
    rw [natDegree_X]
    omega
  have h1 := pres.sum_mul_sumPoly_mul ω c horth (k + 1) (by omega) g hdeg
  have hg0 : g.eval 0 = 0 := by simp [g]
  rw [hg0, mul_zero] at h1
  have hsplit : ∀ i, (pres.sumPoly (k + 1)).eval (pres.node i) =
      (pres.sumPoly k).eval (pres.node i) + A i m := by
    intro i
    rw [pres.sumPoly_eval, pres.sumPoly_eval]
    have hball : (univ.filter fun l : Fin (n + 1) => l.val ≤ k + 1) =
        insert m (univ.filter fun l : Fin (n + 1) => l.val ≤ k) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hm,
        Fin.ext_iff]
      omega
    rw [hball, Finset.sum_insert (by simp [hm])]
    ring
  obtain ⟨b, hb0, hb⟩ := pres.exists_coeffs (k + 1) (by omega) g hdeg
  have hΦ := pres.sum_mul_eval ω c horth b m
  rw [← hb] at hΦ
  have hcoeff := pres.coeff_sum_C_mul_poly b m (fun l hl => hb0 l hl)
  rw [← hb] at hcoeff
  have hgc : g.coeff (k + 1) = (pres.poly ⟨k, by omega⟩).coeff k := by
    rw [hg, coeff_X_mul, pres.coeff_sumPoly k (by omega)]
  have hne : (pres.poly m).coeff m.val ≠ 0 := by
    rw [← pres.leadingCoeff_poly]; exact leadingCoeff_ne_zero.mpr (pres.nonzero m)
  have hbm : b m = (pres.poly ⟨k, by omega⟩).coeff k / (pres.poly m).coeff m.val := by
    rw [eq_div_iff hne, ← hgc]
    exact hcoeff.symm
  rw [pres.leadingCoeff_poly, pres.leadingCoeff_poly]
  simp only [hsplit, add_mul, mul_add, Finset.sum_add_distrib] at h1
  have hkey : ∑ i, ω i * (pres.sumPoly k).eval (pres.node i) * g.eval (pres.node i) =
      ∑ i, pres.node i * ω i * (pres.sumPoly k).eval (pres.node i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by simp [g, eval_mul]; ring
  rw [← hkey]
  rw [hΦ, hbm] at h1
  simp only [hm] at h1 ⊢
  linarith

/-- `Ψ_e` is orthogonal, for the weight `z_i ω_i` on the nodes `z_1, …, z_n`, to every
polynomial of degree less than `e`. -/
theorem sumPoly_orthogonal_lt (e : ℕ) (he : e ≤ n) (q : ℝ[X]) (hq : q.natDegree < e) :
    ∑ i : Fin n, pres.node i.succ * ω i.succ * (pres.sumPoly e).eval (pres.node i.succ) *
      q.eval (pres.node i.succ) = 0 := by
  have hdeg : (Polynomial.X * q).natDegree ≤ e := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    omega
  have h := pres.sum_mul_sumPoly_mul ω c horth e he _ hdeg
  simp only [eval_mul, eval_X, zero_mul, mul_zero] at h
  rw [Fin.sum_univ_succ, pres.node_zero] at h
  simp only [zero_mul, mul_zero, zero_add] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by ring

variable (hω : ∀ i, i ≠ 0 → 0 < ω i)
include hω

/-- **Original Theorem 5.3.** For positive weights and `e < n`, the sum polynomial
`Ψ_e` has `e` distinct real zeros, each strictly between two of the nodes
`z_1, …, z_n`. -/
theorem sumPoly_roots (e : ℕ) (he : e < n) :
    Multiset.card (pres.sumPoly e).roots = e ∧ (pres.sumPoly e).roots.Nodup ∧
      ∀ r ∈ (pres.sumPoly e).roots,
        (∃ i, i ≠ 0 ∧ pres.node i < r) ∧ ∃ j, j ≠ 0 ∧ r < pres.node j := by
  have hinj : Function.Injective fun i : Fin n => pres.node i.succ :=
    fun i j h => Fin.succ_injective _ (pres.node_injective h)
  obtain ⟨h1, h2, h3⟩ := roots_of_orthogonal (fun i : Fin n => pres.node i.succ) hinj
    (fun i => pres.node i.succ * ω i.succ)
    (fun i => mul_pos (pres.node_pos _ (Fin.succ_ne_zero i)) (hω _ (Fin.succ_ne_zero i)))
    (pres.sumPoly e) (pres.sumPoly_ne_zero e he.le) e (pres.sumPoly_natDegree e he.le)
    (by simpa using he)
    (fun q hq => pres.sumPoly_orthogonal_lt ω c horth e he.le q hq)
  refine ⟨h1, h2, fun r hr => ?_⟩
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h3 r hr
  exact ⟨⟨i.succ, Fin.succ_ne_zero i, hi⟩, ⟨j.succ, Fin.succ_ne_zero j, hj⟩⟩

/-- **Original Theorem 5.4.** Let `p_1, …, p_e` be the zeros of `Ψ_e`, `e < n`, with
their Christoffel numbers `w_k` for the weight `z_i ω_i`. Then
`Σ_k w_k f(p_k) = Σ_{i ≥ 1} z_i ω_i f(z_i)` for every `f` of degree at most `2e - 1`;
the Christoffel numbers are positive and are the only numbers with this property. -/
theorem sumPoly_quadrature (e : ℕ) (he : e < n) :
    (∀ f : ℝ[X], f.natDegree < 2 * e →
      ∑ x ∈ (pres.sumPoly e).roots.toFinset,
        christoffel (fun i : Fin n => pres.node i.succ)
          (fun i => pres.node i.succ * ω i.succ) (pres.sumPoly e).roots.toFinset x * f.eval x =
        ∑ i : Fin n, pres.node i.succ * ω i.succ * f.eval (pres.node i.succ)) ∧
    (∀ x ∈ (pres.sumPoly e).roots.toFinset,
      0 < christoffel (fun i : Fin n => pres.node i.succ)
        (fun i => pres.node i.succ * ω i.succ) (pres.sumPoly e).roots.toFinset x) ∧
    ∀ w' : ℝ → ℝ, (∀ f : ℝ[X], f.natDegree < 2 * e →
      ∑ x ∈ (pres.sumPoly e).roots.toFinset, w' x * f.eval x =
        ∑ i : Fin n, pres.node i.succ * ω i.succ * f.eval (pres.node i.succ)) →
      ∀ x ∈ (pres.sumPoly e).roots.toFinset,
        w' x = christoffel (fun i : Fin n => pres.node i.succ)
          (fun i => pres.node i.succ * ω i.succ) (pres.sumPoly e).roots.toFinset x := by
  classical
  obtain ⟨h1, h2, -⟩ := pres.sumPoly_roots ω c horth hω e he
  have hP : #(pres.sumPoly e).roots.toFinset = e := by
    rw [Multiset.toFinset_card_of_nodup h2, h1]
  have hroot : ∀ x ∈ (pres.sumPoly e).roots.toFinset, (pres.sumPoly e).eval x = 0 := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots (pres.sumPoly_ne_zero e he.le)] at hx
    exact hx
  have hinj : Function.Injective fun i : Fin n => pres.node i.succ :=
    fun i j h => Fin.succ_injective _ (pres.node_injective h)
  have horth' := fun q hq => pres.sumPoly_orthogonal_lt ω c horth e he.le q hq
  refine ⟨fun f hf => quadrature _ _ _ (pres.sumPoly_ne_zero e he.le) e
      (pres.sumPoly_natDegree e he.le) horth' _ hP hroot f hf, fun x hx => ?_,
    fun w' hw' x hx => quadrature_unique _ _ e _ hP w' hw' x hx⟩
  exact christoffel_pos _ hinj _
    (fun i => mul_pos (pres.node_pos _ (Fin.succ_ne_zero i)) (hω _ (Fin.succ_ne_zero i)))
    _ (pres.sumPoly_ne_zero e he.le) e (pres.sumPoly_natDegree e he.le) (by simpa using he)
    horth' _ hP hroot x hx

/-- If numbers `β_i` attached to the nodes `z_1, …, z_n` vanish except at zeros of
`Ψ_e` and satisfy the quadrature formula of degree `2e - 1`, then their regrouping
by node value is the Christoffel number at every zero of `Ψ_e`. -/
theorem regroup_eq_christoffel (e : ℕ) (he : e < n) (β : Fin n → ℝ)
    (hβ : ∀ i, β i ≠ 0 → (pres.sumPoly e).eval (pres.node i.succ) = 0)
    (hq : ∀ f : ℝ[X], f.natDegree < 2 * e →
      ∑ i, β i * f.eval (pres.node i.succ) =
        ∑ i : Fin n, pres.node i.succ * ω i.succ * f.eval (pres.node i.succ))
    (x : ℝ) (hx : x ∈ (pres.sumPoly e).roots.toFinset) :
    (∑ j, if pres.node j.succ = x then β j else 0) =
      christoffel (fun i : Fin n => pres.node i.succ)
        (fun i => pres.node i.succ * ω i.succ) (pres.sumPoly e).roots.toFinset x := by
  classical
  have hne := pres.sumPoly_ne_zero e he.le
  have hβP : ∀ j, β j ≠ 0 → pres.node j.succ ∈ (pres.sumPoly e).roots.toFinset :=
    fun j hj => by
      rw [Multiset.mem_toFinset, mem_roots hne]
      exact hβ j hj
  have hP' : #(pres.sumPoly e).roots.toFinset = e := by
    obtain ⟨h1, h2, -⟩ := pres.sumPoly_roots ω c horth hω e he
    rw [Multiset.toFinset_card_of_nodup h2, h1]
  refine quadrature_unique (fun i : Fin n => pres.node i.succ)
    (fun i => pres.node i.succ * ω i.succ) e _ hP'
    (fun x => ∑ j, if pres.node j.succ = x then β j else 0) (fun f hf => ?_) x hx
  rw [← hq f hf]
  exact sum_regroup (fun j : Fin n => pres.node j.succ) _ β hβP (fun x => f.eval x)

/-- **Identification of Christoffel numbers.** If numbers `β_i` attached to the nodes
`z_1, …, z_n` vanish except at zeros of `Ψ_e` and satisfy the quadrature formula of
degree `2e - 1`, then `β_i` is the Christoffel number of `z_i` when `z_i` is a zero
of `Ψ_e`, and `0` otherwise. -/
theorem eq_christoffel (e : ℕ) (he : e < n) (β : Fin n → ℝ)
    (hβ : ∀ i, β i ≠ 0 → (pres.sumPoly e).eval (pres.node i.succ) = 0)
    (hq : ∀ f : ℝ[X], f.natDegree < 2 * e →
      ∑ i, β i * f.eval (pres.node i.succ) =
        ∑ i : Fin n, pres.node i.succ * ω i.succ * f.eval (pres.node i.succ))
    (i : Fin n) :
    β i = if (pres.sumPoly e).eval (pres.node i.succ) = 0 then
      christoffel (fun i : Fin n => pres.node i.succ)
        (fun i => pres.node i.succ * ω i.succ) (pres.sumPoly e).roots.toFinset
        (pres.node i.succ) else 0 := by
  classical
  set P := (pres.sumPoly e).roots.toFinset with hP
  have hne := pres.sumPoly_ne_zero e he.le
  have hmem : ∀ x, x ∈ P ↔ (pres.sumPoly e).eval x = 0 := fun x => by
    rw [hP, Multiset.mem_toFinset, mem_roots hne]
    rfl
  have hβP : ∀ j, β j ≠ 0 → pres.node j.succ ∈ P := fun j hj => (hmem _).mpr (hβ j hj)
  set c' : ℝ → ℝ := fun x => ∑ j, if pres.node j.succ = x then β j else 0 with hc'
  have hquad : ∀ f : ℝ[X], f.natDegree < 2 * e →
      ∑ x ∈ P, c' x * f.eval x =
        ∑ i : Fin n, pres.node i.succ * ω i.succ * f.eval (pres.node i.succ) := by
    intro f hf
    rw [← hq f hf]
    exact sum_regroup (fun j : Fin n => pres.node j.succ) P β hβP (fun x => f.eval x)
  have hP' : #P = e := by
    obtain ⟨h1, h2, -⟩ := pres.sumPoly_roots ω c horth hω e he
    rw [hP, Multiset.toFinset_card_of_nodup h2, h1]
  have hci : c' (pres.node i.succ) = β i := by
    simp only [hc']
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have : pres.node j.succ ≠ pres.node i.succ := fun h =>
        hji (Fin.succ_injective _ (pres.node_injective h))
      simp [this]
    · simp
  split_ifs with hroot
  · rw [← hci]
    exact quadrature_unique _ _ e P hP' c' hquad _ ((hmem _).mpr hroot)
  · by_contra h
    exact hroot (hβ i h)

omit horth in
/-- The norms `σ'_j² = Σ_{i ≥ 1} z_i ω_i Ψ_j(z_i)²`, `j < n`, are positive. -/
theorem sumPoly_sq_pos (j : ℕ) (hj : j < n) :
    0 < ∑ i : Fin n,
      pres.node i.succ * ω i.succ * (pres.sumPoly j).eval (pres.node i.succ) ^ 2 := by
  have hinj : Function.Injective fun i : Fin n => pres.node i.succ :=
    fun i j h => Fin.succ_injective _ (pres.node_injective h)
  have hex : ∃ i : Fin n, (pres.sumPoly j).eval (pres.node i.succ) ≠ 0 := by
    by_contra h
    push Not at h
    refine pres.sumPoly_ne_zero j hj.le ?_
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj h
      (by rw [pres.sumPoly_natDegree j hj.le, Fintype.card_fin]; exact hj)
  obtain ⟨i, hi⟩ := hex
  have hw : ∀ k : Fin n, 0 < pres.node k.succ * ω k.succ := fun k =>
    mul_pos (pres.node_pos _ (Fin.succ_ne_zero k)) (hω _ (Fin.succ_ne_zero k))
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hw k).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hw i) (by positivity)⟩

/-- **Original Theorem 5.4, Christoffel formula (5.9).** For `e < n`, the Christoffel
number `w_k` of a zero `p_k` of `Ψ_e` satisfies
`w_k⁻¹ = Σ_{j < e} Ψ_j(p_k)² / σ'_j²`, where `σ'_j² = Σ_{i ≥ 1} z_i ω_i Ψ_j(z_i)²`. -/
theorem sumPoly_christoffel (e : ℕ) (he : e < n) (x : ℝ)
    (hx : x ∈ (pres.sumPoly e).roots.toFinset) :
    christoffel (fun i : Fin n => pres.node i.succ)
        (fun i => pres.node i.succ * ω i.succ) (pres.sumPoly e).roots.toFinset x *
      ∑ j : Fin e, (pres.sumPoly j).eval x ^ 2 /
        ∑ i : Fin n, pres.node i.succ * ω i.succ *
          (pres.sumPoly j).eval (pres.node i.succ) ^ 2 = 1 := by
  classical
  obtain ⟨h1, h2, -⟩ := pres.sumPoly_roots ω c horth hω e he
  have hP : #(pres.sumPoly e).roots.toFinset = e := by
    rw [Multiset.toFinset_card_of_nodup h2, h1]
  have hroot : ∀ x ∈ (pres.sumPoly e).roots.toFinset, (pres.sumPoly e).eval x = 0 := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots (pres.sumPoly_ne_zero e he.le)] at hx
    exact hx
  have horth' := fun q hq => pres.sumPoly_orthogonal_lt ω c horth e he.le q hq
  have hpair : ∀ j k : ℕ, j < k → k < e →
      ∑ i : Fin n, pres.node i.succ * ω i.succ * (pres.sumPoly k).eval (pres.node i.succ) *
        (pres.sumPoly j).eval (pres.node i.succ) = 0 := by
    intro j k hjk hk
    exact pres.sumPoly_orthogonal_lt ω c horth k (by omega) _
      ((pres.sumPoly_natDegree_le j).trans_lt hjk)
  refine christoffel_mul_sum _ _ _ (pres.sumPoly_ne_zero e he.le) e
    (pres.sumPoly_natDegree e he.le) horth' _ hP hroot (fun j => pres.sumPoly j)
    (fun j => (pres.sumPoly_natDegree_le j).trans_lt j.isLt) (fun j l hjl => ?_)
    (fun j => (pres.sumPoly_sq_pos ω hω j (by omega)).ne') x hx
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjl) with h | h
  · rw [← hpair j l h l.isLt]
    exact Finset.sum_congr rfl fun i _ => by ring
  · exact hpair l j h j.isLt

end Presentation
end
end Delsarte.PolynomialTheory

namespace Delsarte.AssociationScheme
open Finset Polynomial Delsarte.PolynomialTheory
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
variable {S : AssociationScheme X (Fin (n + 1))}

namespace CanonicalSpectralData
variable (D : S.CanonicalSpectralData)

theorem lloyd_eq_sumPoly (pres : D.PPolynomial) (e : ℕ) : D.lloyd pres e = pres.sumPoly e :=
  rfl

/-- The orthogonality relation of the first eigenmatrix in the form used by the
abstract theory: `Σ_i μ_i P_m(i) P_l(i) = |X| P_m(0) δ_{ml}`. -/
theorem orthogonal_P (m l : Fin (n + 1)) :
    ∑ i, D.multiplicity i * D.P i m * D.P i l =
      if m = l then (Fintype.card X : ℝ) * D.P 0 m else 0 := by
  rw [D.sum_multiplicity_mul_P_mul_P m l, D.P_principal]

/-- **Reproducing property** of the sum polynomials: for `deg g ≤ e`,
`Σ_i μ_i Ψ_e(z_i) g(z_i) = |X| g(0)`. -/
theorem sum_multiplicity_mul_lloyd_mul (pres : D.PPolynomial) (e : ℕ) (he : e ≤ n)
    (g : ℝ[X]) (hg : g.natDegree ≤ e) :
    ∑ i, D.multiplicity i * (D.lloyd pres e).eval (pres.node i) * g.eval (pres.node i) =
      (Fintype.card X : ℝ) * g.eval 0 :=
  pres.sum_mul_sumPoly_mul _ _ D.orthogonal_P e he g hg

/-- **Original Theorem 5.2, orthogonality.** For `j < k ≤ n`,
`Σ_i z_i μ_i Ψ_k(z_i) Ψ_j(z_i) = 0`. -/
theorem lloyd_orthogonal (pres : D.PPolynomial) (j k : ℕ) (hjk : j < k) (hk : k ≤ n) :
    ∑ i, pres.node i * D.multiplicity i * (D.lloyd pres k).eval (pres.node i) *
      (D.lloyd pres j).eval (pres.node i) = 0 :=
  pres.sumPoly_orthogonal _ _ D.orthogonal_P j k hjk hk

/-- **Original Theorem 5.2, norms.** For `k < n`,
`Σ_i z_i μ_i Ψ_k(z_i)² = γ_{k+1} σ_{k+1}²`, with `σ_{k+1}² = |X| v_{k+1}` and
`γ_{k+1} = -c_k / c_{k+1}` (`c_k` the leading coefficient of `Φ_k`). -/
theorem lloyd_norm (pres : D.PPolynomial) (k : ℕ) (hk : k < n) :
    ∑ i, pres.node i * D.multiplicity i * (D.lloyd pres k).eval (pres.node i) ^ 2 =
      -((pres.poly ⟨k, by omega⟩).leadingCoeff /
          (pres.poly ⟨k + 1, by omega⟩).leadingCoeff) *
        ((Fintype.card X : ℝ) * S.valency (⟨k + 1, by omega⟩ : Fin (n + 1))) := by
  rw [← D.P_principal]
  exact pres.sumPoly_norm _ _ D.orthogonal_P k hk

/-- **Original Theorem 5.3** for a P-polynomial scheme: the Lloyd polynomial `Ψ_e`,
`e < n`, has `e` distinct zeros, strictly inside the range of `z_1, …, z_n`. -/
theorem lloyd_roots (pres : D.PPolynomial) (e : ℕ) (he : e < n) :
    Multiset.card (D.lloyd pres e).roots = e ∧ (D.lloyd pres e).roots.Nodup ∧
      ∀ r ∈ (D.lloyd pres e).roots,
        (∃ i, i ≠ 0 ∧ pres.node i < r) ∧ ∃ j, j ≠ 0 ∧ r < pres.node j :=
  pres.sumPoly_roots _ _ D.orthogonal_P (fun i _ => D.multiplicity_pos i) e he

/-- **Original Theorem 5.4** for a P-polynomial scheme: Gaussian quadrature on the
zeros of the Lloyd polynomial. -/
theorem lloyd_quadrature (pres : D.PPolynomial) (e : ℕ) (he : e < n)
    (f : ℝ[X]) (hf : f.natDegree < 2 * e) :
    ∑ x ∈ (D.lloyd pres e).roots.toFinset,
      christoffel (fun i : Fin n => pres.node i.succ)
        (fun i => pres.node i.succ * D.multiplicity i.succ)
        (D.lloyd pres e).roots.toFinset x * f.eval x =
      ∑ i : Fin n, pres.node i.succ * D.multiplicity i.succ * f.eval (pres.node i.succ) :=
  (pres.sumPoly_quadrature _ _ D.orthogonal_P (fun i _ => D.multiplicity_pos i) e he).1 f hf

/-- **Original Theorem 5.4, Christoffel formula (5.9)** for a P-polynomial scheme: the
Christoffel number `w_k` of a zero `p_k` of the Lloyd polynomial `Ψ_e`, `e < n`,
satisfies `w_k⁻¹ = Σ_{j < e} Ψ_j(p_k)² / σ'_j²` with
`σ'_j² = Σ_{i ≥ 1} z_i μ_i Ψ_j(z_i)²`. -/
theorem lloyd_christoffel (pres : D.PPolynomial) (e : ℕ) (he : e < n) (x : ℝ)
    (hx : x ∈ (D.lloyd pres e).roots.toFinset) :
    christoffel (fun i : Fin n => pres.node i.succ)
        (fun i => pres.node i.succ * D.multiplicity i.succ)
        (D.lloyd pres e).roots.toFinset x *
      ∑ j : Fin e, (D.lloyd pres j).eval x ^ 2 /
        ∑ i : Fin n, pres.node i.succ * D.multiplicity i.succ *
          (D.lloyd pres j).eval (pres.node i.succ) ^ 2 = 1 :=
  pres.sumPoly_christoffel _ _ D.orthogonal_P (fun i _ => D.multiplicity_pos i) e he x hx

/-- **Original Theorem 5.8 (distance distribution of a perfect code).** Let `Y` be a
code with minimum distance at least `2e + 1`, `2e < n`, attaining the Hamming bound in
a P-polynomial scheme. Let `p_k` be the zeros of the Lloyd polynomial `Ψ_e` and `w_k`
their Christoffel numbers for the weight `z_i μ_i`. Then for every `j`,
`a_j = |X|⁻¹ Σ_k p_k⁻¹ w_k Φ_j(p_k) + Ψ_e(0)⁻¹ Φ_j(0)`. -/
theorem perfect_distribution (pres : D.PPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (e : ℕ) (he : 2 * e < n) (hY : MinDistGt (S := S) Y (2 * e))
    (hperf : (Y.card : ℝ) * ∑ k ∈ ball (n := n) e, (S.valency k : ℝ) = Fintype.card X)
    (j : Fin (n + 1)) :
    S.innerDistribution Y j =
      (Fintype.card X : ℝ)⁻¹ * ∑ x ∈ (D.lloyd pres e).roots.toFinset,
        x⁻¹ * christoffel (fun i : Fin n => pres.node i.succ)
          (fun i => pres.node i.succ * D.multiplicity i.succ)
          (D.lloyd pres e).roots.toFinset x * (pres.poly j).eval x +
      ((D.lloyd pres e).eval 0)⁻¹ * (pres.poly j).eval 0 := by
  classical
  set a := S.innerDistribution Y with ha_def
  set b : Fin (n + 1) → ℝ := LinearProgramming.transform D.Q a with hb
  have hXc : (Fintype.card X : ℝ) ≠ 0 := S.card_ne_zero_real
  have hQP : ∀ u l, ∑ i, D.Q u i * D.P i l = if u = l then (Fintype.card X : ℝ) else 0 := by
    intro u l
    have := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => M u l) D.Q_mul_P
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hinv : ∀ l, ∑ i, b i * D.P i l = Fintype.card X * a l := by
    intro l
    simp only [hb, LinearProgramming.transform, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hQP, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  have ha : ∀ l : Fin (n + 1), l.val ≤ 2 * e → a l = if l = 0 then 1 else 0 := by
    intro l hl
    split_ifs with h
    · subst h; exact S.innerDistribution_zero Y hne
    · exact innerDistribution_eq_zero_of_minDistGt Y (2 * e) hY l
        (Nat.one_le_iff_ne_zero.mpr fun h' => h (Fin.ext h')) hl
  have hμ : ∀ l, ∑ i, D.multiplicity i * D.P i l =
      if l = 0 then (Fintype.card X : ℝ) else 0 := by
    intro l
    have h := D.orthogonal_P 0 l
    simp only [D.P_zero, mul_one] at h
    rw [h]
    by_cases hl : l = 0 <;> simp [hl, eq_comm]
  -- `b - μ` is orthogonal to `Φ_0, …, Φ_{2e}`
  have hd : ∀ l : Fin (n + 1), l.val ≤ 2 * e →
      ∑ i, (b i - D.multiplicity i) * D.P i l = 0 := by
    intro l hl
    simp only [sub_mul, Finset.sum_sub_distrib, hinv, hμ, ha l hl]
    split_ifs <;> ring
  have hq : ∀ f : ℝ[X], f.natDegree < 2 * e →
      ∑ i : Fin n, b i.succ * pres.node i.succ * f.eval (pres.node i.succ) =
        ∑ i : Fin n, pres.node i.succ * D.multiplicity i.succ * f.eval (pres.node i.succ) := by
    intro f hf
    have h := pres.sum_mul_node_mul_eq_zero (fun i => b i - D.multiplicity i) (2 * e) he.le
      hd f hf
    rw [← sub_eq_zero, ← h, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the nonzero `b_i`, `i ≠ 0`, sit at zeros of `Ψ_e`
  have hroot := (D.lloyd_perfect pres Y hne e he.le hY hperf).1
  set β : Fin n → ℝ := fun i => b i.succ * pres.node i.succ with hβdef
  have hβ : ∀ i, β i ≠ 0 → (pres.sumPoly e).eval (pres.node i.succ) = 0 := by
    intro i hi
    exact hroot i.succ (Fin.succ_ne_zero i) (left_ne_zero_of_mul hi)
  have hreg := fun x hx => pres.regroup_eq_christoffel _ _ D.orthogonal_P
    (fun i _ => D.multiplicity_pos i) e (by omega) β hβ
    (fun f hf => by rw [← hq f hf]) x hx
  have hne' := pres.sumPoly_ne_zero e (by omega)
  have hβP : ∀ i, β i ≠ 0 → pres.node i.succ ∈ (pres.sumPoly e).roots.toFinset :=
    fun i hi => by
      rw [Multiset.mem_toFinset, mem_roots hne']
      exact hβ i hi
  -- expand `|X| a_j`
  have hmain := hinv j
  rw [Fin.sum_univ_succ] at hmain
  have hsplit : ∑ i : Fin n, b i.succ * D.P i.succ j =
      ∑ i : Fin n, β i * ((pres.node i.succ)⁻¹ * (pres.poly j).eval (pres.node i.succ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz := (pres.node_pos _ (Fin.succ_ne_zero i)).ne'
    rw [pres.values, hβdef]
    field_simp
  rw [hsplit, ← sum_regroup (fun i : Fin n => pres.node i.succ) _ β hβP
    (fun x => x⁻¹ * (pres.poly j).eval x)] at hmain
  rw [Finset.sum_congr rfl fun x hx => by rw [hreg x hx]] at hmain
  -- `b_0 = |Y| = |X| / Ψ_e(0)` and `P_j(0) = Φ_j(0)`
  have hb0 : b 0 = Y.card := D.transform_zero Y hne
  have hP0 : D.P 0 j = (pres.poly j).eval 0 := by rw [← pres.values, pres.node_zero]
  have hΨ0 : (D.lloyd pres e).eval 0 = ∑ k ∈ ball (n := n) e, (S.valency k : ℝ) := by
    rw [← pres.node_zero, D.lloyd_eval]
    exact Finset.sum_congr rfl fun k _ => D.P_principal k
  have hV : (D.lloyd pres e).eval 0 ≠ 0 := by
    rw [hΨ0]; exact (sum_ball_valency_pos (S := S) e).ne'
  have hY' : (Y.card : ℝ) = Fintype.card X * ((D.lloyd pres e).eval 0)⁻¹ := by
    rw [hΨ0, ← hperf]
    field_simp [(sum_ball_valency_pos (S := S) e).ne']
  rw [hb0, hP0, hY'] at hmain
  rw [lloyd_eq_sumPoly] at *
  apply mul_left_cancel₀ hXc
  rw [← hmain]
  field_simp
  simp only [Finset.mul_sum]
  ring

end CanonicalSpectralData
end
end Delsarte.AssociationScheme
