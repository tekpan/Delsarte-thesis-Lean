module
public import Delsarte.PolynomialSchemes.Metric

@[expose] public section

/-!
# The distribution matrix of a code in a metric scheme

Original Section 5.2.3. For a code `Y` the distribution matrix has entries
`B(x, i) = #{y ∈ Y | ρ(x, y) = i}` (`outerDistribution`). Let `L` be the set of
indices `k ≠ 0` with `(aQ)_k ≠ 0`, where `a` is the distance distribution; its size
`r` is the *external distance*.

* Theorem 5.9: for each `m` with `m + r ≤ n` there is a vector `β`, depending
  only on `a`, with `β_{m+r} ≠ 0`, `β_k = 0` for `k > m + r`, and
  `Σ_k β_k B(x, k) = δ_{0m}` for every `x`. Hence the columns `B_0, …, B_{r-1}`
  and the all-one vector determine `B`.
* Theorem 5.10: every point is within distance `r` of the code.
* Theorems 5.11–5.13: rows of `B` with the same distance to the code agree when
  that distance is at most `d - r` or equal to `r`; codes with `d ≥ r` are
  regular, and codes with `d ≥ 2r - 1` are completely regular.
* Theorem 5.14: `v_0 + ⋯ + v_e ≤ |X| / |Y| ≤ v_0 + ⋯ + v_r`, and equality on the
  right forces the spheres of radius `r` around the codewords to be disjoint.
* Theorem 5.15(i): if `d - 1 ≥ r`, the minimal polynomial has components
  `β_0 = ⋯ = β_{d-1-r} = 1` in the basis of the orthogonal polynomials.
-/

namespace Delsarte.AssociationScheme
open Finset Polynomial Delsarte.PolynomialTheory
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
variable {S : AssociationScheme X (Fin (n + 1))}

/-- The indices `k ≠ 0` with `(aQ)_k ≠ 0`; their number is the external distance. -/
abbrev externalSet (D : S.CanonicalSpectralData) (a : Fin (n + 1) → ℝ) :
    Finset (Fin (n + 1)) :=
  {k | k ≠ 0 ∧ LinearProgramming.transform D.Q a k ≠ 0}

theorem card_externalSet_le (D : S.CanonicalSpectralData) (a : Fin (n + 1) → ℝ) :
    #(externalSet D a) ≤ n := by
  have h : externalSet D a ⊆ univ.erase 0 := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [hk.1]
  have := Finset.card_le_card h
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    at this
  omega

/-- The row sums of the distribution matrix are `|Y|`. -/
theorem sum_outerDistribution (Y : Finset X) (x : X) :
    ∑ i, S.outerDistribution Y x i = Y.card := by
  simp only [outerDistribution, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp [adjacency]

/-- An entry of the distribution matrix is a count. -/
theorem outerDistribution_eq_card (Y : Finset X) (x : X) (i : Fin (n + 1)) :
    S.outerDistribution Y x i = #{y ∈ Y | S.relation x y = i} := by
  simp [outerDistribution, adjacency, Finset.sum_boole]

namespace CanonicalSpectralData
variable (D : S.CanonicalSpectralData)

/-- The key identity behind original Theorem 5.9: pairing a vector `β` with a row
of the distribution matrix, in terms of `β(z_u) = Σ_k β_k P_k(u)`. -/
theorem sum_mul_outer (Y : Finset X) (b : Fin (n + 1) → ℝ) (x : X) :
    (Fintype.card X : ℝ) * ∑ k, b k * S.outerDistribution Y x k =
      ∑ u, (∑ k, b k * D.P u k) * (S.outerDistribution Y * D.Q) x u := by
  have h1 (u : Fin (n + 1)) : ∑ k, b k * D.P u k = (Matrix.mulVec D.P b) u := by
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have h2 : ∑ k, b k * S.outerDistribution Y x k = (Matrix.mulVec (S.outerDistribution Y) b) x := by
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have h3 : ∑ u, (Matrix.mulVec D.P b) u * (S.outerDistribution Y * D.Q) x u =
      (Matrix.mulVec (S.outerDistribution Y * D.Q) (Matrix.mulVec D.P b)) x := by
    simp [Matrix.mulVec, dotProduct, mul_comm]
  simp only [h1, h2, h3]
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, D.Q_mul_P, Matrix.mul_smul, Matrix.mul_one]
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- **Original Theorem 5.9.** Let `r` be the external distance of `Y` in a
P-polynomial scheme and `m + r ≤ n`. There is `β` with `β_{m+r} ≠ 0` and
`β_k = 0` for `k > m + r` such that `Σ_k β_k B(x, k) = δ_{0m}` for every point `x`
and every nonempty code with the same distance distribution as `Y`. -/
theorem exists_outer_relation (pres : D.PPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (m : ℕ) (hm : m + #(externalSet D (S.innerDistribution Y)) ≤ n) :
    ∃ β : Fin (n + 1) → ℝ,
      (∀ k : Fin (n + 1), m + #(externalSet D (S.innerDistribution Y)) < k.val →
        β k = 0) ∧
      β ⟨m + #(externalSet D (S.innerDistribution Y)), by omega⟩ ≠ 0 ∧
      ∀ Y' : Finset X, Y'.Nonempty → S.innerDistribution Y' = S.innerDistribution Y →
        ∀ x, ∑ k, β k * S.outerDistribution Y' x k = if m = 0 then 1 else 0 := by
  classical
  set a := S.innerDistribution Y
  set L := externalSet D a
  set r := #L
  set γ : ℝ[X] := Polynomial.X ^ m * ∏ i ∈ L, (Polynomial.X - C (pres.node i))
  have hγmonic : γ.Monic :=
    (monic_X_pow m).mul (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _)
  have hγdeg : γ.natDegree = m + r := by
    simp only [γ]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero)
        (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _).ne_zero,
      natDegree_X_pow, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp [r]
  obtain ⟨c, hc0, hc⟩ := pres.exists_coeffs (m + r) hm γ hγdeg.le
  have hcr : c ⟨m + r, by omega⟩ ≠ 0 := by
    intro h
    rcases Nat.eq_zero_or_pos (m + r) with h0 | hpos
    · have hγ1 : γ = 1 := eq_one_of_monic_natDegree_zero hγmonic (by omega)
      have heval := congrArg (eval (pres.node 0)) hc
      rw [hγ1, eval_one] at heval
      simp only [eval_finsetSum, eval_mul, eval_C, pres.values] at heval
      rw [Finset.sum_eq_single 0 (fun k _ hk => by
        rw [hc0 k (by have : k.val ≠ 0 := fun h => hk (Fin.ext h); omega), zero_mul])
        (by simp)] at heval
      have h00 : (⟨m + r, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (show m + r = 0 by omega)
      rw [h00] at h
      rw [h, zero_mul] at heval
      exact one_ne_zero heval
    · have hle : γ.natDegree ≤ m + r - 1 := by
        rw [hc]
        apply natDegree_sum_le_of_forall_le
        intro k _
        by_cases hk : k.val ≤ m + r - 1
        · exact (natDegree_C_mul_le _ _).trans (by rw [pres.degree]; exact hk)
        · have hck : c k = 0 := by
            rcases Nat.lt_or_ge (m + r) k.val with h' | h'
            · exact hc0 k h'
            · have : k = ⟨m + r, by omega⟩ := Fin.ext (by simp only; omega)
              rw [this, h]
          simp [hck]
      omega
  -- the value at the principal node
  have hγ0 : γ.eval (pres.node 0) = if m = 0 then ∏ i ∈ L, (0 - pres.node i) else 0 := by
    simp only [γ, eval_mul, eval_pow, eval_X, eval_prod, eval_sub, eval_C, pres.node_zero]
    split_ifs with h
    · simp [h]
    · simp [zero_pow h]
  have hprod : ∏ i ∈ L, (0 - pres.node i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    simp only [L, externalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have : pres.node i ≠ pres.node 0 := fun h => hi.1 (pres.node_injective h)
    rw [pres.node_zero] at this
    simpa using this
  set κ : ℝ := (Fintype.card X : ℝ) / ((Y.card : ℝ) * ∏ i ∈ L, (0 - pres.node i))
  have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  refine ⟨fun k => κ * c k, fun k hk => by simp [hc0 k hk], ?_, ?_⟩
  · simp only [κ]
    refine mul_ne_zero (div_ne_zero S.card_ne_zero_real (mul_ne_zero hYc hprod)) hcr
  · intro Y' hne' ha' x
    have hcard : (Y'.card : ℝ) = Y.card := by
      rw [← S.sum_innerDistribution Y' hne', ← S.sum_innerDistribution Y hne, ha']
    have hkey := D.sum_mul_outer Y' c x
    have hval (u : Fin (n + 1)) : ∑ k, c k * D.P u k = γ.eval (pres.node u) := by
      rw [hc]
      simp [eval_finsetSum, pres.values]
    simp only [hval] at hkey
    have hR : ∑ u, γ.eval (pres.node u) * (S.outerDistribution Y' * D.Q) x u =
        γ.eval (pres.node 0) * (S.outerDistribution Y' * D.Q) x 0 := by
      apply Finset.sum_eq_single 0
      · intro u _ hu
        by_cases huL : u ∈ L
        · have : γ.eval (pres.node u) = 0 := by
            simp only [γ, eval_mul, eval_prod]
            rw [Finset.prod_eq_zero huL (by simp), mul_zero]
          rw [this, zero_mul]
        · have hzero : LinearProgramming.transform D.Q a u = 0 := by
            by_contra h
            exact huL (by simp [L, externalSet, hu, h])
          have hT : (∑ i, S.innerDistribution Y' i * D.Q i u) = 0 := by
            rw [ha']
            exact hzero
          rw [(S.transform_zero_iff_outer D.toSpectralData Y' hne' u).mp hT x, mul_zero]
      · simp
    rw [hR] at hkey
    · have hcol0 : (S.outerDistribution Y' * D.Q) x 0 = Y'.card := by
        simp only [Matrix.mul_apply, D.Q_zero, mul_one]
        exact sum_outerDistribution Y' x
      rw [hcol0, hγ0, hcard] at hkey
      have hsum : ∑ k, κ * c k * S.outerDistribution Y' x k =
          κ * ∑ k, c k * S.outerDistribution Y' x k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hsum]
      have hX := S.card_ne_zero_real
      split_ifs at hkey ⊢ with h0
      · simp only [κ]
        field_simp
        linear_combination hkey
      · rw [zero_mul] at hkey
        rcases mul_eq_zero.mp hkey with h | h
        · exact absurd h hX
        · rw [h, mul_zero]

/-- **Original Theorem 5.10** for P-polynomial schemes: every point lies within
the external distance `r` of some codeword. -/
theorem exists_mem_le_external (pres : D.PPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (x : X) : ∃ y ∈ Y, (S.relation x y).val ≤ #(externalSet D (S.innerDistribution Y)) := by
  classical
  set r := #(externalSet D (S.innerDistribution Y))
  obtain ⟨β, hβ0, -, hβ⟩ := D.exists_outer_relation pres Y hne 0
    (by simpa using card_externalSet_le D (S.innerDistribution Y))
  have h1 := hβ Y hne rfl x
  simp only [ite_true] at h1
  by_contra hfar
  push Not at hfar
  have : ∑ k, β k * S.outerDistribution Y x k = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val ≤ r
    · rw [outerDistribution_eq_card]
      have : #{y ∈ Y | S.relation x y = k} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hy hyk
        have := hfar y hy
        rw [hyk] at this
        omega
      rw [this, Nat.cast_zero, mul_zero]
    · rw [hβ0 k (by omega), zero_mul]
  rw [this] at h1
  exact zero_ne_one h1

/-- Original Theorem 5.9, consequence: two rows of the distribution matrix that
agree in the columns `0, …, r - 1` agree everywhere. -/
theorem outer_row_eq (pres : D.PPolynomial) (Y : Finset X) (hne : Y.Nonempty) (x x' : X)
    (h : ∀ i : Fin (n + 1), i.val < #(externalSet D (S.innerDistribution Y)) →
      S.outerDistribution Y x i = S.outerDistribution Y x' i) (i : Fin (n + 1)) :
    S.outerDistribution Y x i = S.outerDistribution Y x' i := by
  classical
  set r := #(externalSet D (S.innerDistribution Y))
  suffices H : ∀ j : ℕ, ∀ i : Fin (n + 1), i.val = j →
      S.outerDistribution Y x i = S.outerDistribution Y x' i from H i.val i rfl
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij
  by_cases hjr : j < r
  · exact h i (by omega)
  obtain ⟨β, hβ0, hβi, hβ⟩ := D.exists_outer_relation pres Y hne (j - r)
    (by have := i.isLt; omega)
  have hidx : (⟨j - r + r, by have := i.isLt; omega⟩ : Fin (n + 1)) = i :=
    Fin.ext (show j - r + r = i.val by omega)
  rw [hidx] at hβi
  have hx := hβ Y hne rfl x
  have hx' := hβ Y hne rfl x'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hx hx'
  have hrest : ∑ k ∈ univ.erase i, β k * S.outerDistribution Y x k =
      ∑ k ∈ univ.erase i, β k * S.outerDistribution Y x' k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hki : k.val ≠ i.val := fun h' => (Finset.ne_of_mem_erase hk) (Fin.ext h')
    rcases Nat.lt_or_gt_of_ne hki with hlt | hgt
    · rw [ih k.val (by omega) k rfl]
    · rw [hβ0 k (by omega), zero_mul, zero_mul]
  rw [hrest] at hx
  have := hx.trans hx'.symm
  exact mul_left_cancel₀ hβi (by linarith)

end CanonicalSpectralData

/-- `x` is at distance exactly `j` from the code `Y`. -/
def IsNearest (S : AssociationScheme X (Fin (n + 1))) (Y : Finset X) (x : X) (j : ℕ) :
    Prop :=
  (∃ y ∈ Y, (S.relation x y).val = j) ∧ ∀ y ∈ Y, j ≤ (S.relation x y).val

namespace IsMetric
variable (hM : S.IsMetric)
include hM

/-- In a metric scheme a geodesic passes through every intermediate distance. -/
theorem exists_between (x y : X) (s : ℕ) (hs : s ≤ (S.relation x y).val) :
    ∃ z, (S.relation x z).val = s ∧ (S.relation z y).val = (S.relation x y).val - s := by
  induction s with
  | zero => exact ⟨x, by simp, by simp⟩
  | succ s ih =>
    obtain ⟨z, hz1, hz2⟩ := ih (by omega)
    obtain ⟨w, hw1, hw2⟩ := hM.nondegenerate z y (by omega)
    refine ⟨w, ?_, by omega⟩
    have t1 := hM.triangle x z w
    have t2 := hM.triangle x w y
    omega

/-- **Original Theorem 5.10.** In a metric scheme every point lies within the
external distance `r` of some codeword. -/
theorem exists_mem_le_external (D : S.CanonicalSpectralData) (Y : Finset X)
    (hne : Y.Nonempty) (x : X) :
    ∃ y ∈ Y, (S.relation x y).val ≤ #(externalSet D (S.innerDistribution Y)) := by
  obtain ⟨pres⟩ := hM.nonempty_pPolynomial D
  exact D.exists_mem_le_external pres Y hne x

/-- The first `r` entries of the row of a point at distance `j` from the code, when
`j + r ≤ d` or `j = r` (proof of original Theorem 5.11). -/
theorem outer_low_entries (Y : Finset X) (d r : ℕ)
    (hd : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → d ≤ (S.relation y y').val)
    (x : X) (j : ℕ) (hx : IsNearest S Y x j) (hj : j + r ≤ d ∨ j = r)
    (i : Fin (n + 1)) (hi : i.val < r) :
    S.outerDistribution Y x i = if i.val = j then 1 else 0 := by
  classical
  obtain ⟨⟨y0, hy0, hy0j⟩, hmin⟩ := hx
  rw [outerDistribution_eq_card]
  rcases hj with hj | hj
  · by_cases hij : i.val = j
    · have hset : ({y ∈ Y | S.relation x y = i} : Finset X) = {y0} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hy, hyi⟩
          by_contra hne
          have h1 := hd y0 hy0 y hy (Ne.symm hne)
          have t := hM.triangle y0 x y
          rw [hM.symm y0 x, hy0j, hyi] at t
          omega
        · rintro rfl
          exact ⟨hy0, Fin.ext (by omega)⟩
      simp [hset, hij]
    · simp only [hij, ↓reduceIte]
      have : #{y ∈ Y | S.relation x y = i} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hy hyi
        by_cases hyy : y = y0
        · subst hyy
          rw [hyi] at hy0j
          exact hij hy0j
        · have h1 := hd y0 hy0 y hy (Ne.symm hyy)
          have t := hM.triangle y0 x y
          rw [hM.symm y0 x, hy0j, hyi] at t
          omega
      rw [this, Nat.cast_zero]
  · subst hj
    simp only [show ¬ i.val = j by omega, ↓reduceIte]
    have : #{y ∈ Y | S.relation x y = i} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy hyi
      have := hmin y hy
      rw [hyi] at this
      omega
    rw [this, Nat.cast_zero]

/-- **Original Theorem 5.11.** For a code of minimum distance at least `d` and
external distance `r`, all rows of the distribution matrix belonging to points at
the same distance `j` from the code coincide when `j ≤ d - r` or `j = r`. -/
theorem outer_row_eq_of_nearest (D : S.CanonicalSpectralData) (Y : Finset X)
    (hne : Y.Nonempty) (d : ℕ)
    (hd : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → d ≤ (S.relation y y').val)
    (x x' : X) (j : ℕ) (hx : IsNearest S Y x j) (hx' : IsNearest S Y x' j)
    (hj : j + #(externalSet D (S.innerDistribution Y)) ≤ d ∨
      j = #(externalSet D (S.innerDistribution Y))) (i : Fin (n + 1)) :
    S.outerDistribution Y x i = S.outerDistribution Y x' i := by
  obtain ⟨pres⟩ := hM.nonempty_pPolynomial D
  apply D.outer_row_eq pres Y hne x x'
  intro k hk
  rw [hM.outer_low_entries Y d _ hd x j hx hj k hk,
    hM.outer_low_entries Y d _ hd x' j hx' hj k hk]

/-- **Original Theorem 5.12.** A code whose minimum distance is at least its
external distance is regular: all rows `B(y)`, `y ∈ Y`, coincide. -/
theorem regular (D : S.CanonicalSpectralData) (Y : Finset X) (hne : Y.Nonempty) (d : ℕ)
    (hd : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → d ≤ (S.relation y y').val)
    (hrd : #(externalSet D (S.innerDistribution Y)) ≤ d)
    (y y' : X) (hy : y ∈ Y) (hy' : y' ∈ Y) (i : Fin (n + 1)) :
    S.outerDistribution Y y i = S.outerDistribution Y y' i := by
  have hnear (z : X) (hz : z ∈ Y) : IsNearest S Y z 0 :=
    ⟨⟨z, hz, by simp⟩, fun _ _ => Nat.zero_le _⟩
  exact hM.outer_row_eq_of_nearest D Y hne d hd y y' 0 (hnear y hy) (hnear y' hy')
    (Or.inl (by omega)) i

/-- **Original Theorem 5.13.** If `d ≥ 2r - 1`, the code is completely regular: the
row `B(x)` depends only on the distance from `x` to the code. -/
theorem completelyRegular (D : S.CanonicalSpectralData) (Y : Finset X) (hne : Y.Nonempty)
    (d : ℕ) (hd : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → d ≤ (S.relation y y').val)
    (hrd : 2 * #(externalSet D (S.innerDistribution Y)) ≤ d + 1)
    (x x' : X) (j : ℕ) (hx : IsNearest S Y x j) (hx' : IsNearest S Y x' j)
    (i : Fin (n + 1)) :
    S.outerDistribution Y x i = S.outerDistribution Y x' i := by
  apply hM.outer_row_eq_of_nearest D Y hne d hd x x' j hx hx'
  obtain ⟨y, hy, hyr⟩ := hM.exists_mem_le_external D Y hne x
  have := hx.2 y hy
  omega

omit hM in
/-- The sphere of radius `e` around `y` has `v_0 + ⋯ + v_e` points. -/
theorem card_sphere (y : X) (e : ℕ) :
    (#{x | (S.relation y x).val ≤ e} : ℝ) =
      ∑ k ∈ CanonicalSpectralData.ball (n := n) e, (S.valency k : ℝ) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => S.relation y x)
    (t := CanonicalSpectralData.ball (n := n) e)]
  · push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [← S.valency_count k y]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [h]; simpa using (show k ∈ CanonicalSpectralData.ball (n := n) e
        from by assumption), h⟩
  · intro x hx
    simpa [CanonicalSpectralData.ball] using hx

/-- **Original Theorem 5.14, inequalities.** For a code with minimum distance
greater than `2e` and external distance `r`,
`|Y| (v_0 + ⋯ + v_e) ≤ |X| ≤ |Y| (v_0 + ⋯ + v_r)`. -/
theorem sphere_bounds (D : S.CanonicalSpectralData) (Y : Finset X) (hne : Y.Nonempty)
    (e : ℕ) (he : 2 * e ≤ n) (hY : CanonicalSpectralData.MinDistGt (S := S) Y (2 * e)) :
    (Y.card : ℝ) * ∑ k ∈ CanonicalSpectralData.ball (n := n) e, (S.valency k : ℝ) ≤
        Fintype.card X ∧
      (Fintype.card X : ℝ) ≤ Y.card * ∑ k ∈ CanonicalSpectralData.ball (n := n)
        #(externalSet D (S.innerDistribution Y)), (S.valency k : ℝ) := by
  classical
  refine ⟨hM.hamming_bound D Y hne e he hY, ?_⟩
  set r := #(externalSet D (S.innerDistribution Y))
  have hcover : (univ : Finset X) ⊆ Y.biUnion fun y => {x | (S.relation y x).val ≤ r} := by
    intro x _
    obtain ⟨y, hy, hyr⟩ := hM.exists_mem_le_external D Y hne x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨y, hy, by rw [hM.symm]; exact hyr⟩
  have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  rw [Finset.card_univ] at h1
  have h2 : ((Fintype.card X : ℕ) : ℝ) ≤
      ∑ y ∈ Y, (#{x | (S.relation y x).val ≤ r} : ℝ) := by exact_mod_cast h1
  simp only [card_sphere] at h2
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  exact h2

/-- **Original Theorem 5.14, equality.** If `|X| = |Y| (v_0 + ⋯ + v_r)`, the spheres
of radius `r` around the codewords are disjoint, so the minimum distance exceeds
`2r` and `Y` is a perfect code of order `r`. -/
theorem minDistGt_of_covering_eq (D : S.CanonicalSpectralData) (Y : Finset X)
    (hne : Y.Nonempty)
    (heq : (Y.card : ℝ) * ∑ k ∈ CanonicalSpectralData.ball (n := n)
      #(externalSet D (S.innerDistribution Y)), (S.valency k : ℝ) = Fintype.card X) :
    CanonicalSpectralData.MinDistGt (S := S) Y
      (2 * #(externalSet D (S.innerDistribution Y))) := by
  classical
  set r := #(externalSet D (S.innerDistribution Y))
  set cnt : X → ℕ := fun x => #{y ∈ Y | (S.relation y x).val ≤ r}
  have hcnt_pos (x : X) : 1 ≤ cnt x := by
    obtain ⟨y, hy, hyr⟩ := hM.exists_mem_le_external D Y hne x
    apply Finset.card_pos.mpr
    exact ⟨y, by simp only [Finset.mem_filter]; exact ⟨hy, by rw [hM.symm]; exact hyr⟩⟩
  have hsum : ∑ x, cnt x = Fintype.card X := by
    have : ∑ x, cnt x = ∑ y ∈ Y, #{x | (S.relation y x).val ≤ r} := by
      simp only [cnt, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [this]
    have h : (∑ y ∈ Y, (#{x | (S.relation y x).val ≤ r} : ℝ)) = Fintype.card X := by
      simp only [card_sphere, Finset.sum_const, nsmul_eq_mul]
      exact heq
    exact_mod_cast h
  have hone (x : X) : cnt x = 1 := by
    have hle : ∀ x ∈ (univ : Finset X), 1 ≤ cnt x := fun x _ => hcnt_pos x
    have h := (Finset.sum_eq_sum_iff_of_le hle).mp (by rw [hsum]; simp)
    exact (h x (Finset.mem_univ x)).symm
  intro y hy y' hy' hyy
  by_contra hle
  push Not at hle
  set a := (S.relation y y').val
  obtain ⟨z, hz1, hz2⟩ := hM.exists_between y y' (min r a) (min_le_right _ _)
  have h2 : 2 ≤ cnt z := by
    have hsub : ({y, y'} : Finset X) ⊆ {w ∈ Y | (S.relation w z).val ≤ r} := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter]
      rcases hw with rfl | rfl
      · exact ⟨hy, by omega⟩
      · refine ⟨hy', ?_⟩
        rw [hM.symm]
        omega
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hyy] at this
    exact this
  rw [hone z] at h2
  omega

/-- **Original Theorem 5.14, equality on the left.** If a code with minimum
distance greater than `2e` attains `|Y| (v_0 + ⋯ + v_e) = |X|`, then its external
distance is `r = e`, so the right-hand bound is attained as well. -/
theorem covering_eq_of_packing_eq (D : S.CanonicalSpectralData) (Y : Finset X)
    (hne : Y.Nonempty) (e : ℕ) (he : 2 * e ≤ n)
    (hY : CanonicalSpectralData.MinDistGt (S := S) Y (2 * e))
    (heq : (Y.card : ℝ) * ∑ k ∈ CanonicalSpectralData.ball (n := n) e,
      (S.valency k : ℝ) = Fintype.card X) :
    #(externalSet D (S.innerDistribution Y)) = e ∧
      (Y.card : ℝ) * ∑ k ∈ CanonicalSpectralData.ball (n := n)
        #(externalSet D (S.innerDistribution Y)), (S.valency k : ℝ) = Fintype.card X := by
  obtain ⟨-, -, hr⟩ := hM.lloyd_perfect D Y hne e he hY heq
  have hr' : #(externalSet D (S.innerDistribution Y)) = e := hr
  exact ⟨hr', by rw [hr']; exact heq⟩

/-- **Original Theorem 5.15(i), coefficient form.** Let `Y` have minimum distance at
least `d`, and let `β` be supported on `0, …, r` with `Σ_k β_k B(x, k) = 1` for every
`x` (by Theorem 5.9 with `m = 0`, the components of the minimal polynomial are such
a `β`, with `r` the external distance). Then `β_k = 1` whenever `k + r < d`, that is,
`β_0 = ⋯ = β_{d-1-r} = 1`. -/
theorem coeff_eq_one (Y : Finset X) (hne : Y.Nonempty) (d : ℕ)
    (hd : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → d ≤ (S.relation y y').val) (r : ℕ)
    (β : Fin (n + 1) → ℝ) (hβ : ∀ k : Fin (n + 1), r < k.val → β k = 0)
    (hrel : ∀ x, ∑ k, β k * S.outerDistribution Y x k = 1)
    (k : Fin (n + 1)) (hk : k.val + r < d) : β k = 1 := by
  classical
  obtain ⟨y0, hy0⟩ := hne
  -- a point at distance `n` from `y0`, then one at distance `k` on a geodesic
  have hcard := S.valency_count (Fin.last n) y0
  obtain ⟨z, hz⟩ : ∃ z, S.relation y0 z = Fin.last n := by
    have hpos := S.valency_pos (Fin.last n)
    rw [← hcard] at hpos
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    exact ⟨z, (Finset.mem_filter.mp hz).2⟩
  obtain ⟨x, hx, -⟩ := hM.exists_between y0 z k.val (by rw [hz]; simp; omega)
  have hxy : (S.relation x y0).val = k.val := by rw [hM.symm x y0]; exact hx
  have hterm : ∀ i : Fin (n + 1),
      β i * S.outerDistribution Y x i = if i = k then β k else 0 := by
    intro i
    by_cases hi : r < i.val
    · rw [hβ i hi, zero_mul]
      split_ifs with h
      · subst h; rw [hβ i hi]
      · rfl
    · rw [outerDistribution_eq_card]
      by_cases hik : i = k
      · subst hik
        have hset : ({y ∈ Y | S.relation x y = i} : Finset X) = {y0} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hy, hyi⟩
            by_contra hne
            have h1 := hd y0 hy0 y hy (Ne.symm hne)
            have t := hM.triangle y0 x y
            rw [hx, hyi] at t
            omega
          · rintro rfl
            exact ⟨hy0, Fin.ext hxy⟩
        simp [hset]
      · have : #{y ∈ Y | S.relation x y = i} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y hy hyi
          by_cases hyy : y = y0
          · subst hyy
            exact hik (Fin.ext (by rw [← hyi, hxy]))
          · have h1 := hd y0 hy0 y hy (Ne.symm hyy)
            have t := hM.triangle y0 x y
            rw [hx, hyi] at t
            omega
        simp [this, hik]
  have h := hrel x
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_eq'] at h
  simpa using h

/-- **Original Theorem 5.15(i).** In a metric scheme, for a code of minimum distance
at least `d` and external distance `r`, there is a vector `β` with `β_r ≠ 0`,
`β_k = 0` for `k > r` and `Σ_k β_k B(x, k) = 1` for all `x` (the minimal
polynomial), and every such vector has `β_k = 1` for `k ≤ d - 1 - r`. -/
theorem minimalPolynomial_coeff (D : S.CanonicalSpectralData) (Y : Finset X)
    (hne : Y.Nonempty) (d : ℕ)
    (hd : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → d ≤ (S.relation y y').val)
    (hr : #(externalSet D (S.innerDistribution Y)) ≤ n) :
    ∃ β : Fin (n + 1) → ℝ,
      (∀ k : Fin (n + 1), #(externalSet D (S.innerDistribution Y)) < k.val → β k = 0) ∧
      β ⟨#(externalSet D (S.innerDistribution Y)), by omega⟩ ≠ 0 ∧
      (∀ x, ∑ k, β k * S.outerDistribution Y x k = 1) ∧
      ∀ k : Fin (n + 1), k.val + #(externalSet D (S.innerDistribution Y)) < d →
        β k = 1 := by
  obtain ⟨pres⟩ := hM.nonempty_pPolynomial D
  obtain ⟨β, hβ, hβr, hrel⟩ := D.exists_outer_relation pres Y hne 0 (by omega)
  simp only [zero_add, ↓reduceIte] at hβ hβr hrel
  have hrel' : ∀ x, ∑ k, β k * S.outerDistribution Y x k = 1 :=
    fun x => hrel Y hne rfl x
  exact ⟨β, hβ, hβr, hrel', fun k hk =>
    hM.coeff_eq_one Y hne d hd _ β hβ hrel' k hk⟩

end IsMetric
end
end Delsarte.AssociationScheme
