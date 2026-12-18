module
public import Delsarte.Johnson.Scheme
public import Delsarte.AssociationScheme.Orthogonality
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Eigenmatrices of the Johnson scheme (original Lemma 4.5 and Theorem 4.6)

For `0 ≤ r ≤ n` let `C_r` be the matrix whose `(x, y)` entry is the number of
`r`-subsets of `x ∩ y` (`incl`), so `C_r = Σ_k (k choose r) D_{n-k}` (4.22).
Lemma 4.5 multiplies these matrices:
`C_r C_s = Σ_{t ≤ min(r,s)} (n-t choose r-t)(n-t choose s-t)(v-r-s choose v-n-t) C_t`.
The proof counts triples `(ξ, η, z)` with `ξ ⊆ x`, `η ⊆ y` and `ξ ∪ η ⊆ z`. The
number of `n`-sets `z ⊇ ξ ∪ η` is `(v - |ξ ∪ η| choose v - n)`. Vandermonde's
identity expands it in the numbers `(|ξ ∩ η| choose t)`, and these sum to
`(|x ∩ y| choose t)` times the stated coefficient.

The eigenvalue `λ_r(j)` of `C_r` on the `j`th primitive idempotent is then a
character of the multiplication rule (4.24). If `i` is the least index with
`λ_i(j) ≠ 0`, multiplying by `C_i` gives
`λ_r(j) = (n-i choose r-i)(v-r-i choose n-r)` (4.29). Different idempotents give
different `i`, so the idempotents can be numbered by `i`, with `0` for the
principal one. Binomial inversion of (4.22) turns the eigenvalues of the `C_r`
into those of the adjacency matrices, which are the Eberlein numbers (4.33):
`P_k(i) = E_k(i)` (Theorem 4.6).
-/

namespace Delsarte.Johnson

open Finset

section Counting

variable {α : Type*} [Fintype α] [DecidableEq α]


/-- The `n`-subsets containing `w` correspond, by complement, to the
`(v - n)`-subsets of the complement of `w`: there are `(v - |w| choose v - n)`. -/
theorem card_superset_filter (w : Finset α) (n : ℕ) (hn : n ≤ Fintype.card α) :
    #((powersetCard n (univ : Finset α)).filter (w ⊆ ·)) =
      (Fintype.card α - #w).choose (Fintype.card α - n) := by
  rw [← card_compl, ← card_powersetCard]
  refine card_bij' (fun z _ => zᶜ) (fun t _ => tᶜ) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_powersetCard] at hz ⊢
    refine ⟨compl_subset_compl.mpr hz.2, ?_⟩
    rw [card_compl, hz.1.2]
  · intro t ht
    simp only [mem_filter, mem_powersetCard] at ht ⊢
    refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_compl, ht.2]; omega
    · simpa using compl_subset_compl.mpr ht.1
  · intro z _; simp
  · intro t _; simp

omit [Fintype α] in
/-- The `r`-subsets `ξ` with `τ ⊆ ξ ⊆ x` number `(|x| - |τ| choose r - |τ|)`. -/
theorem card_between_filter (τ x : Finset α) (hτ : τ ⊆ x) (r : ℕ) :
    #((powersetCard r x).filter (τ ⊆ ·)) =
      if #τ ≤ r then (#x - #τ).choose (r - #τ) else 0 := by
  split_ifs with h
  · rw [← card_sdiff_of_subset hτ, ← card_powersetCard]
    refine card_bij' (fun ξ _ => ξ \ τ) (fun ρ _ => ρ ∪ τ) ?_ ?_ ?_ ?_
    · intro ξ hξ
      simp only [mem_filter, mem_powersetCard] at hξ ⊢
      refine ⟨sdiff_subset_sdiff hξ.1.1 le_rfl, ?_⟩
      rw [card_sdiff_of_subset hξ.2, hξ.1.2]
    · intro ρ hρ
      simp only [mem_filter, mem_powersetCard] at hρ ⊢
      refine ⟨⟨union_subset (hρ.1.trans sdiff_subset) hτ, ?_⟩, subset_union_right⟩
      have hd : Disjoint ρ τ := disjoint_of_subset_left hρ.1 sdiff_disjoint
      rw [card_union_of_disjoint hd, hρ.2]; omega
    · intro ξ hξ
      simp only [mem_filter] at hξ
      simp [sdiff_union_of_subset hξ.2]
    · intro ρ hρ
      simp only [mem_powersetCard] at hρ
      have hd : Disjoint ρ τ := disjoint_of_subset_left hρ.1 sdiff_disjoint
      simp [hd.sdiff_eq_left]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro ξ hξ hsub
    have := card_le_card hsub
    rw [(mem_powersetCard.mp hξ).2] at this
    omega

omit [Fintype α] in
/-- `(|x ∩ z| choose r)` counts the `r`-subsets of `x` contained in `z`. -/
theorem choose_card_inter_eq (x z : Finset α) (r : ℕ) :
    (#(x ∩ z)).choose r = #((powersetCard r x).filter (· ⊆ z)) := by
  rw [← card_powersetCard]
  congr 1
  ext ξ
  simp [mem_powersetCard, subset_inter_iff, and_assoc, and_comm]


/-- Double counting: the sum over `n`-sets `z` of `(|x ∩ z| choose r)(|z ∩ y| choose s)`
counts pairs `ξ ⊆ x`, `η ⊆ y` with the `n`-sets containing `ξ ∪ η`. -/
theorem sum_choose_mul_choose_eq (x y : Finset α) (n r s : ℕ) :
    ∑ z ∈ powersetCard n (univ : Finset α), (#(x ∩ z)).choose r * (#(z ∩ y)).choose s =
      ∑ ξ ∈ powersetCard r x, ∑ η ∈ powersetCard s y,
        #((powersetCard n (univ : Finset α)).filter (ξ ∪ η ⊆ ·)) := by
  simp only [choose_card_inter_eq, inter_comm _ y, card_filter, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun η _ => sum_congr rfl fun z _ => ?_
  by_cases h1 : ξ ⊆ z <;> by_cases h2 : η ⊆ z <;> simp [h1, h2, union_subset_iff]

/-- Vandermonde's identity as a sum over `t ≤ k`. -/
theorem add_choose_eq_sum_range (m j k : ℕ) :
    (m + j).choose k = ∑ t ∈ range (k + 1), m.choose (k - t) * j.choose t := by
  rw [Nat.add_choose_eq, ← Finset.Nat.sum_antidiagonal_swap]
  simpa [mul_comm] using Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => j.choose a * m.choose b) k

omit [Fintype α] in
/-- Summing `(|ξ ∩ η| choose t)` over the `r`-subsets `ξ` of `x` and the `s`-subsets `η`
of `y` gives `(|x ∩ y| choose t)` times `(n-t choose r-t)(n-t choose s-t)`. -/
theorem sum_choose_inter (x y : Finset α) (n r s t : ℕ) (hx : #x = n) (hy : #y = n) :
    ∑ ξ ∈ powersetCard r x, ∑ η ∈ powersetCard s y, (#(ξ ∩ η)).choose t =
      (#(x ∩ y)).choose t * ((if t ≤ r then (n - t).choose (r - t) else 0) *
        (if t ≤ s then (n - t).choose (s - t) else 0)) := by
  have h1 : ∀ ξ ∈ powersetCard r x, ∀ η ∈ powersetCard s y, (#(ξ ∩ η)).choose t =
      ∑ τ ∈ powersetCard t (x ∩ y), (if τ ⊆ ξ then 1 else 0) * (if τ ⊆ η then 1 else 0) := by
    intro ξ hξ η hη
    rw [mem_powersetCard] at hξ hη
    rw [← card_powersetCard]
    rw [sum_congr rfl (fun τ _ => by rw [ite_zero_mul_ite_zero, mul_one]), sum_boole,
      Nat.cast_id]
    congr 1
    ext τ
    simp only [mem_powersetCard, mem_filter, subset_inter_iff]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨⟨a.trans hξ.1, b.trans hη.1⟩, c⟩, a, b⟩
    · rintro ⟨⟨-, c⟩, a, b⟩; exact ⟨⟨a, b⟩, c⟩
  rw [sum_congr rfl fun ξ hξ => sum_congr rfl fun η hη => h1 ξ hξ η hη]
  simp only [← sum_comm (s := powersetCard t (x ∩ y)) (t := powersetCard s y)]
  rw [sum_comm]
  simp only [← mul_sum, ← sum_mul]
  rw [← card_powersetCard t (x ∩ y), card_eq_sum_ones, sum_mul]
  refine sum_congr rfl fun τ hτ => ?_
  rw [mem_powersetCard, subset_inter_iff] at hτ
  have ha := card_between_filter τ x hτ.1.1 r
  have hb := card_between_filter τ y hτ.1.2 s
  rw [card_filter] at ha hb
  rw [ha, hb, hτ.2, hx, hy, one_mul]


/-- **The counting identity behind Lemma 4.5.** For `n`-subsets `x, y` of a `v`-set,
`2n ≤ v` and `r, s ≤ n`, the sum over `n`-sets `z` of `(|x ∩ z| choose r)(|z ∩ y| choose s)`
is `Σ_{t ≤ min(r,s)} (n-t choose r-t)(n-t choose s-t)(v-r-s choose v-n-t)(|x ∩ y| choose t)`. -/
theorem sum_choose_mul_choose (x y : Finset α) (n r s : ℕ) (hx : #x = n) (hy : #y = n)
    (hv : 2 * n ≤ Fintype.card α) (hr : r ≤ n) (hs : s ≤ n) :
    ∑ z ∈ powersetCard n (univ : Finset α), (#(x ∩ z)).choose r * (#(z ∩ y)).choose s =
      ∑ t ∈ range (min r s + 1), (n - t).choose (r - t) * (n - t).choose (s - t) *
        (Fintype.card α - r - s).choose (Fintype.card α - n - t) * (#(x ∩ y)).choose t := by
  set v := Fintype.card α
  rw [sum_choose_mul_choose_eq]
  have h3 : ∀ ξ ∈ powersetCard r x, ∀ η ∈ powersetCard s y,
      #((powersetCard n (univ : Finset α)).filter (ξ ∪ η ⊆ ·)) =
        ∑ t ∈ range (v - n + 1), (v - r - s).choose (v - n - t) * (#(ξ ∩ η)).choose t := by
    intro ξ hξ η hη
    rw [mem_powersetCard] at hξ hη
    rw [card_superset_filter _ n (by omega), ← add_choose_eq_sum_range]
    congr 1
    have := card_union_add_card_inter ξ η
    omega
  rw [sum_congr rfl fun ξ hξ => sum_congr rfl fun η hη => h3 ξ hξ η hη]
  rw [sum_congr rfl fun ξ _ => sum_comm, sum_comm]
  simp only [← mul_sum, sum_choose_inter x y n r s _ hx hy]
  rw [← sum_subset (s₁ := range (min r s + 1)) (fun t ht => ?_) (fun t _ ht => ?_)]
  · refine sum_congr rfl fun t ht => ?_
    simp only [mem_range] at ht
    simp only [show t ≤ r by omega, show t ≤ s by omega, ↓reduceIte]
    ring
  · simp only [mem_range] at ht ⊢; omega
  · simp only [mem_range, not_lt] at ht
    rcases le_total r s with h | h
    · simp [show ¬ t ≤ r by omega]
    · simp [show ¬ t ≤ s by omega]


end Counting

section Binomial


/-- Binomial inversion: for `u ≤ n`, `Σ_r (-1)^(r-m) (r choose m)(u choose r) = δ_{um}`. -/
theorem sum_alternating_choose_mul_choose (n m u : ℕ) (hu : u ≤ n) :
    ∑ r ∈ range (n + 1), (-1 : ℝ) ^ (r - m) * (r.choose m : ℝ) * (u.choose r : ℝ) =
      if u = m then 1 else 0 := by
  have hcut : ∑ r ∈ range (n + 1), (-1 : ℝ) ^ (r - m) * (r.choose m : ℝ) * (u.choose r : ℝ) =
      ∑ r ∈ range (u + 1), (-1 : ℝ) ^ (r - m) * (r.choose m : ℝ) * (u.choose r : ℝ) := by
    symm
    refine sum_subset (fun r hr => by simp only [mem_range] at hr ⊢; omega) fun r _ hr => ?_
    simp only [mem_range, not_lt] at hr
    rw [Nat.choose_eq_zero_of_lt (n := u) (k := r) (by omega)]; simp
  rw [hcut]
  by_cases hmu : m ≤ u
  · have hterm : ∀ r ∈ range (u + 1), (-1 : ℝ) ^ (r - m) * (r.choose m : ℝ) * (u.choose r : ℝ) =
        (u.choose m : ℝ) * (if m ≤ r then (-1 : ℝ) ^ (r - m) * ((u - m).choose (r - m) : ℝ)
          else 0) := by
      intro r hr
      simp only [mem_range] at hr
      split_ifs with h
      · have := Nat.choose_mul (n := u) (k := r) (s := m) h
        rw [mul_assoc, ← Nat.cast_mul, mul_comm (r.choose m), this, Nat.cast_mul]; ring
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [sum_congr rfl hterm, ← mul_sum, ← sum_filter]
    have hre : ∑ r ∈ (range (u + 1)).filter (m ≤ ·), (-1 : ℝ) ^ (r - m) *
        ((u - m).choose (r - m) : ℝ) =
        ∑ q ∈ range (u - m + 1), (-1 : ℝ) ^ q * ((u - m).choose q : ℝ) := by
      refine sum_bij' (fun r _ => r - m) (fun q _ => q + m) ?_ ?_ ?_ ?_ ?_
      · intro r hr; simp only [mem_filter, mem_range] at hr ⊢; omega
      · intro q hq; simp only [mem_filter, mem_range] at hq ⊢; omega
      · intro r hr; simp only [mem_filter, mem_range] at hr; omega
      · intro q _; simp
      · intro r _; rfl
    rw [hre]
    have := Int.alternating_sum_range_choose (n := u - m)
    have h' : ∑ q ∈ range (u - m + 1), (-1 : ℝ) ^ q * ((u - m).choose q : ℝ) =
        ((if u - m = 0 then 1 else 0 : ℤ) : ℝ) := by
      rw [← this]; push_cast; rfl
    rw [h']
    by_cases he : u = m
    · subst he; simp
    · simp [show u - m ≠ 0 by omega, he]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    refine sum_eq_zero fun r hr => ?_
    simp only [mem_range] at hr
    rw [Nat.choose_eq_zero_of_lt (by omega : r < m)]; simp


/-- The eigenvalue `ρ_{r,i} = (n-i choose r-i)(v-r-i choose n-r)` of `C_r` on the `i`th
idempotent of `J(n, v)` (4.29), zero for `r < i`. -/
noncomputable def rho (n v r i : ℕ) : ℝ :=
  if i ≤ r then ((n - i).choose (r - i) : ℝ) * ((v - r - i).choose (n - r) : ℝ) else 0

/-- The structure constant `(n-t choose r-t)(n-t choose s-t)(v-r-s choose v-n-t)` of
Lemma 4.5. -/
noncomputable def coeff (n v r s t : ℕ) : ℝ :=
  ((n - t).choose (r - t) : ℝ) * ((n - t).choose (s - t) : ℝ) * ((v - r - s).choose (v - n - t) : ℝ)

/-- **Characters of the multiplication rule (4.24).** A function `λ` on `0, …, n` with
`λ_r λ_s = Σ_t c_{rst} λ_t` and `λ_n ≠ 0` is `r ↦ ρ_{r,i}` for some `i ≤ n`: the least
index where `λ` does not vanish. -/
theorem eq_rho_of_mul (n v : ℕ) (hv : 2 * n ≤ v) (lam : ℕ → ℝ)
    (hmul : ∀ r s, r ≤ n → s ≤ n →
      lam r * lam s = ∑ t ∈ range (min r s + 1), coeff n v r s t * lam t)
    (hn : lam n ≠ 0) : ∃ i ≤ n, ∀ r ≤ n, lam r = rho n v r i := by
  classical
  have hex : ∃ i, lam i ≠ 0 := ⟨n, hn⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hn, fun r hr => ?_⟩
  set i := Nat.find hex with hi
  have hlami : lam i ≠ 0 := Nat.find_spec hex
  have hin : i ≤ n := Nat.find_min' hex hn
  have hlow : ∀ t < i, lam t = 0 := fun t ht => by
    by_contra h; exact Nat.find_min hex ht h
  unfold rho
  split_ifs with hir
  · have h := hmul r i hr hin
    rw [min_eq_right hir, sum_range_succ, sum_eq_zero (fun t ht => by
      rw [hlow t (mem_range.mp ht), mul_zero])] at h
    rw [zero_add] at h
    have h2 := mul_right_cancel₀ hlami h
    rw [h2, coeff, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
    congr 2
    rw [show v - n - i = (v - r - i) - (n - r) by omega, Nat.choose_symm (by omega)]
  · exact hlow r (by omega)

/-- The **Eberlein number** `E_k(u) = Σ_{j ≤ k} (-1)^(k-j) (n-j choose k-j)(n-u choose j)(v-n+j-u choose j)`
(4.33). -/
noncomputable def eberlein (n v k u : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), (-1 : ℝ) ^ (k - j) * ((n - j).choose (k - j) : ℝ) *
    ((n - u).choose j : ℝ) * ((v - n + j - u).choose j : ℝ)

/-- Binomial inversion of the eigenvalues `ρ_{r,i}` gives the Eberlein numbers:
`Σ_r (-1)^(r-(n-k)) (r choose n-k) ρ_{r,i} = E_k(i)`. -/
theorem sum_alternating_rho (n v k i : ℕ) (hv : 2 * n ≤ v) (hk : k ≤ n) (hi : i ≤ n) :
    ∑ r ∈ range (n + 1), (-1 : ℝ) ^ (r - (n - k)) * (r.choose (n - k) : ℝ) * rho n v r i =
      eberlein n v k i := by
  rw [← sum_range_reflect, eberlein]
  symm
  rw [← sum_subset (s₁ := range (k + 1)) (s₂ := range (n + 1))
    (fun j hj => by simp only [mem_range] at hj ⊢; omega)]
  · refine sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hj
    rw [show n + 1 - 1 - j = n - j by omega, rho]
    split_ifs with h
    · rw [show n - j - (n - k) = k - j by omega,
        show (n - j).choose (n - k) = (n - j).choose (k - j) by
          rw [show n - k = (n - j) - (k - j) by omega, Nat.choose_symm (by omega)],
        show (n - i).choose (n - j - i) = (n - i).choose j by
          rw [show n - j - i = (n - i) - j by omega, Nat.choose_symm (by omega)],
        show v - (n - j) - i = v - n + j - i by omega, show n - (n - j) = j by omega]
      ring
    · rw [Nat.choose_eq_zero_of_lt (n := n - i) (k := j) (by omega)]; simp
  · intro j hj hjk
    simp only [mem_range, not_lt] at hj hjk
    rw [show n + 1 - 1 - j = n - j by omega,
      Nat.choose_eq_zero_of_lt (n := n - j) (k := n - k) (by omega)]
    simp


end Binomial

section Scheme

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

variable (α n) in
/-- The matrix `C_r` of `J(n, v)` (4.22): its `(x, y)` entry is the number
`(|x ∩ y| choose r)` of `r`-subsets of `x ∩ y`. -/
noncomputable def incl (r : ℕ) : Matrix (Point α n) (Point α n) ℝ :=
  Matrix.of fun x y => ((#(x.1 ∩ y.1)).choose r : ℝ)

/-- **Original (4.22).** `C_r = Σ_i (n - i choose r) D_i`. -/
theorem incl_eq_sum_adjacency (hn : 2 * n ≤ Fintype.card α) (r : ℕ) :
    incl α n r = ∑ i : Fin (n + 1), ((n - (i : ℕ)).choose r : ℝ) •
      (scheme α n hn).adjacency ℝ i := by
  ext x y
  simp only [incl, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    AssociationScheme.adjacency, scheme_relation, smul_eq_mul]
  have := card_inter_le x y
  rw [Finset.sum_eq_single (relIndex x y)]
  · simp only [↓reduceIte, mul_one, relIndex]
    congr 2
    omega
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- `C_n` is the identity matrix. -/
theorem incl_self : incl α n n = 1 := by
  ext x y
  simp only [incl, Matrix.of_apply, Matrix.one_apply]
  have hle := card_inter_le x y
  split_ifs with h
  · subst h; simp [x.2]
  · have hlt : #(x.1 ∩ y.1) < n := by
      refine lt_of_le_of_ne hle fun heq => h ?_
      have hx : x.1 ∩ y.1 = x.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [heq, x.2])
      have hy : x.1 ∩ y.1 = y.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [heq, y.2])
      exact Subtype.ext (hx.symm.trans hy)
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]

/-- `C_0` is the all-one matrix. -/
theorem incl_zero : incl α n 0 = Matrix.of fun _ _ => 1 := by
  ext x y
  simp [incl]

/-- **Original Lemma 4.5.** For `2n ≤ v` and `r, s ≤ n`,
`C_r C_s = Σ_{t ≤ min(r,s)} (n-t choose r-t)(n-t choose s-t)(v-r-s choose v-n-t) C_t`. -/
theorem incl_mul (hn : 2 * n ≤ Fintype.card α) (r s : ℕ) (hr : r ≤ n) (hs : s ≤ n) :
    incl α n r * incl α n s =
      ∑ t ∈ range (min r s + 1), coeff n (Fintype.card α) r s t • incl α n t := by
  ext x y
  simp only [incl, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hsub := Finset.sum_subtype (powersetCard n (univ : Finset α))
    (p := fun z : Finset α => #z = n) (F := (inferInstance : Fintype (Point α n))) (fun z => by simp [mem_powersetCard])
    (fun z => ((#(x.1 ∩ z)).choose r : ℝ) * ((#(z ∩ y.1)).choose s : ℝ))
  rw [← hsub]
  have h := sum_choose_mul_choose x.1 y.1 n r s x.2 y.2 hn hr hs
  have h' := congrArg (fun m : ℕ => (m : ℝ)) h
  push_cast at h'
  rw [h']
  refine sum_congr rfl fun t _ => ?_
  rw [coeff]

variable (hn : 2 * n ≤ Fintype.card α) (D : (scheme α n hn).CanonicalSpectralData)

/-- The eigenvalue `λ_r(j) = Σ_i (n - i choose r) P_i(j)` of `C_r` on the `j`th
primitive idempotent. -/
noncomputable def inclEigenvalue (r : ℕ) (j : Fin (n + 1)) : ℝ :=
  ∑ i : Fin (n + 1), ((n - (i : ℕ)).choose r : ℝ) * D.P j i

theorem incl_expansion (r : ℕ) :
    incl α n r = ∑ j, inclEigenvalue hn D r j • D.projection j := by
  rw [incl_eq_sum_adjacency hn]
  simp only [← D.P_expansion, Finset.smul_sum, smul_smul, inclEigenvalue, Finset.sum_smul]
  exact Finset.sum_comm

theorem sum_smul_projection_mul' (a b : Fin (n + 1) → ℝ) :
    (∑ j, a j • D.projection j) * (∑ l, b l • D.projection l) =
      ∑ j, (a j * b j) • D.projection j := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single j]
  · rw [Matrix.smul_mul, Matrix.mul_smul, D.idempotent, smul_smul]
  · intro l _ hl
    rw [Matrix.smul_mul, Matrix.mul_smul, D.orthogonal j l (Ne.symm hl), smul_zero, smul_zero]
  · simp

/-- The eigenvalues `λ_r(j)` obey the multiplication rule of Lemma 4.5. -/
theorem inclEigenvalue_mul (j : Fin (n + 1)) (r s : ℕ) (hr : r ≤ n) (hs : s ≤ n) :
    inclEigenvalue hn D r j * inclEigenvalue hn D s j =
      ∑ t ∈ range (min r s + 1), coeff n (Fintype.card α) r s t * inclEigenvalue hn D t j := by
  have h := incl_mul hn r s hr hs
  rw [incl_expansion hn D, incl_expansion hn D, sum_smul_projection_mul'] at h
  simp only [incl_expansion hn D, Finset.smul_sum, smul_smul] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_smul] at h
  exact congrFun (D.projection_coefficients_eq _ _ h) j

/-- `λ_n(j) = 1`, since `C_n` is the identity. -/
theorem inclEigenvalue_self (j : Fin (n + 1)) : inclEigenvalue hn D n j = 1 := by
  have h : ∑ j, inclEigenvalue hn D n j • D.projection j = ∑ j, (1 : ℝ) • D.projection j := by
    rw [← incl_expansion, incl_self]
    simp [D.complete]
  exact congrFun (D.projection_coefficients_eq _ _ h) j

/-- `λ_0(0) = |X| ≠ 0`, since `C_0` is the all-one matrix. -/
theorem inclEigenvalue_zero_zero : inclEigenvalue hn D 0 0 ≠ 0 := by
  have h : ∑ j, inclEigenvalue hn D 0 j • D.projection j =
      ∑ j, (if j = 0 then (Fintype.card (Point α n) : ℝ) else 0) • D.projection j := by
    rw [← incl_expansion, incl_zero, ← D.principal]
    simp
  have h0 := congrFun (D.projection_coefficients_eq _ _ h) 0
  simp only [↓reduceIte] at h0
  rw [h0]
  exact AssociationScheme.card_ne_zero_real (scheme α n hn)

/-- Binomial inversion of (4.22): `P_k(j) = Σ_r (-1)^(r-(n-k)) (r choose n-k) λ_r(j)`. -/
theorem P_eq_sum_inclEigenvalue (j k : Fin (n + 1)) :
    D.P j k = ∑ r ∈ range (n + 1), (-1 : ℝ) ^ (r - (n - k)) * (r.choose (n - k) : ℝ) *
      inclEigenvalue hn D r j := by
  simp only [inclEigenvalue, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hk : ∀ i : Fin (n + 1), ∑ r ∈ range (n + 1), (-1 : ℝ) ^ (r - (n - k)) *
      (r.choose (n - k) : ℝ) * ((n - (i : ℕ)).choose r * D.P j i) =
      (if n - (i : ℕ) = n - k then 1 else 0) * D.P j i := by
    intro i
    rw [← sum_alternating_choose_mul_choose n (n - k) (n - i) (by omega), Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [Finset.sum_congr rfl fun i _ => hk i, Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    rw [ite_eq_right_iff.mpr (fun h => absurd (Fin.ext (by have := i.isLt; have := k.isLt; omega)) hik),
      zero_mul]
  · simp

/-- The numbering of the primitive idempotents of `J(n, v)` by the least nonzero
eigenvalue index: the principal idempotent is `0`, the `i`th idempotent has eigenvalue
`ρ_{r,i}` on `C_r` (4.29), and `P_k(i) = E_k(i)`. -/
theorem exists_numbering :
    ∃ σ : Equiv.Perm (Fin (n + 1)), σ 0 = 0 ∧
      (∀ i : Fin (n + 1), ∀ r ≤ n, inclEigenvalue hn D r (σ i) = rho n (Fintype.card α) r i) ∧
      ∀ i k : Fin (n + 1), D.P (σ i) k = eberlein n (Fintype.card α) k i := by
  classical
  have hchar : ∀ j : Fin (n + 1), ∃ i : Fin (n + 1),
      ∀ r ≤ n, inclEigenvalue hn D r j = rho n (Fintype.card α) r i := by
    intro j
    obtain ⟨i, hi, h⟩ := eq_rho_of_mul n _ hn (fun r => inclEigenvalue hn D r j)
      (fun r s hr hs => inclEigenvalue_mul hn D j r s hr hs)
      (by rw [inclEigenvalue_self]; exact one_ne_zero)
    exact ⟨⟨i, by omega⟩, h⟩
  choose f hf using hchar
  have hP : ∀ j k : Fin (n + 1), D.P j k = eberlein n (Fintype.card α) k (f j) := by
    intro j k
    rw [P_eq_sum_inclEigenvalue hn D, ← sum_alternating_rho n _ k (f j) hn (by omega)
      (by omega)]
    exact Finset.sum_congr rfl fun r hr => by
      rw [hf j r (by simpa [Nat.lt_succ_iff] using hr)]
  have hinj : Function.Injective f := by
    intro j j' h
    have hrow : ∀ k, D.P j k = D.P j' k := fun k => by rw [hP, hP, h]
    have h2 : (D.P * D.Q) j' j = (D.P * D.Q) j j := by
      simp only [Matrix.mul_apply, hrow]
    rw [D.P_mul_Q] at h2
    by_contra hne
    simp [Matrix.smul_apply, Ne.symm hne] at h2
    exact (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') h2.symm
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  have hf0 : f 0 = 0 := by
    have h := hf 0 0 (Nat.zero_le _)
    have hne := inclEigenvalue_zero_zero hn D
    rw [h, rho] at hne
    split_ifs at hne with h0
    · exact Fin.ext (by simp only [Fin.val_zero]; omega)
    · exact absurd rfl hne
  have hσ : ∀ i, f ((Equiv.ofBijective f hbij).symm i) = i := fun i =>
    Equiv.ofBijective_apply_symm_apply f hbij i
  refine ⟨(Equiv.ofBijective f hbij).symm, ?_, fun i r hr => ?_, fun i k => ?_⟩
  · rw [Equiv.symm_apply_eq]; exact hf0.symm
  · rw [hf _ r hr, hσ]
  · rw [hP]
    congr
    exact Equiv.ofBijective_apply_symm_apply f hbij i

/-- **Original Theorem 4.6, first eigenmatrix.** For `2n ≤ v`, the primitive idempotents
of `J(n, v)` can be numbered so that the principal one is `0` and
`P_k(i) = E_k(i)`, the Eberlein number (4.33). -/
theorem exists_P_eq_eberlein :
    ∃ σ : Equiv.Perm (Fin (n + 1)), σ 0 = 0 ∧
      ∀ i k : Fin (n + 1), D.P (σ i) k = eberlein n (Fintype.card α) k i := by
  obtain ⟨σ, h0, -, hP⟩ := exists_numbering hn D
  exact ⟨σ, h0, hP⟩

end Scheme

end Delsarte.Johnson
