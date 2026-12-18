module
public import Delsarte.Hamming.LPBound
public import Delsarte.AssociationScheme.Subsets

@[expose] public section

/-!
# The Hamming (sphere-packing) bound from the clique–coclique bound

Original Theorem 3.9 applied to `H(n, q)`: a code of minimum distance `2e + 1` is
an `M`-clique for `M = {0, 2e+1, …, n}`, and a Hamming ball of radius `e` is an
`M'`-clique for `M' = {0, 1, …, 2e}` by the triangle inequality. Since `M ∩ M' = {0}`,
`|C| · |B_e| ≤ q^n`, and the valency formula `v_i = (n choose i)(q-1)^i` evaluates
`|B_e|`. This is the closed-form Hamming bound of original Section 4.3/5.3.
-/

namespace Delsarte.Hamming
open Finset

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] [Nontrivial F]

/-- The size of a Hamming ball of radius `e`, as a sum of valencies. -/
theorem card_ball (x : ι → F) (e : ℕ) :
    ((scheme (ι := ι) (F := F)).crown
        (univ.filter fun i : Fin (Fintype.card ι + 1) => i.val ≤ e) x).card =
      ∑ i ∈ range (e + 1), (Fintype.card ι).choose i * (Fintype.card F - 1) ^ i := by
  rw [AssociationScheme.card_crown]
  simp_rw [valency_eq]
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range
    (fun i => if i ≤ e then (Fintype.card ι).choose i * (Fintype.card F - 1) ^ i else 0)]
  rw [← Finset.sum_filter]
  apply Finset.sum_subset_zero_on_sdiff
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, not_and, not_le] at hi
    have : Fintype.card ι < i := by
      by_contra h
      exact absurd (hi.2 (by omega)) (by omega)
    simp [Nat.choose_eq_zero_of_lt this]
  · intro i _
    rfl

/-- **The Hamming bound.** A `q`-ary code of length `n` and minimum distance at
least `2e + 1` satisfies `|C| · ∑_{i ≤ e} (n choose i)(q-1)^i ≤ q^n`. -/
theorem hamming_bound (C : Finset (ι → F)) (e : ℕ) (hC : MinDistGE C (2 * e + 1)) :
    C.card * ∑ i ∈ range (e + 1), (Fintype.card ι).choose i * (Fintype.card F - 1) ^ i ≤
      Fintype.card F ^ Fintype.card ι := by
  have := (inferInstance : Nonempty F)
  let x₀ : ι → F := fun _ => Classical.arbitrary F
  let M : Finset (Fin (Fintype.card ι + 1)) :=
    univ.filter fun i => i = 0 ∨ 2 * e + 1 ≤ i.val
  let M' : Finset (Fin (Fintype.card ι + 1)) := univ.filter fun i => i.val ≤ 2 * e
  have hY : (scheme (ι := ι) (F := F)).IsClique C M := by
    intro x hx y hy
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, scheme_relation]
    by_cases hxy : x = y
    · left
      subst hxy
      exact Fin.ext (by simp)
    · right
      exact hC x hx y hy hxy
  have hZ : (scheme (ι := ι) (F := F)).IsClique
      ((scheme (ι := ι) (F := F)).crown (univ.filter fun i => i.val ≤ e) x₀) M' := by
    intro x hx y hy
    simp only [AssociationScheme.crown, Finset.mem_filter, Finset.mem_univ, true_and,
      scheme_relation, distIndex_val] at hx hy
    simp only [M', Finset.mem_filter, Finset.mem_univ, true_and, scheme_relation,
      distIndex_val]
    have h1 := hammingDist_triangle x x₀ y
    rw [hammingDist_comm x x₀] at h1
    omega
  have hMM : ∀ i, i ∈ M → i ∈ M' → i = 0 := by
    intro i hi hi'
    simp only [M, M', Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    omega
  have h := AssociationScheme.clique_coclique_bound _ scheme_isSymmetric C _ M M' hY hZ hMM
  rwa [card_ball, Fintype.card_fun] at h

end Delsarte.Hamming
