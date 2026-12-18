module
public import Delsarte.AssociationScheme.Algebra

@[expose] public section

/-!
# The converse of the Bose–Mesner characterization (original Theorem 2.1)

Let `r : X → X → I` assign to every ordered pair one of `n + 1` relations, so that
the relations partition `X²` (axiom A1: relation `0` is the diagonal) and the
inverse of each relation is again a relation (axiom A2). Original Theorem 2.1 says
that `(X, R)` is an association scheme exactly when the linear span of the
adjacency matrices is a commutative algebra.

The thesis assumes the algebra consists of normal matrices and derives A2 from
that; here A2 is assumed directly, and the remaining content, the passage from an
algebra to the counting axiom A3, is proved in full.
-/

namespace Delsarte
open Finset Matrix
noncomputable section

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] [Zero I]

/-- The real adjacency matrix of the `i`-th class of a relation function. -/
def relAdj (r : X → X → I) (i : I) : Matrix X X ℝ :=
  fun x y => if r x y = i then 1 else 0

omit [Fintype I] [DecidableEq X] [Zero I] in
/-- An entry of a product of adjacency matrices counts intermediate points. -/
theorem relAdj_mul_apply (r : X → X → I) (i j : I) (x y : X) :
    (relAdj r i * relAdj r j) x y =
      ((univ.filter fun z => r x z = i ∧ r z y = j).card : ℝ) := by
  rw [Matrix.mul_apply, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [relAdj]
  by_cases hi : r x z = i <;> by_cases hj : r z y = j <;> simp [hi, hj]

omit [Fintype X] [DecidableEq X] [Zero I] in
/-- A combination of adjacency matrices is constant on each class. -/
theorem sum_smul_relAdj_apply (r : X → X → I) (c : I → ℝ) (x y : X) :
    (∑ k, c k • relAdj r k) x y = c (r x y) := by
  simp [relAdj, Matrix.sum_apply]

omit [DecidableEq X] [Zero I] in
/-- If the span is closed under multiplication, the number of intermediate points
depends only on the class of the pair. -/
theorem count_eq_of_mem_span (r : X → X → I) (i j : I)
    (hmul : relAdj r i * relAdj r j ∈ Submodule.span ℝ (Set.range (relAdj r)))
    {x y x' y' : X} (h : r x y = r x' y') :
    (univ.filter fun z => r x z = i ∧ r z y = j).card =
      (univ.filter fun z => r x' z = i ∧ r z y' = j).card := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmul
  have h1 := relAdj_mul_apply r i j x y
  have h2 := relAdj_mul_apply r i j x' y'
  rw [← hc, sum_smul_relAdj_apply] at h1 h2
  rw [h] at h1
  exact_mod_cast h1.symm.trans h2

/-- **Original Theorem 2.1, converse.** Relations satisfying A1 and A2 whose adjacency
matrices span a commutative algebra form an association scheme. -/
def AssociationScheme.ofAlgebra (r : X → X → I) (hne : ∀ i, ∃ x y, r x y = i)
    (hdiag : ∀ x y, r x y = 0 ↔ x = y) (inv : I → I) (hrev : ∀ x y, r y x = inv (r x y))
    (hmul : ∀ i j, relAdj r i * relAdj r j ∈ Submodule.span ℝ (Set.range (relAdj r)))
    (hcomm : ∀ i j, relAdj r i * relAdj r j = relAdj r j * relAdj r i) :
    AssociationScheme X I where
  relation := r
  nonempty_relation := hne
  diagonal := hdiag
  inverse := inv
  reverse := hrev
  intersection i j k :=
    (univ.filter fun z => r (hne k).choose z = i ∧ r z (hne k).choose_spec.choose = j).card
  intersection_count i j x y :=
    count_eq_of_mem_span r i j (hmul i j) ((hne (r x y)).choose_spec.choose_spec).symm
  intersection_comm i j k := by
    have h1 := relAdj_mul_apply r i j (hne k).choose (hne k).choose_spec.choose
    have h2 := relAdj_mul_apply r j i (hne k).choose (hne k).choose_spec.choose
    rw [hcomm] at h1
    exact_mod_cast h1.symm.trans h2

@[simp] theorem AssociationScheme.ofAlgebra_relation (r : X → X → I) (hne hdiag inv hrev hmul
    hcomm) : (AssociationScheme.ofAlgebra r hne hdiag inv hrev hmul hcomm).relation = r := rfl

/-- The adjacency matrices of a scheme are those of its relation function. -/
theorem AssociationScheme.relAdj_eq (S : AssociationScheme X I) :
    relAdj S.relation = S.adjacency ℝ := rfl

/-- **Original Theorem 2.1.** For relations satisfying A1 and A2, `(X, R)` is an
association scheme if and only if the span of the adjacency matrices is closed under
multiplication and commutative. -/
theorem isScheme_iff_algebra (r : X → X → I) (hne : ∀ i, ∃ x y, r x y = i)
    (hdiag : ∀ x y, r x y = 0 ↔ x = y) (inv : I → I)
    (hrev : ∀ x y, r y x = inv (r x y)) :
    (∃ S : AssociationScheme X I, S.relation = r) ↔
      (∀ i j, relAdj r i * relAdj r j ∈ Submodule.span ℝ (Set.range (relAdj r))) ∧
        (∀ i j, relAdj r i * relAdj r j = relAdj r j * relAdj r i) := by
  constructor
  · rintro ⟨S, rfl⟩
    rw [AssociationScheme.relAdj_eq]
    refine ⟨fun i j => ?_, fun i j => S.adjacency_commute ℝ i j⟩
    rw [S.adjacency_mul ℝ i j]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rintro ⟨hmul, hcomm⟩
    exact ⟨AssociationScheme.ofAlgebra r hne hdiag inv hrev hmul hcomm, rfl⟩

end
end Delsarte
