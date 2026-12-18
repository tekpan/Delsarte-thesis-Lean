module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

/-!
# Commutative association schemes

The axioms are expressed as counts of actual intermediate vertices. In particular,
matrix multiplication identities are proved, not included as structure fields.
-/

namespace Delsarte

open Finset Matrix

/-- A finite commutative association scheme, with an explicitly named diagonal index. -/
structure AssociationScheme (X I : Type*) [Fintype X] [Fintype I]
    [DecidableEq X] [DecidableEq I] [Zero I] where
  /-- The unique relation containing an ordered pair. -/
  relation : X → X → I
  /-- Every index labels a nonempty relation. -/
  nonempty_relation : ∀ i, ∃ x y, relation x y = i
  /-- Relation zero is precisely the diagonal. -/
  diagonal : ∀ x y, relation x y = 0 ↔ x = y
  /-- The index of the inverse relation. -/
  inverse : I → I
  /-- Reversing an ordered pair applies the inverse index. -/
  reverse : ∀ x y, relation y x = inverse (relation x y)
  /-- The intersection numbers are natural numbers, not arbitrary scalar coefficients. -/
  intersection : I → I → I → ℕ
  /-- Actual intermediate vertices have the specified cardinality. -/
  intersection_count : ∀ i j x y,
    (univ.filter fun z => relation x z = i ∧ relation z y = j).card =
      intersection i j (relation x y)
  /-- Delsarte uses commutative schemes even when relations are not symmetric. -/
  intersection_comm : ∀ i j k, intersection i j k = intersection j i k

namespace AssociationScheme

variable {X I : Type*} [Fintype X] [Fintype I]
  [DecidableEq X] [DecidableEq I] [Zero I]
variable (S : AssociationScheme X I)

/-- The adjacency matrix of relation `i`, over an arbitrary semiring. -/
def adjacency (R : Type*) [Semiring R] (i : I) : Matrix X X R :=
  fun x y => if S.relation x y = i then 1 else 0

/-- The partition axiom makes the sum of adjacency matrices the all-one matrix. -/
@[simp] theorem sum_adjacency (R : Type*) [Semiring R] :
    ∑ i, S.adjacency R i = fun _ _ => 1 := by
  ext x y
  simp only [Matrix.sum_apply, adjacency]
  simp

/-- The diagonal relation has adjacency matrix equal to the identity matrix. -/
@[simp] theorem adjacency_zero (R : Type*) [Semiring R] :
    S.adjacency R 0 = 1 := by
  ext x y
  simp [adjacency, S.diagonal, Matrix.one_apply]

/-- The inverse-relation map is an involution. -/
theorem inverse_inverse (i : I) : S.inverse (S.inverse i) = i := by
  obtain ⟨x, y, h⟩ := S.nonempty_relation i
  have h₁ := S.reverse x y
  have h₂ := S.reverse y x
  rw [h] at h₁ h₂
  rw [h₁] at h₂
  exact h₂.symm

/-- Transposition sends an adjacency matrix to its inverse relation. -/
theorem adjacency_transpose (R : Type*) [Semiring R] (i : I) :
    (S.adjacency R i).transpose = S.adjacency R (S.inverse i) := by
  ext x y
  have h : S.relation y x = i ↔ S.relation x y = S.inverse i := by
    constructor
    · intro hi
      have hr := S.reverse y x
      simpa [hi] using hr
    · intro hi
      rw [S.reverse, hi, S.inverse_inverse]
  simp [adjacency, Matrix.transpose_apply, h]

/-- Original equation (2.5): matrix multiplication counts intermediate vertices. -/
theorem adjacency_mul_entry (R : Type*) [Semiring R] (i j : I) (x y : X) :
    (S.adjacency R i * S.adjacency R j) x y =
      (S.intersection i j (S.relation x y) : R) := by
  classical
  rw [Matrix.mul_apply]
  simp only [adjacency]
  have h := S.intersection_count i j x y
  rw [← h]
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hi : S.relation x z = i <;>
    by_cases hj : S.relation z y = j <;> simp [hi, hj]


/-- The adjacency multiplication identity of Theorem 2.1, in matrix form. -/
theorem adjacency_mul (R : Type*) [Semiring R] (i j : I) :
    S.adjacency R i * S.adjacency R j =
      ∑ k, (S.intersection i j k : R) • S.adjacency R k := by
  ext x y
  simp [Matrix.sum_apply, S.adjacency_mul_entry, adjacency]

/-- The commutative intersection axiom implies commuting adjacency matrices. -/
theorem adjacency_commute (R : Type*) [Semiring R] (i j : I) :
    Commute (S.adjacency R i) (S.adjacency R j) := by
  show S.adjacency R i * S.adjacency R j = _
  ext x y
  simp only [S.adjacency_mul_entry, S.intersection_comm i j]

/-- Disjoint nonempty supports give linear independence over any nontrivial ring. -/
theorem adjacency_linearIndependent_over (R : Type*) [Ring R] [Nontrivial R] :
    LinearIndependent R (S.adjacency R) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨x, y, hi⟩ := S.nonempty_relation i
  have he := congrArg (fun M : Matrix X X R => M x y) hc
  simpa [Matrix.sum_apply, adjacency, hi] using he

/-- The real adjacency matrices are linearly independent. -/
theorem adjacency_linearIndependent : LinearIndependent ℝ (S.adjacency ℝ) :=
  S.adjacency_linearIndependent_over ℝ

/-- The valency of a relation, defined by its diagonal intersection number. -/
def valency (i : I) : ℕ := S.intersection i (S.inverse i) 0

/-- The number of associates is independent of the chosen base vertex. -/
theorem valency_count (i : I) (x : X) :
    (univ.filter fun y => S.relation x y = i).card = S.valency i := by
  have h := S.intersection_count i (S.inverse i) x x
  have hdiag : S.relation x x = 0 := (S.diagonal x x).2 rfl
  have hf : (univ.filter fun z => S.relation x z = i ∧
      S.relation z x = S.inverse i) =
      (univ.filter fun z => S.relation x z = i) := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact And.left
    · intro hz
      exact ⟨hz, by rw [S.reverse, hz]⟩
  rw [hf, hdiag] at h
  exact h

/-- Every pair has exactly one relation index, so the valencies sum to `|X|`. -/
theorem sum_valency (x : X) : ∑ i, S.valency i = Fintype.card X := by
  classical
  simp_rw [← S.valency_count _ x, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

end AssociationScheme
end Delsarte
