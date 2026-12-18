module
public import Delsarte.AssociationScheme.Basic
public import Delsarte.AssociationScheme.Algebra

@[expose] public section

/-!
# Symmetric schemes from two-point homogeneous relations

The Hamming and Johnson schemes of the thesis share one structural reason for
being association schemes: a group of relation-preserving bijections acts
transitively on the ordered pairs of each relation class. Then the number of
intermediate points `z` with `(x, z) ∈ R_i` and `(z, y) ∈ R_j` cannot depend on
the choice of `(x, y)` within its class, and commutativity follows from the
symmetry of the relations.

This file packages that argument as a constructor `AssociationScheme.ofHomogeneous`.
-/

namespace Delsarte.AssociationScheme
open Finset

/-- Hypotheses for a symmetric two-point homogeneous relation-index function. -/
structure HomogeneousRelation (X I : Type*) [Fintype X] [DecidableEq X] [Zero I] where
  /-- The relation index of an ordered pair. -/
  relation : X → X → I
  /-- Every relation index occurs. -/
  nonempty_relation : ∀ i, ∃ x y, relation x y = i
  /-- Index zero is exactly the diagonal. -/
  diagonal : ∀ x y, relation x y = 0 ↔ x = y
  /-- All relations are symmetric. -/
  symm : ∀ x y, relation x y = relation y x
  /-- Relation-preserving bijections act transitively on each relation class. -/
  homogeneous : ∀ x y x' y', relation x y = relation x' y' →
    ∃ g : X ≃ X, (∀ a b, relation (g a) (g b) = relation a b) ∧ g x = x' ∧ g y = y'

namespace HomogeneousRelation
variable {X I : Type*} [Fintype X] [DecidableEq X] [Zero I] (H : HomogeneousRelation X I)

/-- A chosen representative pair of each relation class. -/
noncomputable def representative (k : I) : X × X :=
  ((H.nonempty_relation k).choose, (H.nonempty_relation k).choose_spec.choose)

theorem relation_representative (k : I) :
    H.relation (H.representative k).1 (H.representative k).2 = k :=
  (H.nonempty_relation k).choose_spec.choose_spec

variable [DecidableEq I]

/-- The number of intermediate points for a given ordered pair. -/
def count (i j : I) (x y : X) : ℕ :=
  (univ.filter fun z => H.relation x z = i ∧ H.relation z y = j).card

/-- The intermediate count depends only on the relation class of the pair. -/
theorem count_eq (i j : I) {x y x' y' : X} (h : H.relation x y = H.relation x' y') :
    H.count i j x y = H.count i j x' y' := by
  obtain ⟨g, hg, rfl, rfl⟩ := H.homogeneous x y x' y' h
  apply Finset.card_equiv g
  intro z
  simp [hg]

/-- The intersection numbers, evaluated at the representative pair. -/
noncomputable def intersection (i j k : I) : ℕ :=
  H.count i j (H.representative k).1 (H.representative k).2

theorem intersection_count (i j : I) (x y : X) :
    (univ.filter fun z => H.relation x z = i ∧ H.relation z y = j).card =
      H.intersection i j (H.relation x y) :=
  H.count_eq i j (H.relation_representative _).symm

theorem intersection_comm (i j k : I) : H.intersection i j k = H.intersection j i k := by
  set x := (H.representative k).1
  set y := (H.representative k).2
  have hxy : H.relation x y = k := H.relation_representative k
  have hswap : H.count j i x y = H.count i j y x := by
    unfold count
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and]
    rw [H.symm x z, H.symm z y]
    exact And.comm
  have hyx : H.count i j y x = H.count i j x y := H.count_eq i j (by rw [H.symm])
  change H.count i j x y = H.count j i x y
  rw [hswap, hyx]

end HomogeneousRelation

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] [Zero I]

/-- The symmetric association scheme defined by a two-point homogeneous relation. -/
noncomputable def ofHomogeneous (H : HomogeneousRelation X I) : AssociationScheme X I where
  relation := H.relation
  nonempty_relation := H.nonempty_relation
  diagonal := H.diagonal
  inverse := id
  reverse x y := H.symm y x
  intersection := H.intersection
  intersection_count := H.intersection_count
  intersection_comm := H.intersection_comm

@[simp] theorem ofHomogeneous_relation (H : HomogeneousRelation X I) :
    (ofHomogeneous H).relation = H.relation := rfl

/-- The scheme built from a homogeneous relation is symmetric. -/
theorem ofHomogeneous_isSymmetric (H : HomogeneousRelation X I) :
    (ofHomogeneous H).IsSymmetric := H.symm

end Delsarte.AssociationScheme
