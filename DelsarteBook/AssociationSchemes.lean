import VersoManual
import Delsarte.AssociationScheme.Basic
open Verso.Genre Manual InlineLean
open Delsarte

#doc (Manual) "Association schemes" =>
%%%
tag := "association-schemes"
%%%

This chapter starts with the relation partition of original Section 2.1.
The definition uses an actual relation-index function on ordered pairs.
The intermediate-vertex counts are natural numbers. The matrix multiplication
formula is derived from those counts, rather than postulated as an extra axiom.

# The combinatorial definition

{docstring Delsarte.AssociationScheme}

The index type has a distinguished zero. The field `diagonal` identifies index
zero with equality of vertices. The field `nonempty_relation` excludes empty
relation classes. The field `reverse` records the inverse relation.
Commutativity is an additional intersection-number axiom, as in Delsarte's thesis.
Symmetry of each relation is not imposed on the general definition.

# Adjacency matrices

{docstring Delsarte.AssociationScheme.adjacency}

The semiring parameter permits the same adjacency construction over natural
numbers, rational numbers, real numbers, and complex numbers.
The following identities are checked for arbitrary finite vertex and index types.

{docstring Delsarte.AssociationScheme.sum_adjacency}
{docstring Delsarte.AssociationScheme.adjacency_zero}
{docstring Delsarte.AssociationScheme.inverse_inverse}
{docstring Delsarte.AssociationScheme.adjacency_transpose}

# Multiplication counts intermediate vertices

For fixed vertices, expand matrix multiplication as a sum over the intermediate
vertex. The product of the two zero-one entries is one precisely when both
required relation conditions hold. The intersection-count axiom identifies the
resulting finite sum with the intersection number.

{docstring Delsarte.AssociationScheme.adjacency_mul_entry}

This is the entrywise content of original equation (2.5). Its matrix form is:

{docstring Delsarte.AssociationScheme.adjacency_mul}

The following example shows the complete finite-count argument in Lean.

```lean
example {X I R : Type*} [Fintype X] [Fintype I]
    [DecidableEq X] [DecidableEq I] [Zero I] [Semiring R]
    (S : AssociationScheme X I) (i j : I) (x y : X) :
    (S.adjacency R i * S.adjacency R j) x y =
      (S.intersection i j (S.relation x y) : R) := by
  classical
  rw [Matrix.mul_apply]
  simp only [AssociationScheme.adjacency]
  rw [← S.intersection_count i j x y]
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hi : S.relation x z = i <;>
    by_cases hj : S.relation z y = j <;>
      simp [hi, hj]
```

{docstring Delsarte.AssociationScheme.adjacency_commute}
{docstring Delsarte.AssociationScheme.adjacency_linearIndependent}

These results establish the adjacency multiplication, commutativity, and linear
independence steps in the forward direction of original Theorem 2.1.
The converse characterization is proved in {ref "partitions"}[the chapter on
duality]. The primitive idempotents of original
Theorem 2.2 are constructed over the complex numbers for all commutative schemes
in {ref "spectral"}[the chapter on eigenmatrices], with a separate real construction
for symmetric schemes.

# Valencies

{docstring Delsarte.AssociationScheme.valency}
{docstring Delsarte.AssociationScheme.valency_count}
{docstring Delsarte.AssociationScheme.sum_valency}

The count theorem derives regularity directly from the diagonal intersection
number. The sum theorem counts every vertex in its unique relation class.
The chosen base vertex is explicit in the Lean statement.
