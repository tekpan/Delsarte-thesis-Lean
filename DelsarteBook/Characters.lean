import VersoManual
import Delsarte.Characters
open Verso.Genre Manual InlineLean

#doc (Manual) "Characters and additive codes" =>
%%%
tag := "characters"
%%%

Mathlib calls the trivial additive character `0`. Its value at every group
element is the multiplicative identity `1`. Distinguishing those two uses
of zero and one avoids a common transcription error in character calculations.

# Finite character orthogonality

{docstring Delsarte.Characters.sum_character_trivial}
{docstring Delsarte.Characters.sum_character_nontrivial}

The nontrivial case uses the existing theorem `AddChar.sum_eq_ite`.
Its proof in mathlib translates the finite sum by a group element on which
the character is not one, then cancels the nontrivial character value.

# Original Theorem 6.2

{docstring Delsarte.Characters.sum_subgroup}

Restrict the character to the subgroup by `AddChar.compAddMonoidHom` and the
subgroup inclusion homomorphism. If every restricted value is one, the sum
is the subgroup's cardinality. Otherwise the restricted character is
nontrivial, so the sum is zero.

This proves original Theorem 6.2 for a general finite additive group and a
domain of character values. An explicit finite-type instance for the subgroup
is required in the Lean statement. No assumption about the number of
characters or a cyclic decomposition is used.

Construction of nondegenerate pairings, annihilator duality, the MacWilliams
identities, and the Golay classification remain pending. Those results are
not axioms of this chapter.
