import VersoManual
import Delsarte.Characters
import Delsarte.Hamming.MacWilliams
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

# Inner products and the natural product

Delsarte fixes an *inner product* on the alphabet: a symmetric pairing
$`\langle \alpha, \beta \rangle` with values in $`\mathbb{C}` that is a
character in each variable and is nondegenerate. On words it induces the
*natural product* $`\langle x, y \rangle = \prod_t \langle x_t, y_t \rangle`
(original (4.5)). We take the inner product as data, exactly as the thesis does,
and show by an example that the hypotheses can be met.

{docstring Delsarte.Hamming.InnerProduct}
{docstring Delsarte.Hamming.InnerProduct.sum_pair_ne_zero}
{docstring Delsarte.Hamming.InnerProduct.natural}
{docstring Delsarte.Hamming.zmodInnerProduct}

# Original Theorem 4.1

Summing the natural product over all words of weight $`k` gives a Krawtchouk
number: $`\sum_{w(x') = k} \langle x, x' \rangle = K_k(w(x))`. Group the words
$`x'` by their support $`J`; the words with support exactly $`J` form a product
set, so their contribution factorizes as
$`\prod_{t \in J} \sum_{\beta \ne 0} \langle x_t, \beta \rangle`. By (4.4)
each factor is $`q - 1` or $`-1` according as $`x_t` is zero or not, and the
counting identity of {ref "hamming"}[the Hamming chapter] finishes the proof.

{docstring Delsarte.Hamming.InnerProduct.sum_natural_weight}

# The MacWilliams identities

For an additive code $`Y` (a subgroup of $`F^n`), the dual code is
$`Y^\perp = \{ x' : \langle y, x' \rangle = 1 \text{ for all } y \in Y \}`.
Writing $`A_i` and $`A'_k` for the numbers of words of weight $`i` in $`Y` and
of weight $`k` in $`Y^\perp`, original Theorem 6.3 states

$$`|Y| \, A'_k = \sum_{i=0}^{n} A_i \, K_k(i).`

The proof combines Theorem 4.1 with Theorem 6.2: exchange the two sums in
$`\sum_{y \in Y} \sum_{w(x') = k} \langle y, x' \rangle`, and observe that
$`y \mapsto \langle y, x' \rangle` is a character of $`Y` that is trivial
exactly when $`x' \in Y^\perp`.

{docstring Delsarte.Hamming.InnerProduct.dualCode}
{docstring Delsarte.Hamming.InnerProduct.card_mul_dual_weight}
{docstring Delsarte.Hamming.InnerProduct.macWilliams}

In the language of association schemes, the identity says that the weight
distribution of $`Y^\perp` is $`|Y|^{-1} a Q`, where $`a` is the distance
distribution of $`Y` and $`Q` is the second eigenmatrix of the Hamming scheme.

The duality theorem 6.1 ($`Y^{\perp\perp} = Y`), the existence of an inner
product on every finite Abelian group, and the Golay classification remain
pending.
