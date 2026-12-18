import VersoManual
import Delsarte.Hamming.OrthogonalArray
import Delsarte.Hamming.SpherePacking
import Delsarte.Hamming.KrawtchoukRecurrence
import Delsarte.Hamming.BinaryParity
import Delsarte.Hamming.SelfDual
open Verso.Genre Manual InlineLean
open Delsarte

#doc (Manual) "The Hamming scheme" =>
%%%
tag := "hamming"
%%%

The Hamming scheme is the meeting point of association schemes and coding theory.
This chapter follows original Section 4.1, but the eigenmatrices are computed by a
route that avoids characters altogether: we write down the primitive idempotents
as explicit tensor products and verify every axiom of a complete spectral system.
The general theorems of the previous chapters then apply verbatim, and classical
facts about Krawtchouk polynomials drop out as corollaries.

Throughout, `ι` is a finite type of coordinates with $`n = |ι|`, and `F` is a finite
alphabet with $`q = |F| \ge 2` letters. The points are the words `x : ι → F`.

# Two-point homogeneity

Rather than verifying the intersection-number axiom by a direct count, we prove a
structural statement: the relations are the orbits of a group acting on pairs.

{docstring Delsarte.AssociationScheme.HomogeneousRelation}

If every pair $`(x, y)` can be moved to every other pair $`(x', y')` with the same
relation index by a relation-preserving permutation, then the number of
intermediate points $`z` with $`r(x,z) = i` and $`r(z,y) = j` depends only on
$`r(x,y)`, because the permutation transports the intermediate points bijectively.

{docstring Delsarte.AssociationScheme.HomogeneousRelation.count_eq}
{docstring Delsarte.AssociationScheme.ofHomogeneous}
{docstring Delsarte.AssociationScheme.ofHomogeneous_isSymmetric}

For the Hamming distance, the required permutations are the *isometries* of
$`F^n`: a permutation of the coordinates followed by a permutation of the
alphabet in each coordinate. Given two pairs at the same distance, first permute
the coordinates so that the sets of disagreeing coordinates correspond, then fix
each coordinate by an alphabet permutation that sends the old pair of letters to
the new one.

{docstring Delsarte.Hamming.exists_isometry}
{docstring Delsarte.Hamming.scheme}
{docstring Delsarte.Hamming.scheme_adjacency_apply}

# Krawtchouk numbers

The Krawtchouk polynomial of original (4.7) is

$$`K_k(u) = \sum_{h + l = k} (-1)^h \binom{u}{h} (q-1)^l \binom{n-u}{l}.`

We only need its values at the integers $`0 \le u \le n`, so we define it as an
integer-valued function of natural numbers. This keeps exact numerical
certificates within reach of the kernel.

{docstring Delsarte.Hamming.krawtchouk}
{docstring Delsarte.Hamming.krawtchouk_zero_right}
{docstring Delsarte.Hamming.coeff_krawtchouk_generating}

The value $`K_k(i)` is the coefficient of $`z^k` in
$`(1 - z)^i (1 + (q - 1)z)^{n - i}`. Expanding the product
$`\prod_t (1 + c_t z)` coefficientwise gives the following counting identity,
which is the combinatorial heart of the whole chapter.

{docstring Delsarte.Hamming.sum_powersetCard_prod_eq_krawtchouk}

Small values can be checked by evaluation in the kernel:

```lean
open Delsarte.Hamming in
example : krawtchouk 3 2 1 0 = 3 := by
  decide +kernel

open Delsarte.Hamming in
example : krawtchouk 3 2 1 2 = -1 := by
  decide +kernel

open Delsarte.Hamming in
example : krawtchouk 13 2 2 5 = -2 := by
  decide +kernel
```

# Tensor idempotents

On a single coordinate, the $`q \times q` matrices $`J/q` and $`I - J/q` are
complementary orthogonal idempotents. For a set $`T` of coordinates, let
$`E_T` be the tensor product that uses $`I - J/q` on $`T` and $`J/q` off
$`T`; entrywise,

$$`E_T(x, y) = \prod_{t \in T} \bigl(\delta_{x_t y_t} - q^{-1}\bigr) \prod_{t \notin T} q^{-1}.`

{docstring Delsarte.Hamming.tensorIdempotent}

Matrix multiplication of tensor products factors coordinatewise. In Lean this is
the identity $`\sum_{z} \prod_t f_t(z_t) = \prod_t \sum_{c} f_t(c)`, which is
Mathlib's `Fintype.prod_sum`. The one-coordinate multiplication table then gives
orthogonality, and expanding $`\prod_t (I - J/q + J/q) = I` gives completeness.

{docstring Delsarte.Hamming.sum_factor_mul_factor}
{docstring Delsarte.Hamming.tensorIdempotent_mul}
{docstring Delsarte.Hamming.sum_tensorIdempotent}

# The primitive idempotents and Theorem 4.2

Grouping the tensor idempotents by the size of $`T` gives
$`E_j = \sum_{|T| = j} E_T`. Each $`E_j` is symmetric and idempotent, distinct
ones are orthogonal, and they sum to the identity. The counting identity of the
previous section evaluates the entries.

{docstring Delsarte.Hamming.idempotent}
{docstring Delsarte.Hamming.idempotent_mul}
{docstring Delsarte.Hamming.idempotent_apply}

So $`q^n E_j = \sum_i K_j(i) A_i`: the matrix $`E_j` lies in the Bose–Mesner
algebra, and its expansion coefficients are Krawtchouk numbers. Conversely, the
same identity (now summed over sets $`S` of size $`i`) expresses the distance
matrices in the $`E_j`:

{docstring Delsarte.Hamming.adjacency_eq_sum}

These are exactly the axioms of a complete system of primitive idempotents, so we
obtain the spectral data of $`H(n, q)` by construction.

{docstring Delsarte.Hamming.spectralData}
{docstring Delsarte.Hamming.spectralData_Q}
{docstring Delsarte.Hamming.spectralData_P}

The general theory now yields the valencies and multiplicities, and three
classical identities for Krawtchouk numbers, without any computation specific to
Krawtchouk polynomials:

* $`v_i K_j(i) = v_j K_i(j)` is the relation $`\mu_j P_i(j) = v_i Q_j(i)`;
* $`\sum_j K_i(j) K_j(k) = q^n \delta_{ik}` is $`PQ = |X| I`;
* $`\sum_i v_i K_r(i) K_s(i) = q^n v_s \delta_{rs}` is original Theorem 2.3.

{docstring Delsarte.Hamming.valency_eq}
{docstring Delsarte.Hamming.multiplicity_eq}
{docstring Delsarte.Hamming.valency_mul_krawtchouk}
{docstring Delsarte.Hamming.sum_krawtchouk_mul_krawtchouk}
{docstring Delsarte.Hamming.sum_valency_krawtchouk_mul}

# Self-duality

The second half of Theorem 4.2 says that $`H(n, q)` is self-dual with respect to
$`0` and the character matrix $`S(x, x') = \langle x, x' \rangle`. The Hamming
scheme is a translation scheme, so Theorem 2.9 gives a dual scheme on the
characters of $`X`. The natural product identifies $`X` with its character group,
and the character $`\langle z, \cdot \rangle` has eigenvalue $`K_i(w(z))` on the
class $`i` (Theorem 4.1). By the inversion formula, distinct weights have distinct
Krawtchouk vectors, so the dual relations are again the distance relations.

{docstring Delsarte.Hamming.scheme_isTranslationInvariant}
{docstring Delsarte.Hamming.InnerProduct.lam_naturalChar}
{docstring Delsarte.Hamming.InnerProduct.naturalChar_bijective}
{docstring Delsarte.Hamming.InnerProduct.dualRel_naturalChar_eq_iff}

# The linear programming bound for codes

A code with minimum distance at least $`\delta` is an $`M`-clique for
$`M = \{0, \delta, \delta + 1, \dots, n\}` (original (4.12)). Its distance
distribution is its inner distribution in $`H(n, q)`.

{docstring Delsarte.Hamming.MinDistGE}
{docstring Delsarte.Hamming.innerDistribution_apply}
{docstring Delsarte.Hamming.innerDistribution_krawtchouk_nonneg}

These *Delsarte inequalities* say that the Krawtchouk transform of the distance
distribution is a nonnegative vector, because it is $`|X|/|Y|` times a quadratic
form of a positive semidefinite matrix. Weak LP duality turns any nonnegative
dual vector into an upper bound:

{docstring Delsarte.Hamming.lp_bound}

The argument is two lines. If $`a` is the distance distribution and
$`f(i) = \sum_k \beta_k K_k(i)`, then

$$`\beta_0 |Y| = \beta_0 \sum_i a_i K_0(i) \le \sum_k \beta_k \sum_i a_i K_k(i) = \sum_i a_i f(i) \le a_0 f(0) = f(0),`

where the first step uses $`K_0 = 1` and $`\sum_i a_i = |Y|`, the inequality
uses $`\beta_k \ge 0` together with the Delsarte inequalities, and the last
inequality uses $`a_i \ge 0`, $`a_0 = 1`, $`a_i = 0` for $`0 < i < \delta`, and
$`f(i) \le 0` for $`i \ge \delta`.

# A worked example: length 13, distance 5

Original Section 4.1 solves the LP problem for binary codes of length 13 and
minimum distance 5 and finds the value 64. An optimal dual solution is
$`\beta = (1, \tfrac35, \tfrac15, \tfrac1{10}, 0, \dots, 0, \tfrac1{10}, \tfrac15, \tfrac35)`.
We store ten times this vector as integers, check the finitely many inequalities
by kernel evaluation, and feed the certificate to the general bound.

{docstring Delsarte.Hamming.cert13}
{docstring Delsarte.Hamming.cert13_feasible}
{docstring Delsarte.Hamming.cert13_value}
{docstring Delsarte.Hamming.card_le_64}

```lean
open Delsarte.Hamming in
example (C : Finset (Fin 13 → Fin 2))
    (hC : MinDistGE C 5) : C.card ≤ 64 :=
  card_le_64 C hC
```

*Exercise.* Change the certificate so that one of the inequalities fails and
observe which step of the proof the kernel rejects.

# The Hamming bound, the Delsarte way

The clique–coclique bound of {ref "subsets"}[the previous chapter] gives the
sphere-packing bound with no geometry beyond the triangle inequality. A code of
minimum distance $`2e + 1` uses only the relations $`M = \{0, 2e+1, \dots, n\}`;
a Hamming ball of radius $`e` uses only $`M' = \{0, 1, \dots, 2e\}`. These meet
only in $`0`, so $`|C| \cdot |B_e| \le q^n`, and the valency formula evaluates the
size of the ball (original (5.18)).

{docstring Delsarte.Hamming.card_ball}
{docstring Delsarte.Hamming.hamming_bound}

# Orthogonal arrays

Since $`P = Q` for the Hamming scheme, codes and designs are formally dual.
Original Theorem 4.4 identifies the designs with a classical object.

{docstring Delsarte.Hamming.IsOrthogonalArray}
{docstring Delsarte.Hamming.strengthSet}

The proof is a short computation with tensor idempotents. The averaging operator
$`U_L` that replaces a word by the uniform average over all words that agree with
it on $`L` is the tensor product of $`I` on $`L` and $`J/q` off $`L`. Since
$`I = (I - J/q) + J/q`, it expands as $`U_L = \sum_{S \subseteq L} E_S`.

{docstring Delsarte.Hamming.averaging_eq_sum}
{docstring Delsarte.Hamming.averaging_mulVec_apply}

The orthogonal-array condition on $`L` says $`U_L \chi_Y = E_\emptyset \chi_Y`.
The design condition says $`E_j \chi_Y = 0` for $`1 \le j \le \tau`. Two
multiplication rules connect them: $`E_S E_{|S|} = E_S`, and
$`E_S U_L = E_S` whenever $`S \subseteq L`.

{docstring Delsarte.Hamming.tensorIdempotent_mul_idempotent}
{docstring Delsarte.Hamming.tensorIdempotent_mul_averaging}
{docstring Delsarte.Hamming.isDesign_iff_isOrthogonalArray}

# The three-term recurrence

The thesis obtains the recurrence (4.11) from the orthogonality relations and
the general theory of orthogonal polynomials. A shorter route goes through the
generating function $`G(z) = (1 - z)^u (1 + (q - 1) z)^{n - u}`. Its logarithmic
derivative is a sum of two simple fractions, so

$$`(1 - z)(1 + (q - 1) z) \, G'(z) = \bigl[(q - 1)(n - u) - u - (q - 1) n z\bigr] G(z).`

Both sides are polynomials, and comparing the coefficients of $`z^{k+1}` is the
recurrence. The one subtle point in Lean is that $`p \cdot (p^m)' = m p' p^m`
must hold also for $`m = 0`, where $`p^{m-1}` would be meaningless.

{docstring Delsarte.Hamming.mul_derivative_pow}
{docstring Delsarte.Hamming.krawtchouk_generating_ode}
{docstring Delsarte.Hamming.krawtchouk_recurrence}

# The binary parity extension

For $`q = 2` the thesis replaces an LP problem with an odd set $`M` by a smaller
problem in length $`n + 1` (Theorem 4.3). A subset $`M` of $`\{0, \dots, n\}` is
*odd* when every even member $`i \ge 1` brings $`i - 1` and every odd member
$`i \le n - 1` brings $`i + 1`. Its even partner $`M'` consists of $`0` and the even
$`i \le n + 1` with $`i - 1 \in M`. The thesis leaves the details out.

{docstring Delsarte.Hamming.IsBinaryProgram}
{docstring Delsarte.Hamming.IsOddSet}
{docstring Delsarte.Hamming.evenPart}
{docstring Delsarte.Hamming.evenPart_example}

The proof needs four identities for binary Krawtchouk numbers, all coefficient
comparisons in the generating polynomial $`(1 - z)^i (1 + z)^{n - i}`. Appending a
coordinate multiplies it by $`1 + z` or $`1 - z`. Reversing the coefficients
gives the symmetry $`K_{n-k}(j) = (-1)^j K_k(j)`. The operator
$`(n + 1) - z \, d/dz` gives the puncturing identity.

{docstring Delsarte.Hamming.krawtchouk_succ_length}
{docstring Delsarte.Hamming.krawtchouk_succ_length_succ}
{docstring Delsarte.Hamming.krawtchouk_reflect}
{docstring Delsarte.Hamming.krawtchouk_puncture}

A program $`b` of $`(Q, M)` moves each entry $`b_j` to the even index $`j` or
$`j + 1`. The transform becomes $`(bQ)_k + (bQ)_{n+1-k}`, which is nonnegative.
In the other direction, $`(n + 1) b_i = (n + 1 - i) b'_i + (i + 1) b'_{i+1}`.
Its transform is $`(n + 1 - k)` times that of $`b'`, by the puncturing identity.
Both maps keep the sum, so the two problems have the same program values.

{docstring Delsarte.Hamming.parityExtend_isProgram}
{docstring Delsarte.Hamming.parityPuncture_isProgram}
{docstring Delsarte.Hamming.parity_extension}

# Where the rest of Chapter 4 lives

Original Theorem 4.1 and the MacWilliams identities are proved in
{ref "characters"}[the chapter on characters], where the alphabet carries an
Abelian group structure. See {ref "coverage"}[the coverage chapter] for the
status of every result.
