import VersoManual
import Delsarte.Characters
import Delsarte.Hamming.MacWilliams
import Delsarte.Hamming.DualDistance
import Delsarte.Hamming.Duality
import Delsarte.Hamming.AbelianDuality
import Delsarte.Hamming.Cosets
import Delsarte.Hamming.Perfect
import Delsarte.Hamming.CosetCharacters
import Delsarte.Hamming.RestrictedScheme
import Delsarte.Hamming.RestrictedDimension
import Delsarte.Hamming.CosetScheme
import Delsarte.Perfect.Lenstra
import Delsarte.Perfect.Golay
import Delsarte.Perfect.DualWeights
import Delsarte.Perfect.Binary
import Delsarte.Perfect.Classification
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

# Dual codes

The dual of any set of words is closed under addition, because
$`x' \mapsto \langle y, x' \rangle` is a character for each fixed $`y`.

{docstring Delsarte.Hamming.InnerProduct.dualSubgroup}

Original Theorem 6.1 says that $`Y^{\perp\perp} = Y` and that $`Y^\perp` is
isomorphic to $`X / Y`. Its cardinality content, $`|Y| \cdot |Y^\perp| = q^n`,
comes from counting $`\sum_{x'} \sum_{y \in Y} \langle y, x' \rangle` in two
ways. Summing over $`y` first gives $`|Y|` for each $`x' \in Y^\perp` and
$`0` otherwise (Theorem 6.2). Summing over $`x'` first uses character
orthogonality on the whole space, which kills every $`y \ne 0`.

{docstring Delsarte.Hamming.InnerProduct.sum_natural}
{docstring Delsarte.Hamming.InnerProduct.card_mul_card_dual}

Applying the count to $`Y^\perp` as well gives
$`|Y^{\perp\perp}| = |Y|`. Since $`Y \subseteq Y^{\perp\perp}` by the
symmetry of the inner product, the two codes coincide.

{docstring Delsarte.Hamming.InnerProduct.dualCode_dualCode}

The theorem holds in every finite Abelian group $`X` with an inner product.
The inner product identifies $`X` with its character group: it is injective by
nondegeneracy, and both groups have the same order. A character of $`X / Y` is
a character of $`X` that is trivial on $`Y`, so $`Y^\perp` is isomorphic to the
character group of $`X / Y`. Every finite Abelian group is isomorphic to its
character group (noncanonically), by the structure theorem and the self-duality
of the cyclic groups.

{docstring Delsarte.Hamming.nonempty_addEquiv_addChar}
{docstring Delsarte.Hamming.InnerProduct.dual}
{docstring Delsarte.Hamming.InnerProduct.dual_dual}
{docstring Delsarte.Hamming.InnerProduct.nonempty_dual_addEquiv_quotient}

The natural product on $`F^n` is an inner product, and its dual is the dual code.

{docstring Delsarte.Hamming.InnerProduct.naturalInner}
{docstring Delsarte.Hamming.InnerProduct.mem_naturalInner_dual}
{docstring Delsarte.Hamming.InnerProduct.nonempty_naturalDual_addEquiv}

# Parameters of dual codes

Original Corollary 6.4 reads the MacWilliams identities through the parameters
of Chapter 5. Two of these parameters make sense in any association scheme: the
degree $`s` counts the nonzero classes that occur in the inner distribution, and
the external distance $`s'` counts the nonzero spectral indices that occur in
its transform.

{docstring Delsarte.AssociationScheme.degree}
{docstring Delsarte.AssociationScheme.externalDistance}

The first half of the corollary says that the external distance of an additive
code is the degree of its dual. The proof is a chain of identifications. For an
additive code the distance distribution is the weight distribution, because
$`d(x, y) = w(y - x)` and $`Y` is closed under subtraction.

{docstring Delsarte.Hamming.innerDistribution_addSubgroup}

By the MacWilliams identities the transform is $`(a Q)_k = |Y| A'_k`, and since
$`Y^\perp` is itself additive, $`A'_k` is also its distance distribution.

{docstring Delsarte.Hamming.transform_addSubgroup}
{docstring Delsarte.Hamming.externalDistance_eq_degree_dual}

The second half says that the maximum strength of an additive code is one less
than the minimum distance of its dual. A design for the index set
$`\{1, \dots, \tau\}` is a code whose transform $`a Q` vanishes there, and
$`A'_k` is a count of words, so it vanishes exactly when $`Y^\perp` has no
word of weight $`k`.

{docstring Delsarte.Hamming.isDesign_iff_dual_weight}

Combined with Theorem 4.4, this becomes a statement about orthogonal arrays
that never mentions the scheme.

{docstring Delsarte.Hamming.isOrthogonalArray_iff_dual_weight}

# Perfect codes and generalized Hadamard codes

Corollary 6.4 turns tight designs into perfect codes (Theorem 6.5). Let $`Y` be
an additive code of strength $`2e` and degree $`e`, a generalized Hadamard code of
order $`e`. The dual code has minimum distance at least $`2e + 1`, and its external
distance is the degree $`e` of $`Y^{\perp\perp} = Y`. The Hamming scheme is
metric, so by Theorem 5.10 every word lies within distance $`e` of the dual code.
Hence the dual is a perfect code of order $`e`.

{docstring Delsarte.Hamming.scheme_isMetric}
{docstring Delsarte.Hamming.dual_isPerfect_of_tight}

# Toward Theorem 6.6: perfect codes over prime-power alphabets

Theorem 6.6 says that for orders $`1 < e < (n-1)/2` the only perfect additive
codes are the ternary Golay code with $`(n, q, e) = (11, 3, 2)` and the binary
Golay code with $`(n, q, e) = (23, 2, 3)`. Its proof combines three theorems from
the literature. The first, due to Lenstra, reduces to prime-power alphabets.
For additive codes it is short.

{docstring Delsarte.Perfect.IsPerfect}
{docstring Delsarte.Perfect.lt_hammingNorm}

Lenstra's key remark: take a word $`g` of weight $`e + 1` and a codeword $`c`
within distance $`e` of it. Then $`c` agrees with $`g` on the support of $`g`
and has at most $`e` nonzero coordinates outside it. Indeed $`c \ne 0`, so
$`w(c) \ge 2e + 1`. Let $`O` count the nonzero coordinates of $`c` outside the
support of $`g` and $`B` the coordinates in that support where $`c` and $`g`
differ. Then $`O + B \le d(g, c) \le e` and $`2e + 1 \le w(c) \le O + e + 1`,
so $`B = 0`.

{docstring Delsarte.Perfect.agree_of_weight}

Let $`a_2` have prime order $`p`. For any nonzero $`a`, consider words of weight
$`e + 1` built from $`a` and $`a_2`, and the codewords close to them. A
difference of two such codewords is a codeword of weight at most $`2e`, hence
zero, and comparing coordinates gives $`p a = 0`. So every element has order
$`p`, and by Cauchy's theorem $`|F|` is a power of $`p`.

{docstring Delsarte.Perfect.nsmul_eq_zero}
{docstring Delsarte.Perfect.prime_power_of_perfect}

The two codes of Theorem 6.6 do exist. Perfectness follows by counting: if
distinct codewords are more than $`2e` apart, the balls of radius $`e` around
them are disjoint, and when $`|C| \cdot |B_e| = q^n` they fill the space.

{docstring Delsarte.Perfect.isPerfect_of_card}
{docstring Delsarte.Perfect.rowCode_isPerfect}

Both Golay codes are cyclic. We take the shifts of the generator polynomial as
generator matrix and let the Lean kernel check the minimum weight over all
coefficient vectors. The sphere-packing equalities are
$`3^6 (1 + 22 + 220) = 3^{11}` and $`2^{12} (1 + 23 + 253 + 1771) = 2^{23}`.

{docstring Delsarte.Perfect.ternaryGolayGen}
{docstring Delsarte.Perfect.ternaryGolay_isPerfect}
{docstring Delsarte.Perfect.binaryGolayGen}
{docstring Delsarte.Perfect.binaryGolay_isPerfect}

Lloyd's theorem is the starting point of every nonexistence proof. For a
perfect additive code it has a short proof with characters. Every word is
uniquely $`y + z` with $`y \in Y` and $`w(z) \le e`. Summing the character
$`\langle \cdot, x' \rangle` of a nonzero dual word over all words gives
$`0 = |Y| \sum_{w(z) \le e} \langle z, x' \rangle`, and by Theorem 4.1 the
second factor is the Lloyd number $`\Psi_e(w(x')) = \sum_{j \le e} K_j(w(x'))`.

{docstring Delsarte.Perfect.lloydNum}
{docstring Delsarte.Perfect.lloydNum_dual_weight}

The Lloyd number is the value of a polynomial of degree $`e` with leading
coefficient $`(-q)^e / e!`, so it has at most $`e` zeros. On the other hand
the covering radius $`e` is at most the external distance (Theorem 5.10),
which is the number of distinct nonzero dual weights (Corollary 6.4). So the
nonzero dual weights are exactly $`e` integer zeros of the Lloyd polynomial.

{docstring Delsarte.Perfect.lloydPoly_eq_prod}
{docstring Delsarte.Perfect.card_dualWeights}

Evaluating the factorization at $`0`, $`1` and $`n` gives three product
identities. They carry the arithmetic information used by the nonexistence
proofs.

{docstring Delsarte.Perfect.prod_dualWeights}
{docstring Delsarte.Perfect.prod_dualWeights_sub_one}
{docstring Delsarte.Perfect.prod_card_sub_dualWeights}

# Theorem 6.6 for binary codes

For $`q = 2` the nonexistence half of Theorem 6.6 is proved in full. The
argument follows van Lint (Introduction to Coding Theory, Theorem 7.5.1), with
the small cases settled by a computation in the Lean kernel rather than by hand.

{docstring Delsarte.Perfect.binary_perfect}

Let $`W` be the set of nonzero dual weights, $`|W| = e`, and put $`N = n - 1`.

*Sizes.* Since the sphere size is a power of two, $`2^e \prod w = e! \, 2^r`.
The odd parts of the zeros therefore multiply to the odd part of $`e!`, which is
smaller than $`e!`. Distinct positive integers have product at least the
factorial of their number, so two zeros share an odd part, and one zero is at
least twice another. In binary the identities at $`1` and $`n` coincide:
$`2^e \prod (w - 1) = 2^e \prod (n - w) = N (N - 1) \cdots (N - e + 1)`. Each
factor satisfies $`4 (w - 1)(n - w) \le N^2`, and the pair loses a definite
factor, which forces $`N \le 6 e (e - 1)`.

{docstring Delsarte.Perfect.exists_two_mul_le}
{docstring Delsarte.Perfect.pair_ineq}

*Parity.* The Lloyd number at $`2` gives
$`2^e \prod (w - 2) = (N - 1) \cdots (N - e + 1) (N - 2e)`. Each product
$`(w - 1)(w - 2)` is even, so $`2^{3e}` divides
$`(N)_e (N - 1)_{e - 1} (N - 2e)`. Counting factors of two with Legendre's
formula and the bound on binomial coefficients gives $`2^{e + 1} \le N^3`,
which contradicts $`N \le 6 e (e - 1)` once $`e \ge 39`.

{docstring Delsarte.Perfect.lloydNum_two}

*Small cases.* For $`2 \le e \le 38` the kernel runs through every
$`n \le 6 e (e - 1) + 1`. Only $`(e, n) = (3, 23)` passes the parity test with
a sphere size that is a power of two.

{docstring Delsarte.Perfect.BinaryCheck.good}

# Theorem 6.6 for larger alphabets

Let $`q = p^m \ge 3`. When the order is at least the characteristic,
$`e \ge p`, there is no perfect additive code at all, and this is proved
outright. The argument is our own variant of the binary proof.

{docstring Delsarte.Perfect.qary_perfect_of_le}

*A small zero.* The sphere size is a power of $`p`, so
$`q^e \prod w = e! \, p^r`. Because $`p \le e`, the $`p`-free parts of the
zeros multiply to the $`p`-free part of $`e!`, which is smaller than $`e!`, and
one zero is at least $`p` times another.

{docstring Delsarte.Perfect.exists_prime_mul_le}

*Sizes.* Raising the identities at $`1` and $`n` to the powers $`q - 1` and
$`1` and multiplying gives
$`q^{eq} \prod (w-1)^{q-1} (n-w) = (q-1)^{e(q-1)} (N)_e^q`. Weighted AM-GM
bounds every factor, and the small zero contributes an extra factor. Together
with Bernoulli's inequality this yields $`5 N \le 16 q e (e - 1)`.

{docstring Delsarte.Perfect.amgm_pow}
{docstring Delsarte.Perfect.cq_bound}

*Divisibility.* Since $`q^e` divides $`(N)_e = e! \binom{N}{e}`, Legendre's
formula gives $`p^{me - \lfloor e/(p-1) \rfloor} \le N`. The two bounds leave
$`e \le 40` and $`m \le 14`, and the kernel checks that box in about a second.

{docstring Delsarte.Perfect.QaryCheck.goodQ}

# The classification

Putting the cases together gives Theorem 6.6. The case $`e < p` with
$`q \ge 3` is where Tietäväinen's argument needs van Lint's lemmas and a
computer search. That arithmetic step is stated as an explicit hypothesis, so
the theorem below is conditional on it and nothing else.

{docstring Delsarte.Perfect.LloydCondition}
{docstring Delsarte.Perfect.SmallOrderClassification}
{docstring Delsarte.Perfect.lloydCondition_of_perfect}
{docstring Delsarte.Perfect.perfect_classification}

Pless's uniqueness of the Golay codes is not yet formalized.
The inner product on the alphabet is assumed as a structure, with the
standard instance on the integers modulo N. That every finite Abelian group
carries one is not formalized.

# Character sums and cosets of the dual code

Corollary 6.8 looks at character sums over an additive code $`Y` weighted by a
function of the Hamming weight,
$`\delta(x) = \sum_{y \in Y} \alpha(w(y)) \langle y, x \rangle`. Its value
depends on $`x` only through the weight distribution of the coset of
$`Y^{\perp}` determined by $`x`.

{docstring Delsarte.Hamming.InnerProduct.cosetWeight}

The basic identity replaces $`\alpha` by a Krawtchouk number. Expanding
$`K_k(w(y))` as a sum of characters over the words of weight $`k` (Theorem 4.1)
and summing over $`Y` first (Theorem 6.2) counts the words $`x'` of weight $`k`
with $`x' + x \in Y^{\perp}`. For $`x \in Y^{\perp}` this is the MacWilliams
identity again.

{docstring Delsarte.Hamming.InnerProduct.sum_krawtchouk_mul_natural}

Any function of the weight is a combination of Krawtchouk numbers, by the
inversion formula $`\sum_j K_i(j) K_j(k) = q^n \delta_{ik}`, so the identity
extends to every weight function.

{docstring Delsarte.Hamming.InnerProduct.eq_sum_krawtchouk}
{docstring Delsarte.Hamming.InnerProduct.sum_weight_fun_mul_natural}
{docstring Delsarte.Hamming.InnerProduct.sum_weight_fun_mul_natural_eq}

# The character matrix of an additive code

Theorem 6.7 diagonalizes, all at once, the matrices on an additive code $`Y`
whose entries depend only on the weight, $`E(y, y') = \alpha(w(y - y'))`. For a
word $`x`, the vector $`\omega_x = (\langle y, x \rangle)_{y \in Y}` is an
eigenvector with eigenvalue $`\delta(x)`, the character sum of Corollary 6.8.
Substitute $`y' = y - u` and use $`w(-u) = w(u)`.

{docstring Delsarte.Hamming.InnerProduct.charEigenvalue}
{docstring Delsarte.Hamming.InnerProduct.weightMatrix_mul_natural}

Summing over all words $`x` and using character orthogonality on $`F^n` gives
$`E = q^{-n} \sum_x \delta(x)\, \omega_x \omega_x^{\dagger}`. Both
$`\omega_x` and $`\delta(x)` depend only on the coset of $`x` modulo
$`Y^{\perp}`, and each coset has $`|Y^{\perp}| = q^n / |Y|` elements. So one
word from each coset suffices, which is the thesis's form
$`E = m^{-1} \Omega \Lambda \Omega^{\dagger}`.

{docstring Delsarte.Hamming.InnerProduct.natural_add_dual}
{docstring Delsarte.Hamming.InnerProduct.sum_natural_mul_natural_neg}
{docstring Delsarte.Hamming.InnerProduct.weightMatrix_eq_sum}
{docstring Delsarte.Hamming.InnerProduct.weightMatrix_eq_sum_cosets}

Theorem 6.12 reads the covering radius of $`Y^{\perp}` off the characters. If
every coset of $`Y^{\perp}` has a word of weight at most $`k`, then a combination
of rows vanishing on those words vanishes everywhere, and Fourier inversion kills
it. If the coset of $`x_0` has no such word, then the row combination with
coefficients $`\langle y, -x_0 \rangle` vanishes on every word of weight at
most $`k`.

{docstring Delsarte.Hamming.InnerProduct.linearIndependent_rows_iff}

# When an additive code carries a scheme

Restrict the Hamming distance to an additive code $`Y`: two codewords are in
relation $`k` when their difference has weight $`k`. There is one relation for
each weight occurring in $`Y`, so $`s + 1` of them for an $`s`-weight code. The
relations always satisfy the first two axioms, and their adjacency matrices
commute, but products need not stay in their span.

By Theorem 6.7 the adjacency matrix of class $`k` acts on the character column
$`\omega_x` as multiplication by
$`\lambda_k(x) = \sum_{y \in Y, w(y) = k} \langle y, x \rangle`. The characters
span all functions on $`Y`, so a matrix is determined by its eigenvalues, and
the span of the adjacency matrices becomes the span of the functions
$`\lambda_k`, with products computed pointwise.

{docstring Delsarte.Hamming.InnerProduct.codeRel}
{docstring Delsarte.Hamming.InnerProduct.acts_relAdj}
{docstring Delsarte.Hamming.InnerProduct.Acts.eq}
{docstring Delsarte.Hamming.InnerProduct.isScheme_iff_lam}

The interpolation argument of Lemma 6.9 decides when such a span of functions
is closed under products. If it is, it contains the constants, and products of
the factors $`(\lambda_k - c)/(d - c)` produce the indicator of every fibre of
$`x \mapsto (\lambda_k(x))_k`, so the number of fibres is at most the dimension.
Conversely, when the two numbers agree, the span is every function constant on
the fibres.

{docstring Delsarte.FunctionAlgebra.mul_mem_span_iff_card}
{docstring Delsarte.Hamming.InnerProduct.isScheme_iff_card_lam}

Finally, $`\lambda(x)` and the weight distribution of the coset of $`x` modulo
$`Y^{\perp}` determine each other: one direction is Corollary 6.8, and the other
is the Krawtchouk identity of the remark after it. This gives Theorem 6.10.

{docstring Delsarte.Hamming.InnerProduct.lam_eq_iff_cosetWeight}
{docstring Delsarte.Hamming.InnerProduct.isScheme_iff_card_cosetWeight}

Lemma 6.9 itself is about dimensions. Reading the eigenvalue function off the
row of $`0` is injective on matrices that act by scalars on the characters, so
the algebra generated by the adjacency matrices has the dimension of the
algebra generated by the $`\lambda_k`. By interpolation, the latter is the
algebra of all functions constant on the fibres, whose dimension is the number
of distinct rows of $`B'`. The columns of $`B'` span the same space as the
$`\lambda_k`, which gives the rank statement.

{docstring Delsarte.Hamming.InnerProduct.adjoin_lam_eq}
{docstring Delsarte.Hamming.InnerProduct.finrank_adjoin_eq_card_cosetWeight}
{docstring Delsarte.Hamming.InnerProduct.distMatrix}
{docstring Delsarte.Hamming.InnerProduct.finrank_span_adjC}
{docstring Delsarte.Hamming.InnerProduct.finrank_span_adjC_eq_rank}

# The dual scheme on the cosets

When $`Y` carries a scheme, Theorem 6.11 builds its dual on the cosets of
$`Y^{\perp}`. Two cosets are related according to the weight distribution of the
coset of their difference. The proof follows the pattern above, with the roles
exchanged: the character vectors $`\psi_y`, for $`y \in Y`, diagonalize the
new relations, and a general criterion turns a common eigenbasis into a scheme
test.

{docstring Delsarte.CommonEigen.isScheme_iff}
{docstring Delsarte.Hamming.InnerProduct.acts_cosetRel}
{docstring Delsarte.Hamming.InnerProduct.isScheme_iff_mu}

Because $`Y` carries a scheme, the indicator of each class is a combination of
the functions $`\lambda_k`, and a Fourier computation shows that the eigenvalue
$`\mu_v(y)` only depends on the weight of $`y`. So there are at most as many
eigenvalue vectors as weights, which by Theorem 6.10 is the number of classes,
and the interpolation criterion applies.

{docstring Delsarte.Hamming.InnerProduct.exists_coeff_of_isScheme}
{docstring Delsarte.Hamming.InnerProduct.dual_isScheme}
{docstring Delsarte.Hamming.InnerProduct.sum_lam_mul_mu}
