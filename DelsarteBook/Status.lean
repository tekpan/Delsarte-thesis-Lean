import VersoManual
open Verso.Genre Manual InlineLean

#doc (Manual) "Coverage of the original thesis" =>
%%%
tag := "coverage"
%%%

*The complete formalization is not finished.*

The ledger covers all 69 numbered results in original Chapters 2--6.
Verified means that the entire original assertion has a checked declaration.
Partial means that a genuine subresult or an explicitly conditional version is proved.
Pending means that no complete Lean proof is claimed.

The unnumbered examples, external classification theorems, and referenced constructions
are additional obligations. Counting the numbered results does not cover every
mathematical assertion in the dissertation.

# Original Chapter 2

:::table +header (align := left)
*
  * Result
  * Status
  * Current scope
*
  * 2.1: Adjacency-algebra characterization
  * Verified
  * Both directions, as in the thesis: relations satisfying A1 form a scheme if and only if their adjacency matrices are normal and span a commutative algebra. Axiom A2 is derived: the transpose of a normal real matrix is a polynomial in it (via a common unitary eigenbasis and Lagrange interpolation), so each transposed class lies in the span and is a single class. The form assuming A1 and A2 is also kept.
*
  * 2.2: Primitive orthogonal idempotents
  * Verified
  * For every commutative scheme, the complex Bose–Mesner algebra has a basis of nonzero, pairwise orthogonal Hermitian primitive idempotents summing to the identity, with the normalized all-one principal idempotent. The entry formula (2.17) and equality of multiplicities with positive ranks are proved.
*
  * 2.3: Eigenmatrix orthogonality
  * Verified
  * For all commutative schemes: both orthogonality relations in conjugate-transpose form (P conjugate-transposed, times the multiplicity diagonal, times P equals |X| times the valency diagonal, and the same for Q with the roles exchanged); the complex form of (2.25), where the multiplicity times P equals the valency times the conjugate of Q; the eigenvalue form of the intersection numbers (2.19); the bounds (2.29) for the complex absolute value; and the conjugation rule for P and Q on inverse relations. The real symmetric versions are kept.
*
  * 2.4: Krein nonnegativity
  * Verified
  * For all commutative schemes: the Krein parameters, defined by (2.26) from the complex eigenmatrices, are nonnegative real numbers, via the Schur product theorem for the Hermitian primitive idempotents. The symmetric version, with (2.27), is kept.
*
  * 2.5: Dimension of a matrix partition
  * Verified
  * For complex matrices S with S times its conjugate transpose equal to |X| I in both orders, and a partition into nonempty blocks: each block idempotent is a combination of the relation adjacency matrices (2.37), and there are at least as many relations as blocks. The real form is kept.
*
  * 2.6: A scheme gives a regular symmetric partition
  * Verified
  * For every commutative scheme: a complex spectral frame exists, and the matrix S assembled from it is |X| times a unitary matrix; its column partition is of type (n, n), the value on the diagonal is constant, and its relations are exactly those of the scheme. Regularity is the valency property. The real symmetric form is kept.
*
  * 2.7: Converse partition construction
  * Verified
  * For complex matrices: a partition of type (n, n) into nonempty blocks, with constant value on the diagonal, gives an association scheme, in general not symmetric, whose inverse relation is the conjugate value and whose complex Bose-Mesner algebra contains every block idempotent. The real form, giving symmetric schemes, is kept.
*
  * 2.8: Duality of regular schemes
  * Verified
  * For every commutative scheme with a complex spectral frame S and a point e: if the row of e and a column e prime of S are all-one vectors and the partition of X by the relation to e is regular with respect to the conjugate transpose, then its relations form an association scheme on the columns with the same number of classes, whose Bose-Mesner algebra contains the dual idempotents. The value at (x prime, e prime) is the conjugate of row k of P divided by the order of X for x prime in block k (original (2.41)), so the relation to e prime recovers the blocks, block k has mu k points, and the column partition is again regular with respect to S. The two concrete families of the thesis are also proved separately: translation schemes (Theorem 2.9) and schemes on additive codes (Theorem 6.11).
*
  * 2.9: Translation-scheme duality
  * Verified
  * For any translation-invariant scheme on a finite Abelian group, symmetric or not: the dual relations on the character group form a translation-invariant association scheme, and the eigenvalue tables satisfy P times P prime equal to the size of X times the identity, so P prime is Q. The dual is stated on the characters rather than on X through a pairing. Through the primitive idempotents, the intersection numbers of the dual are the Krein parameters of the original scheme, and the dual projections are orthogonal idempotents summing to I whose expansion coefficients are given by P, so Q prime is P.
:::

# Original Chapter 3

:::table +header (align := left)
*
  * Result
  * Status
  * Current scope
*
  * 3.1: Outer-distribution Gram matrix
  * Verified
  * Bᴴ B equals the size of Y over the size of X times Pᴴ Δ P with Δ the transformed inner distribution, for every commutative scheme (complex P); the symmetric real form is also proved.
*
  * 3.2: Rank of the outer distribution
  * Verified
  * The rank of the outer distribution matrix, taken over the complex numbers, is the number of nonzero transformed inner-distribution entries, for every commutative scheme; the symmetric real form is also proved.
*
  * 3.3: Nonnegative transformed distribution and zero criteria
  * Verified
  * For every commutative scheme the transformed inner distribution with the complex second eigenmatrix is a nonnegative real number, and it vanishes exactly when the primitive idempotent annihilates the characteristic vector.
*
  * 3.4: Strong LP duality and complementary slackness
  * Verified
  * Complete. Weak duality, existence of a maximal program by compactness, existence of a minimal dual program and equality of the extremal values via Farkas lemma, and part (ii): two programs have equal value if and only if the complementary slackness conditions hold. Specialised to the P and Q problems of a scheme.
*
  * 3.5: Boundedness of primal programs
  * Verified
  * Every program is bounded entrywise by the valencies (and dually by the multiplicities), for every commutative scheme, using the norm bounds on the complex eigenmatrices.
*
  * 3.6: Optimal dual coefficients
  * Verified
  * Proved for every pair of primal and dual programs of equal value, for both P (intersection numbers) and Q (Krein parameters), in symmetric schemes. By strong duality, every maximal program and minimal dual program have equal value, so the hypothesis covers all extremal pairs.
*
  * 3.7: Elias averaging
  * Verified
  * The Elias averaging argument over crowns, for every association scheme.
*
  * 3.8: The clique LP bound
  * Verified
  * The dual-certificate LP bound, unconditional for symmetric schemes, and the optimal form: an M-clique has at most g(Q, M) points, the common extremal value of the problem and its dual. Specialised to codes in H(n,q) with the Krawtchouk eigenmatrix, including the length-13, distance-5 example (at most 64 words).
*
  * 3.9: Clique-coclique product bound
  * Verified
  * The product of the sizes of an M-clique and an N-clique is at most the number of points when M and N meet only in 0, for every commutative scheme.
*
  * 3.10: Projection characterization of designs
  * Verified
  * Projection characterization of designs for every commutative scheme, with the complex primitive idempotents constructed from the scheme axioms.
*
  * 3.11: The design LP bound
  * Verified
  * For a T-design the normalized transformed distribution is a program of (P, N minus T) with objective the size of X over the size of Y, and the design LP bound in dual-certificate form, for every commutative scheme.
*
  * 3.12: Characteristic-matrix design criterion
  * Verified
  * For symmetric schemes, as in the thesis: a nonempty subset is a T-design if and only if H(k) transpose times the all-one vector vanishes for k in T. Spectral frames exist by the spectral theorem.
*
  * 3.13: Characteristic matrices and adjacency matrices
  * Verified
  * H(k) H(k) transpose equals the sum over i of Q(k, i) times the restricted adjacency matrices, for symmetric schemes with a real spectral frame. For every commutative scheme the same holds with the conjugate transpose and the complex spectral frame.
*
  * 3.14: Characteristic-matrix norm identity
  * Verified
  * The Frobenius norm identity with the Krein parameters, for symmetric schemes with a real spectral frame. For every commutative scheme the norm of H(i) adjoint times H(j) is expressed with the Hermitian Krein parameters, the coefficients of the entrywise product of E(i) and the transpose of E(j); they are nonnegative and equal the Krein parameters in the symmetric case.
*
  * 3.15: Orthogonality criterion for characteristic matrices
  * Verified
  * Both directions, for i different from j and for i = j, for symmetric schemes with a real spectral frame, and for every commutative scheme with the conjugate transpose and the Hermitian Krein parameters.
:::

# Original Chapter 4

:::table +header (align := left)
*
  * Result
  * Status
  * Current scope
*
  * 4.1: Character sums and Krawtchouk polynomials
  * Verified
  * For any inner product on a finite Abelian alphabet (taken as data, as in the thesis), the sum of the natural product over the words of weight k is the Krawtchouk number at the weight. A standard inner product on ZMod N is constructed.
*
  * 4.2: Hamming eigenmatrices and self-duality
  * Verified
  * P = Q = K for H(n,q): the primitive idempotents are built explicitly as sums of tensor idempotents. Self-duality: H(n,q) is a translation scheme, and under the bijection from X to its character group given by the natural product, the dual relations of Theorem 2.9 are exactly the Hamming distance relations, because the character of z has eigenvalue K(i, w(z)) on class i and distinct weights have distinct Krawtchouk vectors.
*
  * 4.3: Binary parity extension of the LP
  * Verified
  * For an odd subset M of 0..n containing 0, the binary problems in H(n,2) and in H(n+1,2) with the even subset M prime have the same set of program values. Both correspondences of programs, which the thesis omits, are proved from binary Krawtchouk identities.
*
  * 4.4: Orthogonal arrays and designs
  * Verified
  * A nonempty code is a design of H(n,q) for the index set 1, ..., tau if and only if it is an orthogonal array of strength tau (for tau at most n).
*
  * 4.5: Johnson inclusion-matrix product
  * Verified
  * The matrices C r with entries (|x ∩ y| choose r), their expansion (4.22) in the adjacency matrices, and the product formula (4.24), proved by double counting and Vandermonde's identity for 2n ≤ v and r, s ≤ n.
*
  * 4.6: Johnson eigenmatrices
  * Verified
  * For any canonical spectral data of J(n, v) with 2n ≤ v, the idempotents can be numbered with the principal one first so that P k (i) = E k (i), the Eberlein number (4.33), the multiplicities are (v choose i) - (v choose i-1), and Q i (k) = μ i E k (i) / v k. Kantor's rank theorem is proved, not assumed.
*
  * 4.7: Ordinary block designs and Johnson designs
  * Verified
  * In the numbering of Theorem 4.6, a nonempty code is a design for the idempotents 1, ..., τ exactly when every τ-subset lies in the same number of codewords.
:::

# Original Chapter 5

:::table +header (align := left)
*
  * Result
  * Status
  * Current scope
*
  * 5.1: Orthogonal polynomials of a scheme
  * Verified
  * For a presentation of P (resp. Q) on distinct nodes the polynomials are orthogonal for the weight mu (resp. v), with norms sigma(k) squared equal to |X| v(k) (resp. |X| mu(k)) and the normalization (5.4); both halves of the theorem are proved.
*
  * 5.2: Sum-polynomial orthogonality
  * Verified
  * For any polynomial presentation with orthogonal columns, so for P- and Q-polynomial schemes alike: the sum polynomials are orthogonal for the weight z times the column weight, with norms gamma times sigma squared, where gamma is minus the ratio of consecutive leading coefficients. Proved through the reproducing property of the sum polynomials rather than the recurrence sketched in the thesis.
*
  * 5.3: Zeros of the sum polynomial
  * Verified
  * A polynomial of degree e less than N, orthogonal for positive weights on N distinct nodes to all lower-degree polynomials, has e distinct real zeros strictly between the smallest and largest node. The proof counts root multiplicities at the nodes and uses the intermediate value theorem only for the root-free factor. Applied to the Lloyd and Wilson polynomials.
*
  * 5.4: Gaussian quadrature
  * Verified
  * Gaussian quadrature of degree 2e - 1 on the zeros of the sum polynomial, with Christoffel numbers defined through the Lagrange basis of the zeros; they are positive and the unique solution. The formula (5.9), the reciprocal of a Christoffel number as the sum over j less than e of the squared values of the normalized sum polynomials, is proved through the reproducing kernel.
*
  * 5.5: The MacWilliams parameter inequality
  * Verified
  * Both halves: s(aQ) is at least the floor of t(a)/2 for P-polynomial schemes and s(aP) is at least the floor of t(a)/2 for Q-polynomial schemes, with t(a) at most n.
*
  * 5.6: Metric characterization of P-polynomial schemes
  * Verified
  * Both directions for symmetric schemes. Metric means: the relation index is a distance with the nondegeneracy condition of Section 5.2.1. A metric scheme is P-polynomial for the nodes v(1) - P(1)(u).
*
  * 5.7: Hamming bound and the Lloyd condition
  * Verified
  * Both parts for metric (equivalently P-polynomial) schemes, via the Lloyd-polynomial LP certificate and complementary slackness. The minimum distance is taken greater than 2e with 2e at most n, which holds for every nontrivial code. The closed-form Hamming bound for H(n,q) is also proved.
*
  * 5.8: Distribution of a perfect code
  * Verified
  * The distance distribution of a perfect code of order e, with 2e less than n, in terms of the zeros of the Lloyd polynomial and their Christoffel numbers, exactly as in (5.23).
*
  * 5.9: Span of outer-distribution columns
  * Verified
  * For every P-polynomial (equivalently metric) scheme. The relation vectors are shown to work for every nonempty code with the same distance distribution.
*
  * 5.10: Covering radius and external distance
  * Verified
  * Every point is within the external distance r of the code.
*
  * 5.11: Constancy of outer-distribution rows
  * Verified
  * Rows of points at the same distance j from the code agree when j + r is at most d or j = r, for any lower bound d on the minimum distance.
*
  * 5.12: Regularity from minimum distance
  * Verified
  * Codes whose minimum distance is at least the external distance are regular.
*
  * 5.13: Complete regularity
  * Verified
  * Proved under the weaker hypothesis d at least 2r - 1, which covers the three cases of the thesis.
*
  * 5.14: Packing and covering bounds and equality
  * Verified
  * Both inequalities; equality on the left forces r = e and equality on the right; equality on the right forces disjoint spheres of radius r, that is, a perfect code of order r. The Lloyd condition is Theorem 5.7.
*
  * 5.15: Minimal-polynomial coefficients
  * Verified
  * Part (i) in metric schemes: beta k = 1 for k at most d - 1 - r. Part (ii): with nonnegative components, beta 0 is at most 1, and if it equals 1 then every beta k is at most 1 and the code attains the LP bound for designs avoiding L. Part (iii): with positive components up to r, beta 0 = 1 if and only if d - 1 is at least r, and then beta at d - r differs from 1 in a metric scheme.
*
  * 5.16: Krein characterization of Q-polynomial schemes
  * Verified
  * Both directions, with the top condition required for i + j at most n. The thesis omits the proof; here it is given in full, using the symmetry of mu(k) times the Krein parameter in its three indices.
*
  * 5.17: Ideal characterization
  * Verified
  * For distinct nodes, the scheme is Q-polynomial with respect to them, for some numbering of the idempotents fixing J0, if and only if deg of f times g is at most the smaller degree in the induced algebra on polynomials of degree at most n.
*
  * 5.18: Characteristic Gram matrices and strength
  * Verified
  * Y is a 2e-design exactly when the characteristic matrices H0 to He are orthogonal with squared norm |Y|, and a 2e-design has strength 2e + 1 exactly when Ge transposed times H(e+1) vanishes. Uses Theorem 3.15 and the Krein conditions of Theorem 5.16.
*
  * 5.19: Rao-Wilson bound
  * Verified
  * Proved by the second (linear-programming) proof of the thesis, for 2e-designs with 2e at most n in a Q-polynomial scheme.
*
  * 5.20: Annihilator matrix identity and absolute bound
  * Verified
  * The identity (5.44), Gs Gamma Gs transposed = |Y| I, for the annihilator polynomial normalized by alpha(0) = |Y|, and the absolute bound |Y| at most mu(0) + ... + mu(s), by a rank argument on the restricted primitive idempotents.
*
  * 5.21: Tight designs and equality
  * Verified
  * Both inequalities are proved. Equality in the Rao-Wilson bound implies s = e, equality in the absolute bound, and that the Wilson polynomial vanishes at the e nodes of the classes occurring in Y. Conversely, equality in the absolute bound makes the square matrix Gs orthogonal, so Y is a 2s-design attaining the Rao-Wilson bound.
*
  * 5.22: Distribution of a tight design
  * Verified
  * For a tight design of order e, with 2e less than n, every zero of the Wilson polynomial is a node of a class occurring in Y, and the inner distribution is given by (5.48) through the Christoffel numbers.
*
  * 5.23: Annihilator coefficients
  * Verified
  * Part (i): alpha k = 1 for k at most t - s, through the relation (5.49). Part (ii): with nonnegative components, alpha 0 is at most 1, and if it equals 1 then every alpha k is at most 1 and Y attains the LP bound for M-cliques. Part (iii): with positive components up to s, alpha 0 = 1 if and only if t is at least s, and then alpha at t + 1 - s differs from 1, by the Krein conditions.
*
  * 5.24: Regularity from strength
  * Verified
  * A design of degree s and maximum strength at least s - 1 in a Q-polynomial scheme is regular. The linear independence of the first s equations is shown by testing against the Lagrange-type polynomials vanishing at all but one occurring node.
*
  * 5.25: The subscheme theorem
  * Verified
  * A design of degree s and strength at least 2s - 2 in a Q-polynomial scheme carries an association scheme with the s classes occurring in it. The proof uses orthogonal idempotents built from the characteristic matrices instead of completing an orthogonal matrix.
*
  * 5.26: Eigenmatrix of the subscheme
  * Verified
  * For s at least 1, the idempotents J0 to Js are the nonzero orthogonal idempotents summing to I that span the subscheme algebra, and their expansions give Q prime: Phi at the nodes for k below s, and the annihilator minus the Wilson polynomial for k = s.
:::

# Original Chapter 6

:::table +header (align := left)
*
  * Result
  * Status
  * Current scope
*
  * 6.1: Annihilator duality
  * Verified
  * For every finite Abelian group with an inner product: Y perp perp = Y, and Y perp is isomorphic to X/Y. The proof identifies Y perp with the character group of X/Y and uses that a finite Abelian group is isomorphic to its character group (structure theorem plus self-duality of ZMod n, from Mathlib). The natural product on F to the n is such an inner product, which gives the coding statement, together with the counting form of the cardinality identity.
*
  * 6.2: Character sums over a subgroup
  * Verified
  * Both subgroup-character-sum cases are proved, using mathlib character orthogonality.
*
  * 6.3: MacWilliams identities
  * Verified
  * The weight distribution of the dual code: |Y| times the number of dual words of weight k equals the sum over i of A(i) K(k, i), for every additive code Y and any inner product on the alphabet.
*
  * 6.4: Parameters of dual additive codes
  * Verified
  * Both halves, for additive codes over an Abelian group with an inner product. The external distance of Y equals the degree of the dual code. The strength half is stated for every tau: Y is a design for 1, ..., tau if and only if every nonzero dual word has weight greater than tau, which is equivalent to maximum strength = dual minimum distance - 1.
*
  * 6.5: Perfect codes and additive tight designs
  * Verified
  * An additive code of strength 2e and degree e has a dual code whose distinct words are at distance greater than 2e and which covers every word within distance e, that is, a perfect code of order e. The proof combines Corollary 6.4, Theorem 6.1 and Theorem 5.10 for the metric Hamming scheme.
*
  * 6.6: Perfect additive-code classification
  * Partial
  * Partial. Proved: Lenstra's step (the alphabet of a perfect additive code of order 1 <= e < n has prime-power size q = p^m), the ternary and binary Golay codes are perfect, Lloyd's theorem with the product identities, the full binary case ((n, e) = (23, 3)), and nonexistence for q >= 3 with e >= p. The full classification is proved conditionally: the remaining arithmetic case q >= 3, e < p (Tietavainen and van Lint) is an explicit hypothesis, SmallOrderClassification. Not yet formalized: that hypothesis and Pless's uniqueness of the Golay codes.
*
  * 6.7: Coset diagonalization
  * Verified
  * For an additive code over any Abelian alphabet with an inner product and any function of the weight: each character column is an eigenvector with eigenvalue the character sum of Corollary 6.8, and the weight matrix equals the inverse code size times the sum over one representative per coset of the dual, which is (6.13).
*
  * 6.8: Coset weight-distribution identity
  * Verified
  * Proved for an arbitrary function of the weight, which covers every polynomial of degree at most n, together with the explicit identity of the remark following the corollary.
*
  * 6.9: Dimensions of the restricted span and algebra
  * Verified
  * Both parts, with the span and the algebra taken over the complex numbers. (i) The span of the restricted adjacency matrices has dimension s + 1, equal to the rank of the distribution matrix of the dual code, because its columns span the same space as the eigenvalue functions. (ii) The algebra they generate is isomorphic to the algebra generated by the eigenvalue functions, which by interpolation is the algebra of functions constant on the fibres; its dimension is the number of distinct coset weight distributions, that is the number of distinct rows.
*
  * 6.10: Criterion for a restricted scheme
  * Verified
  * For an additive code over any Abelian alphabet with an inner product: the restriction of the Hamming distance relations is an association scheme if and only if the cosets of the dual code have exactly as many distinct weight distributions as the code has weights.
*
  * 6.11: Duality of restricted and coset schemes
  * Verified
  * If the restriction of the Hamming scheme to an additive code is an association scheme, then the cosets of the dual code, related by the weight distribution of their difference, form an association scheme. Its eigenvalues on the characters of the code satisfy P times P prime equal to the size of the code times the identity, so P prime is Q: it is the dual scheme. The general duality of Theorem 2.8 is not used.
*
  * 6.12: Covering radius as characteristic-matrix rank
  * Verified
  * The rows of the character matrix restricted to words of weight at most k are linearly independent if and only if every word is within distance k of the dual code; so the least such k is the covering radius of the dual code.
:::

# What completion requires

Each pending result needs a mathematical statement, a proof accepted by Lean,
and an explicit correspondence to the original hypotheses. Theorem 2.2 holds
over the complex numbers for all commutative schemes. The ledger distinguishes
the complex results from those proved for symmetric schemes only.

Historical conjectures are not entered as theorems. The known numerical discrepancy
on printed page 50 is treated by a separately checked rational certificate.

# Proof policy

The library uses ordinary Lean kernel checking and standard foundational axioms only.
The audit rejects project-defined axioms, `sorryAx`, and computational proof oracles.
An unproved theorem is recorded in this ledger instead of being admitted into Lean.
