import VersoManual
import Delsarte.Code.Hamming
open Verso.Genre Manual InlineLean

#doc (Manual) "Codes in Hamming space" =>
%%%
tag := "codes"
%%%

The ambient words are functions from a finite coordinate type to a finite
alphabet. The distance is mathlib's existing `hammingDist`; a second,
unrelated distance definition is not introduced.

# Balls and minimum distance

{docstring Delsarte.Code.ball}
{docstring Delsarte.Code.Separated}
{docstring Delsarte.Code.mem_ball}
{docstring Delsarte.Code.center_mem_ball}

# The sphere-packing argument

{docstring Delsarte.Code.balls_disjoint}
{docstring Delsarte.Code.packing_disjoint}
{docstring Delsarte.Code.packing_bound}

The last statement sums the actual cardinalities of the disjoint balls.
A separate formula for the volume of a Hamming ball is still required to
obtain the familiar closed binomial expression. (The number of words at distance
exactly $`i` from a given word is the valency $`\binom{n}{i}(q-1)^i`, proved in
{ref "hamming"}[the Hamming chapter].) The Lloyd polynomial and
perfect-code classification are not consequences of disjointness alone and
remain pending.

# Singleton's bound by puncturing

{docstring Delsarte.Code.projection_card_bound}
{docstring Delsarte.Code.singleton_bound}

Retain a coordinate set whose complement is smaller than the prescribed
minimum distance. If two codewords agree on every retained coordinate,
the support of their difference is contained in that complement.
The Hamming distance is therefore too small for the two codewords to be
distinct. The retained-coordinate projection is injective, and finite
cardinality gives the displayed bound.

The retained coordinate set is explicit in the theorem, so the same proof
works for any chosen puncturing positions. The extremal orthogonal-array
characterization of Singleton equality remains pending.
