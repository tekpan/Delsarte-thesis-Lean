import VersoManual
import DelsarteBook.References
import DelsarteBook.AssociationSchemes
import DelsarteBook.Distributions
import DelsarteBook.Bounds
import DelsarteBook.Codes
import DelsarteBook.Characters
import DelsarteBook.Polynomials
import DelsarteBook.Certificates
import DelsarteBook.Status

open Verso.Genre Manual InlineLean
open DelsarteBook

#doc (Manual) "Delsarte's Association Schemes and Coding Theory" =>
%%%
shortTitle := "Delsarte"
authors := ["Delsarte formalization project"]
%%%

An English Verso textbook accompanying {citet delsarteThesis}[].
The textbook and its mathematical library use Lean 4.35.0, Verso 4.35.0,
and mathlib 4.35.0, with exact dependency revisions recorded in the Lake manifest.

*Work in progress. The thesis is not yet fully formalized.*
Checked results refer to actual Lean declarations with proofs. Partial results
state their extra hypotheses explicitly. Pending results appear in the
coverage chapter, without `sorry`, new axioms, or unproved declaration stubs.
The earlier prose proof companion is a reading aid, not formal evidence.

# How to read this textbook

Read {ref "association-schemes"}[the combinatorial foundations] first,
then {ref "distributions"}[subset distributions] and
{ref "linear-programming"}[the certificate bound].
{ref "codes"}[Hamming codes] and {ref "characters"}[characters] provide
independent geometric and algebraic developments.
{ref "certificates"}[The exact numerical certificate] illustrates the
difference between a specified finite matrix and a proved eigenmatrix formula.

Every displayed declaration is loaded from the checked mathematical library.
The Lean example blocks are elaborated when the textbook is built.
The coverage chapter distinguishes a complete original theorem from a proved
special case or a theorem that assumes spectral data as explicit input.

{include 1 DelsarteBook.AssociationSchemes}
{include 1 DelsarteBook.Distributions}
{include 1 DelsarteBook.Bounds}
{include 1 DelsarteBook.Codes}
{include 1 DelsarteBook.Characters}
{include 1 DelsarteBook.Polynomials}
{include 1 DelsarteBook.Certificates}
{include 1 DelsarteBook.Status}

# Index
%%%
number := false
tag := "index"
%%%
{theIndex}
