module
public import Delsarte.Hamming.CosetScheme
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

/-!
# Duality of translation schemes (original Theorem 2.9)

Let `S` be an association scheme on a finite Abelian group `X` that is invariant
under translation. Every character `χ` of `X` is a common eigenvector of the
adjacency matrices: class `i` acts by `λ_i(χ) = Σ_{u ∈ X_i} χ(u)`, where `X_i` is
the set of `i`-th associates of `0`. Since `S` is a scheme, the span of the `λ_i` is
an algebra, so the eigenvalue vectors `(λ_i(χ))_i` take exactly `n + 1` values. Their
fibres are the eigenspaces.

The dual relations live on the characters: `χ` and `ψ` are related according to the
eigenspace containing `ψ - χ`. Now the evaluation vectors `χ ↦ χ(x)` are common
eigenvectors, with eigenvalues `μ_v(x) = Σ_{φ ∈ v} φ(x)`. Writing the indicator of
`v` as `Σ_i α_i λ_i`, a Fourier computation gives `μ_v(x) = |X| α_i` for `x` in
relation `i` with `0`. So `μ` takes at most `n + 1` values, and the interpolation
criterion makes the dual relations a scheme (**Theorem 2.9**). The same identity
reads `P P' = |X| I`, that is `P' = Q` and `Q' = P` as in (2.39).

The thesis identifies the character group with `X` through a symmetric pairing;
here the dual scheme is stated directly on the characters.
-/

open Finset Matrix

namespace Delsarte.AssociationScheme.Translation

variable {X I : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype I]
  [DecidableEq I] [Zero I]
variable (S : AssociationScheme X I)

/-- A scheme on an Abelian group is invariant under translation (2.43). -/
def IsTranslationInvariant : Prop := ∀ x y z, S.relation (x + z) (y + z) = S.relation x y

/-- The eigenvalue of the adjacency matrix of class `i` on the character `χ`:
`λ_i(χ) = Σ_{u ∈ X_i} χ(u)`, where `X_i` is the set of `i`-th associates of `0`. -/
noncomputable def lam (i : I) (χ : AddChar X ℂ) : ℂ :=
  ∑ u, (if S.relation 0 u = i then 1 else 0) * χ u

/-- The character vectors `χ ↦ (χ(x))_x`. -/
def charVec (χ : AddChar X ℂ) (x : X) : ℂ := χ x

variable {S}

theorem relation_sub (hT : IsTranslationInvariant S) (x y : X) :
    S.relation x y = S.relation 0 (y - x) := by
  have := hT x y (-x)
  rw [add_neg_cancel, ← sub_eq_add_neg] at this
  exact this.symm

/-- The characters span all functions on `X`. -/
theorem spans_charVec : CommonEigen.Spans (charVec (X := X)) := by
  intro q
  refine ⟨fun χ => (Fintype.card X : ℂ)⁻¹ * χ (-q), fun p => ?_⟩
  have h := AddChar.sum_apply_eq_ite (p - q)
  have : ∑ χ : AddChar X ℂ, (Fintype.card X : ℂ)⁻¹ * χ (-q) * charVec χ p =
      (Fintype.card X : ℂ)⁻¹ * ∑ χ : AddChar X ℂ, χ (p - q) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun χ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, charVec]; ring
  rw [this, h]
  by_cases hpq : p = q
  · simp [hpq]
  · simp [hpq, sub_eq_zero]

/-- **Theorem 2.9, eigenvectors.** For a translation-invariant scheme, every
character is an eigenvector of the adjacency matrix of class `i`, with eigenvalue
`λ_i(χ)`. -/
theorem acts_relAdj (hT : IsTranslationInvariant S) (i : I) :
    CommonEigen.ActsOn charVec ((relAdj S.relation i).map (↑)) (lam S i) := by
  intro χ x
  have : ∑ y, (relAdj S.relation i).map ((↑) : ℝ → ℂ) x y * charVec χ y =
      χ x * ∑ y, (if S.relation 0 (y - x) = i then 1 else 0) * χ (y - x) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun y => ?_
    simp only [Matrix.map_apply, relAdj, charVec, relation_sub hT x y]
    rw [show χ y = χ x * χ (y - x) by rw [← AddChar.map_add_eq_mul, add_sub_cancel]]
    split_ifs <;> simp
  rw [this, mul_comm]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => rfl


omit [Fintype X] [DecidableEq X] in
theorem charVec_zero (χ : AddChar X ℂ) : charVec χ 0 = 1 := AddChar.map_zero_eq_one χ

/-- The diagonal class acts as the identity: `λ_0 = 1`. -/
theorem lam_zero : lam S 0 = 1 := by
  funext χ
  simp only [lam, Pi.one_apply]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro u _ hu
    have : S.relation 0 u ≠ 0 := fun h => hu ((S.diagonal 0 u).mp h).symm
    simp [this]
  · simp

theorem meets_zero (hT : IsTranslationInvariant S) (i : I) : ∃ p, S.relation p 0 = i := by
  obtain ⟨x, y, h⟩ := S.nonempty_relation i
  refine ⟨x - y, ?_⟩
  rw [relation_sub hT] at h ⊢
  rw [← h]; congr 1; abel

/-- The eigenvalue functions `λ_i` are linearly independent. -/
theorem lam_linearIndependent (hT : IsTranslationInvariant S) :
    LinearIndependent ℂ (lam S) :=
  CommonEigen.linearIndependent spans_charVec S.relation (acts_relAdj hT) (meets_zero hT)

/-- Since `S` is a scheme, the functions `λ_i` span an algebra, so the eigenvalue
vectors `(λ_i(χ))_i` take exactly as many values as there are classes. -/
theorem natCard_range_lam (hT : IsTranslationInvariant S) :
    Nat.card (Set.range fun χ i => lam S i χ) = Fintype.card I := by
  have hmul := (CommonEigen.isScheme_iff spans_charVec charVec_zero S.relation
    (acts_relAdj hT) S.nonempty_relation S.diagonal S.inverse S.reverse).mp ⟨S, rfl⟩
  exact (FunctionAlgebra.mul_mem_span_iff_card _ (lam_linearIndependent hT) 0
    lam_zero).mp hmul


section Dual
open scoped Classical

variable (S)

/-- The relation indices of the dual scheme: the distinct eigenvalue vectors
`(λ_i(χ))_i`, that is, the eigenspaces of the Bose-Mesner algebra. -/
noncomputable def DualClass : Type _ := Set.range fun (χ : AddChar X ℂ) (i : I) => lam S i χ

noncomputable instance : Fintype (DualClass S) :=
  have : Finite (DualClass S) := (Set.finite_range _).to_subtype
  Fintype.ofFinite _
noncomputable instance : DecidableEq (DualClass S) := Classical.decEq _
noncomputable instance : Zero (DualClass S) := ⟨⟨_, 0, rfl⟩⟩

/-- The eigenspace containing a character. -/
noncomputable def dualClass (χ : AddChar X ℂ) : DualClass S := ⟨_, χ, rfl⟩

/-- **The dual relations of Theorem 2.9.** Two characters `χ, ψ` are related
according to the eigenspace containing `ψ - χ`. -/
noncomputable def dualRel (χ ψ : AddChar X ℂ) : DualClass S := dualClass S (ψ - χ)

/-- The evaluation vectors `χ ↦ χ(x)` on the characters. -/
def evalVec (x : X) (χ : AddChar X ℂ) : ℂ := χ x

/-- The eigenvalue of the dual class `v` on the evaluation vector at `x`:
`μ_v(x) = Σ_{φ ∈ v} φ(x)`. -/
noncomputable def mu (v : DualClass S) (x : X) : ℂ :=
  ∑ φ : AddChar X ℂ, (if dualClass S φ = v then 1 else 0) * φ x

variable {S}

/-- The dual relations are translation invariant. -/
theorem dualRel_add (χ ψ θ : AddChar X ℂ) : dualRel S (χ + θ) (ψ + θ) = dualRel S χ ψ := by
  simp only [dualRel, add_sub_add_right_eq_sub]

omit [Fintype X] [DecidableEq X] in
theorem evalVec_zero (x : X) : evalVec x (0 : AddChar X ℂ) = 1 := rfl

omit [DecidableEq X] in
/-- The evaluation vectors span all functions on the characters. -/
theorem spans_evalVec : CommonEigen.Spans (evalVec (X := X)) := by
  intro ψ
  refine ⟨fun x => (Fintype.card X : ℂ)⁻¹ * ψ (-x), fun χ => ?_⟩
  have h := AddChar.sum_eq_ite (χ - ψ)
  have : ∑ x : X, (Fintype.card X : ℂ)⁻¹ * ψ (-x) * evalVec x χ =
      (Fintype.card X : ℂ)⁻¹ * ∑ x : X, (χ - ψ) x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun x => ?_
    rw [AddChar.sub_apply, evalVec]; ring
  rw [this, h]
  by_cases hχ : χ = ψ
  · simp [hχ]
  · simp [hχ, sub_eq_zero]

/-- **Theorem 2.9, eigenvectors of the dual.** The adjacency matrix of the dual
class `v` acts on the evaluation vector at `x` by `μ_v(x)`. -/
theorem acts_dualRel (v : DualClass S) :
    CommonEigen.ActsOn evalVec ((relAdj (dualRel S) v).map (↑)) (mu S v) := by
  intro x χ
  have : ∑ ψ, (relAdj (dualRel S) v).map ((↑) : ℝ → ℂ) χ ψ * evalVec x ψ =
      χ x * ∑ ψ : AddChar X ℂ, (if dualClass S (ψ - χ) = v then 1 else 0) * (ψ - χ) x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun ψ => ?_
    simp only [Matrix.map_apply, relAdj, dualRel, evalVec]
    rw [show ψ x = χ x * (ψ - χ) x by
      rw [AddChar.sub_apply, ← mul_assoc, mul_comm (χ x), mul_assoc, ← AddChar.map_add_eq_mul,
        add_neg_cancel, AddChar.map_zero_eq_one, mul_one]]
    by_cases h : dualClass S (ψ - χ) = v <;> simp [h]
  rw [this, mul_comm]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight χ) _ _ fun ψ => rfl

/-- `Σ_i λ_i(φ) = Σ_u φ(u)`. -/
theorem sum_lam (φ : AddChar X ℂ) : ∑ i, lam S i φ = ∑ u, φ u := by
  simp only [lam]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun u => ?_
  rw [← Finset.sum_mul]
  simp

/-- Only the trivial character has the eigenvalue vector of the trivial character. -/
theorem dualClass_eq_zero_iff (φ : AddChar X ℂ) : dualClass S φ = 0 ↔ φ = 0 := by
  constructor
  · intro h
    have h1 : (fun i => lam S i φ) = (fun i => lam S i 0) := congrArg Subtype.val h
    have h2 := sum_lam (S := S) φ
    have h3 := sum_lam (S := S) (0 : AddChar X ℂ)
    rw [show ∑ i, lam S i φ = ∑ i, lam S i 0 from by rw [h1]] at h2
    rw [h3, AddChar.sum_eq_ite, AddChar.sum_eq_ite] at h2
    by_contra hφ
    simp only [hφ, ↓reduceIte] at h2
    exact (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := X))) h2
  · rintro rfl; rfl

/-- The eigenvalues of `-φ` are those of `φ` read through the inverse relation. -/
theorem lam_neg (hT : IsTranslationInvariant S) (φ : AddChar X ℂ) (i : I) :
    lam S i (-φ) = ∑ j, (if S.inverse j = i then 1 else 0) * lam S j φ := by
  have hr : ∀ u, S.relation 0 (-u) = S.inverse (S.relation 0 u) := by
    intro u
    rw [← S.reverse, relation_sub hT u 0, zero_sub]
  calc lam S i (-φ) = ∑ u, (if S.relation 0 (-u) = i then 1 else 0) * φ u :=
        Fintype.sum_equiv (Equiv.neg X) _ _ fun u => by simp
    _ = ∑ u, ∑ j, (if S.inverse j = i then 1 else 0) *
          ((if S.relation 0 u = j then 1 else 0) * φ u) := by
        refine Fintype.sum_congr _ _ fun u => ?_
        rw [hr, Finset.sum_eq_single (S.relation 0 u)]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · simp
    _ = _ := by
        rw [Finset.sum_comm]
        simp only [lam, Finset.mul_sum]

variable (hT : IsTranslationInvariant S)
include hT

/-- Negating characters permutes the dual classes. -/
theorem dualClass_neg_eq {φ φ' : AddChar X ℂ} (h : dualClass S φ = dualClass S φ') :
    dualClass S (-φ) = dualClass S (-φ') := by
  have h1 : (fun i => lam S i φ) = (fun i => lam S i φ') := congrArg Subtype.val h
  refine Subtype.ext (funext fun i => ?_)
  change lam S i (-φ) = lam S i (-φ')
  rw [lam_neg hT, lam_neg hT]
  simp only [fun j => congrFun h1 j]

omit hT in
variable (S) in
/-- The inverse of a dual class. -/
noncomputable def dualInv (v : DualClass S) : DualClass S := dualClass S (-v.2.choose)

theorem dualRel_props :
    (∀ v, ∃ p, dualRel S p 0 = v) ∧ (∀ χ ψ, dualRel S χ ψ = 0 ↔ χ = ψ) ∧
      ∀ χ ψ, dualRel S ψ χ = dualInv S (dualRel S χ ψ) := by
  refine ⟨fun v => ?_, fun χ ψ => ?_, fun χ ψ => ?_⟩
  · obtain ⟨φ, hφ⟩ := v.2
    refine ⟨-φ, ?_⟩
    simp only [dualRel, zero_sub, neg_neg]
    exact Subtype.ext hφ
  · rw [dualRel, dualClass_eq_zero_iff, sub_eq_zero, eq_comm]
  · simp only [dualRel, dualInv]
    rw [show χ - ψ = -(ψ - χ) by abel]
    apply dualClass_neg_eq hT
    exact Subtype.ext (dualClass S (ψ - χ)).2.choose_spec.symm

/-- **Theorem 2.9, criterion.** The dual relations on the characters form an
association scheme exactly when the functions `μ_v` span an algebra. -/
theorem isScheme_iff_mu :
    (∃ S' : AssociationScheme (AddChar X ℂ) (DualClass S), S'.relation = dualRel S) ↔
      ∀ u v, mu S u * mu S v ∈ Submodule.span ℂ (Set.range (mu S)) := by
  obtain ⟨hmeet, hdiag, hrev⟩ := dualRel_props hT
  exact CommonEigen.isScheme_iff spans_evalVec evalVec_zero (dualRel S) acts_dualRel
    (fun v => (hmeet v).imp fun p hp => ⟨0, hp⟩) hdiag (dualInv S) hrev

/-- The functions `μ_v` are linearly independent. -/
theorem mu_linearIndependent : LinearIndependent ℂ (mu S) :=
  CommonEigen.linearIndependent spans_evalVec (dualRel S) acts_dualRel (dualRel_props hT).1

omit hT in
/-- The diagonal dual class acts as the identity: `μ_0 = 1`. -/
theorem mu_zero : mu S 0 = 1 := by
  funext x
  simp only [mu, Pi.one_apply]
  rw [Finset.sum_eq_single 0]
  · simp [show dualClass S 0 = 0 from rfl]
  · intro φ _ hφ
    have : dualClass S φ ≠ 0 := fun h => hφ ((dualClass_eq_zero_iff φ).mp h)
    simp [this]
  · simp

/-- **Theorem 2.9, the eigenvalues.** Each dual class indicator is a combination
`Σ_i α_i λ_i`, and `μ_v(x) = |X| α_i` for `x` in relation `i` with `0`. -/
theorem exists_coeff (v : DualClass S) : ∃ α : I → ℂ,
    (∀ φ, (if dualClass S φ = v then (1 : ℂ) else 0) = ∑ i, α i * lam S i φ) ∧
      ∀ x, mu S v x = (Fintype.card X : ℂ) * α (S.relation x 0) := by
  let g : AddChar X ℂ → ℂ := fun φ => if dualClass S φ = v then 1 else 0
  have hg : ∀ φ φ', (fun i => lam S i φ) = (fun i => lam S i φ') → g φ = g φ' := by
    intro φ φ' h
    have : dualClass S φ = dualClass S φ' := Subtype.ext h
    simp only [g, this]
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (FunctionAlgebra.mem_span_of_card _ (lam_linearIndependent hT) (natCard_range_lam hT) g hg)
  have hgx : ∀ φ, g φ = ∑ i, α i * lam S i φ := by
    intro φ; rw [← hα]; simp [Finset.sum_apply]
  refine ⟨α, hgx, fun x => ?_⟩
  have hF : ∀ i, ∑ φ : AddChar X ℂ, lam S i φ * φ x =
      (Fintype.card X : ℂ) * if S.relation x 0 = i then 1 else 0 := by
    intro i
    simp only [lam, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ u, ∑ φ : AddChar X ℂ, (if S.relation 0 u = i then (1 : ℂ) else 0) * φ u * φ x =
        (if S.relation 0 u = i then 1 else 0) *
          (if u + x = 0 then (Fintype.card X : ℂ) else 0) := by
      intro u
      rw [← AddChar.sum_apply_eq_ite, Finset.mul_sum]
      refine Fintype.sum_congr _ _ fun φ => ?_
      rw [AddChar.map_add_eq_mul]; ring
    simp only [this]
    rw [Finset.sum_eq_single (-x)]
    · rw [relation_sub hT x 0, zero_sub]; simp [mul_comm]
    · intro u _ hu
      have : u + x ≠ 0 := fun h => hu (eq_neg_of_add_eq_zero_left h)
      simp [this]
    · simp
  calc mu S v x = ∑ φ, g φ * φ x := rfl
    _ = ∑ i, α i * ∑ φ : AddChar X ℂ, lam S i φ * φ x := by
        simp only [hgx, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun φ => by ring
    _ = _ := by
        simp only [hF]
        rw [Finset.sum_eq_single (S.relation x 0)]
        · simp; ring
        · intro i _ hi; simp [Ne.symm hi]
        · simp

/-- **Original Theorem 2.9.** A translation-invariant association scheme on a finite
Abelian group `X` has a dual: on the characters of `X`, relating `χ` and `ψ` by the
eigenspace containing `ψ - χ` gives an association scheme, again translation
invariant (`dualRel_add`). -/
theorem dual_isScheme :
    ∃ S' : AssociationScheme (AddChar X ℂ) (DualClass S), S'.relation = dualRel S := by
  rw [isScheme_iff_mu hT, FunctionAlgebra.mul_mem_span_iff_card _ (mu_linearIndependent hT) 0
    mu_zero]
  refine le_antisymm ?_ (FunctionAlgebra.card_le_natCard_range _ (mu_linearIndependent hT))
  choose α _ hα using fun v => exists_coeff hT v
  let G : I → DualClass S → ℂ := fun i v => (Fintype.card X : ℂ) * α v i
  have hsub : (Set.range fun (x : X) v => mu S v x) ⊆ Set.range G := by
    rintro _ ⟨x, rfl⟩
    exact ⟨S.relation x 0, funext fun v => (hα v x).symm⟩
  have hc1 := Nat.card_mono (Set.finite_range G) hsub
  have hc2 := Finite.card_range_le G
  have hc3 := natCard_range_lam hT
  have hc4 : Fintype.card (DualClass S) = Nat.card (Set.range fun χ i => lam S i χ) :=
    Nat.card_eq_fintype_card.symm
  have hc5 : Nat.card I = Fintype.card I := Nat.card_eq_fintype_card
  omega

/-- **Theorem 2.9, duality of the eigenmatrices.** With `x_i` any point in relation
`i` with `0`, `Σ_i λ_i(φ) μ_v(x_i) = |X| [φ ∈ v]`. The first eigenmatrix `P` of `S`
(rows indexed by eigenspaces, `P(v, i) = λ_i(v)`) and that of the dual
(`P'(i, v) = μ_v(x_i)`) satisfy `P P' = |X| I`, that is `P' = Q`. -/
theorem sum_lam_mul_mu (v : DualClass S) (xi : I → X) (hxi : ∀ i, S.relation (xi i) 0 = i)
    (φ : AddChar X ℂ) :
    ∑ i, lam S i φ * mu S v (xi i) =
      (Fintype.card X : ℂ) * if dualClass S φ = v then 1 else 0 := by
  obtain ⟨α, hg, hμ⟩ := exists_coeff hT v
  rw [hg φ, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun i => by rw [hμ, hxi]; ring

end Dual

end Delsarte.AssociationScheme.Translation
