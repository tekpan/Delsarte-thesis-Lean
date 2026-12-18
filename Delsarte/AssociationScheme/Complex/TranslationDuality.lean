module
public import Delsarte.AssociationScheme.Complex.MatrixPartitions
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

/-!
# Duality of translation schemes through the primitive idempotents (Theorem 2.9)

This complements `TranslationDuality.lean` (namespace `Translation`), which builds
the dual from the eigenvalue functions of the characters. Here the dual is built from
the primitive idempotents of `ComplexCanonicalSpectralData`, which identifies its
intersection numbers with the Krein parameters and its second eigenmatrix with `P`.

A scheme on a finite abelian group `G` is a *translation scheme* if its relations are
invariant under translation: `r(x + z, y + z) = r(x, y)`. Every character
`α : G → ℂ` is then a common eigenvector of the adjacency matrices, with eigenvalue
`λ_i(α) = ∑_{r(0, z) = i} α(z)`, so it lies in exactly one eigenspace `E_j`; call `j`
the class `κ(α)` of `α`. The characters in class `j` give the entries of `E_j`:
`Q_j(r(x, y)) = ∑_{κ(α) = j} α(x) α(-y)`.

The *dual scheme* lives on the character group `Ĝ`, with relation
`r*(χ, ψ) = κ(ψ - χ)`. We prove that it is an association scheme (a translation scheme
on `Ĝ`) whose intersection numbers are the Krein parameters of the original scheme,
and that its eigenmatrices are swapped: `P* = Q` and `Q* = P`. Concretely, for
`x ∈ G` the evaluation vector `ê_x = (χ(x))_χ` is an eigenvector of the dual adjacency
matrix `D*_a` with eigenvalue `Q_a(r(x, 0))`, and the projections
`E*_i = |G|⁻¹ ∑_{r(x,0) = i} ê_x ê_xᴴ` satisfy `|G| E*_i = ∑_a P_i(a) D*_a`.
These are orthogonal idempotents summing to the identity.
-/

namespace Delsarte.AssociationScheme
open Finset Matrix
noncomputable section

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype I] [DecidableEq I] [Zero I]

/-- A translation scheme on a finite abelian group: relations are invariant under
translation. -/
def IsTranslation (S : AssociationScheme G I) : Prop :=
  ∀ x y z, S.relation (x + z) (y + z) = S.relation x y

variable {S : AssociationScheme G I}

/-- The eigenvalue `λ_i(α) = ∑_{r(0,z) = i} α(z)` of a character. -/
def charEigenvalue (S : AssociationScheme G I) (α : AddChar G ℂ) (i : I) : ℂ :=
  ∑ z ∈ univ.filter (fun z => S.relation 0 z = i), α z

theorem IsTranslation.relation_add (hT : S.IsTranslation) (x z : G) :
    S.relation x (x + z) = S.relation 0 z := by
  have h := hT 0 z x
  rwa [zero_add, add_comm z x] at h

theorem IsTranslation.relation_zero_neg (hT : S.IsTranslation) (w : G) :
    S.relation 0 (-w) = S.relation w 0 := by
  have h := hT 0 (-w) w
  rwa [zero_add, neg_add_cancel, eq_comm] at h

/-- Every character is a common eigenvector of the adjacency matrices of a
translation scheme. -/
theorem adjacency_mulVec_char (hT : S.IsTranslation) (α : AddChar G ℂ) (i : I) :
    S.adjacency ℂ i *ᵥ ⇑α = S.charEigenvalue α i • ⇑α := by
  ext x
  simp only [Matrix.mulVec, dotProduct, adjacency, ite_mul, one_mul, zero_mul,
    Pi.smul_apply, smul_eq_mul, charEigenvalue, Finset.sum_filter]
  rw [← Fintype.sum_equiv (Equiv.addLeft x) (fun z => if S.relation x (x + z) = i then
    α (x + z) else 0) _ (fun _ => rfl)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hT.relation_add, AddChar.map_add_eq_mul]
  split_ifs <;> ring

/-- The eigenvalue of the trivial character is the valency. -/
theorem charEigenvalue_zero (i : I) : S.charEigenvalue 0 i = S.valency i := by
  simp [charEigenvalue, ← S.valency_count i 0]

/-- The eigenvalues of `-α` are those of `α` on the inverse relations. -/
theorem charEigenvalue_neg (hT : S.IsTranslation) (α : AddChar G ℂ) (i : I) :
    S.charEigenvalue (-α) i = S.charEigenvalue α (S.inverse i) := by
  simp only [charEigenvalue, AddChar.neg_apply, Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun z => ?_
  simp only [Equiv.neg_apply]
  rw [hT.relation_zero_neg, S.reverse 0 z]
  have hinj : S.inverse (S.relation 0 z) = S.inverse i ↔ S.relation 0 z = i :=
    ⟨fun h => by simpa [S.inverse_inverse] using congrArg S.inverse h, fun h => by rw [h]⟩
  simp only [hinj]

/-- The sum of the eigenvalues of a character over all relations is its character sum. -/
theorem sum_charEigenvalue (α : AddChar G ℂ) : ∑ i, S.charEigenvalue α i = ∑ z, α z := by
  simp only [charEigenvalue]
  exact Finset.sum_fiberwise _ _ _

/-- The character table as a matrix: rows are characters, columns are points. -/
def charMatrix (G : Type*) [AddCommGroup G] [Fintype G] : Matrix (AddChar G ℂ) G ℂ :=
  fun χ x => χ x

/-- Character orthogonality on the dual side: `∑_χ χ(x) χ(-y) = |G| δ_{x,y}`. -/
theorem sum_char_mul_char_neg (x y : G) :
    ∑ χ : AddChar G ℂ, χ x * χ (-y) = if x = y then (Fintype.card G : ℂ) else 0 := by
  have h : ∑ χ : AddChar G ℂ, χ x * χ (-y) = ∑ χ : AddChar G ℂ, χ (x - y) :=
    Finset.sum_congr rfl fun χ _ => by rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
  rw [h, AddChar.sum_apply_eq_ite]
  by_cases hxy : x = y <;> simp [hxy, sub_eq_zero]

omit [DecidableEq G] in
theorem card_addChar : (Fintype.card (AddChar G ℂ) : ℂ) = Fintype.card G := by
  rw [AddChar.card_eq]

/-- The character table is a complex orthogonal matrix: `Hᴴ H = |G| I`. -/
theorem charMatrix_conjTranspose_mul :
    (charMatrix G)ᴴ * charMatrix G = (Fintype.card (AddChar G ℂ) : ℂ) • (1 : Matrix G G ℂ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, charMatrix, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, card_addChar]
  have h : ∑ χ : AddChar G ℂ, star (χ x) * χ y = ∑ χ : AddChar G ℂ, χ y * χ (-x) :=
    Finset.sum_congr rfl fun χ _ => by
      rw [AddChar.map_neg_eq_conj, mul_comm]; rfl
  rw [h, sum_char_mul_char_neg]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

omit [DecidableEq G] in
/-- The character table is a complex orthogonal matrix: `H Hᴴ = |G| I`. -/
theorem charMatrix_mul_conjTranspose :
    charMatrix G * (charMatrix G)ᴴ =
      (Fintype.card (AddChar G ℂ) : ℂ) • (1 : Matrix (AddChar G ℂ) (AddChar G ℂ) ℂ) := by
  classical
  ext χ ψ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, charMatrix, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, card_addChar]
  have h : ∑ x, χ x * star (ψ x) = ∑ x, (χ - ψ) x :=
    Finset.sum_congr rfl fun x _ => by
      rw [AddChar.sub_apply, AddChar.map_neg_eq_conj]; rfl
  rw [h, AddChar.sum_eq_ite]
  by_cases hχψ : χ = ψ
  · subst hχψ; simp
  · simp [hχψ, sub_eq_zero]

/-- The dual projections `E*_i = |G|⁻¹ ∑_{r(x,0) = i} ê_x ê_xᴴ`: the block idempotents
of the character table, with the columns partitioned by `x ↦ r(x, 0)`. -/
def dualProjection (S : AssociationScheme G I) (i : I) :
    Matrix (AddChar G ℂ) (AddChar G ℂ) ℂ :=
  ComplexMatrixPartition.blockIdem (charMatrix G) (fun x => S.relation x 0) i

theorem dualProjection_apply (i : I) (χ ψ : AddChar G ℂ) :
    S.dualProjection i χ ψ = (Fintype.card G : ℂ)⁻¹ *
      ∑ x ∈ univ.filter (fun x => S.relation x 0 = i), χ x * ψ (-x) := by
  simp only [dualProjection, ComplexMatrixPartition.blockIdem, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, charMatrix,
    smul_eq_mul, card_addChar, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [AddChar.map_neg_eq_conj]
  rfl

omit [DecidableEq G] in
theorem card_addChar_ne_zero : (Fintype.card (AddChar G ℂ) : ℂ) ≠ 0 := by
  rw [card_addChar]
  have : Nonempty G := ⟨0⟩
  exact_mod_cast Fintype.card_ne_zero

/-- The dual projections are orthogonal idempotents. -/
theorem dualProjection_mul (i j : I) :
    S.dualProjection i * S.dualProjection j =
      if i = j then S.dualProjection i else 0 :=
  ComplexMatrixPartition.blockIdem_mul _ charMatrix_conjTranspose_mul card_addChar_ne_zero i j

/-- The dual projections sum to the identity. -/
theorem sum_dualProjection : ∑ i, S.dualProjection i = 1 :=
  ComplexMatrixPartition.sum_blockIdem _ charMatrix_mul_conjTranspose card_addChar_ne_zero

namespace ComplexCanonicalSpectralData
variable (D : S.ComplexCanonicalSpectralData)

omit [AddCommGroup G] in
/-- Distinct primitive idempotents have distinct rows of `P`. -/
theorem P_row_injective {k l : I} (h : ∀ i, D.P k i = D.P l i) : k = l := by
  have hX := S.card_ne_zero_complex
  have h1 := congrFun (congrFun D.P_mul_Q k) k
  have h2 := congrFun (congrFun D.P_mul_Q l) k
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1 h2
  simp only [h] at h1
  rw [h1] at h2
  by_contra hkl
  simp [hX, Ne.symm hkl] at h2

/-- The action of `E_k` on a character: `D_i E_k α = λ_i(α) E_k α`. -/
theorem adjacency_mulVec_projection_char (hT : S.IsTranslation) (α : AddChar G ℂ)
    (i k : I) :
    S.adjacency ℂ i *ᵥ (D.projection k *ᵥ ⇑α) =
      S.charEigenvalue α i • (D.projection k *ᵥ ⇑α) := by
  rw [Matrix.mulVec_mulVec, (D.commute_projection (S.adjacency_mem_span ℂ i) k).eq,
    ← Matrix.mulVec_mulVec, adjacency_mulVec_char hT, Matrix.mulVec_smul]

/-- If `E_k α ≠ 0`, the `k`-th row of `P` is the eigenvalue vector of `α`. -/
theorem P_eq_charEigenvalue_of_ne (hT : S.IsTranslation) (α : AddChar G ℂ) (k : I)
    (hk : D.projection k *ᵥ ⇑α ≠ 0) (i : I) : D.P k i = S.charEigenvalue α i := by
  have h1 := D.adjacency_mulVec_projection_char hT α i k
  have h2 : S.adjacency ℂ i *ᵥ (D.projection k *ᵥ ⇑α) = D.P k i • (D.projection k *ᵥ ⇑α) := by
    rw [Matrix.mulVec_mulVec, D.adjacency_mul_projection, Matrix.smul_mulVec]
  rw [h2] at h1
  have h3 := sub_eq_zero.mpr h1
  rw [← sub_smul] at h3
  exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hk)

theorem sum_projection_mulVec_char (α : AddChar G ℂ) :
    ∑ k, D.projection k *ᵥ ⇑α = ⇑α := by
  rw [← Matrix.sum_mulVec, D.complete, Matrix.one_mulVec]

/-- Every character lies in some eigenspace. -/
theorem exists_class (hT : S.IsTranslation) (α : AddChar G ℂ) :
    ∃ k, ∀ i, D.P k i = S.charEigenvalue α i := by
  by_contra! h
  have hz : ∀ k, D.projection k *ᵥ ⇑α = 0 := by
    intro k
    by_contra hk
    obtain ⟨i, hi⟩ := h k
    exact hi (D.P_eq_charEigenvalue_of_ne hT α k hk i)
  have hs := D.sum_projection_mulVec_char α
  simp only [hz, Finset.sum_const_zero] at hs
  have := congrFun hs 0
  simp at this

/-- The class `κ(α)` of a character: the primitive idempotent whose eigenspace
contains it. -/
def charClass (hT : S.IsTranslation) (α : AddChar G ℂ) : I :=
  Classical.choose (D.exists_class hT α)

theorem P_charClass (hT : S.IsTranslation) (α : AddChar G ℂ) (i : I) :
    D.P (D.charClass hT α) i = S.charEigenvalue α i :=
  Classical.choose_spec (D.exists_class hT α) i

/-- The class is determined by the eigenvalues. -/
theorem charClass_eq_iff (hT : S.IsTranslation) (α : AddChar G ℂ) (k : I) :
    D.charClass hT α = k ↔ ∀ i, D.P k i = S.charEigenvalue α i := by
  constructor
  · rintro rfl; exact D.P_charClass hT α
  · intro h
    exact D.P_row_injective fun i => (D.P_charClass hT α i).trans (h i).symm

/-- `E_j α = α` if `κ(α) = j`, and `0` otherwise. -/
theorem projection_mulVec_char (hT : S.IsTranslation) (α : AddChar G ℂ) (j : I) :
    D.projection j *ᵥ ⇑α = if D.charClass hT α = j then ⇑α else 0 := by
  have hzero : ∀ k, k ≠ D.charClass hT α → D.projection k *ᵥ ⇑α = 0 := by
    intro k hk
    by_contra hne
    exact hk ((D.charClass_eq_iff hT α k).mpr
      (D.P_eq_charEigenvalue_of_ne hT α k hne)).symm
  split_ifs with h
  · have hs := D.sum_projection_mulVec_char α
    rw [Finset.sum_eq_single (D.charClass hT α) (fun k _ hk => hzero k hk) (by simp)] at hs
    rw [← h, hs]
  · exact hzero j (Ne.symm h)

/-- The entries of the primitive idempotents in terms of characters:
`Q_j(r(x, y)) = ∑_{κ(α) = j} α(x) α(-y)`. -/
theorem Q_eq_sum_char (hT : S.IsTranslation) (j : I) (x y : G) :
    D.Q (S.relation x y) j =
      ∑ α ∈ univ.filter (fun α : AddChar G ℂ => D.charClass hT α = j), α x * α (-y) := by
  have hX := S.card_ne_zero_complex
  have key : ∑ α : AddChar G ℂ, (D.projection j *ᵥ ⇑α) x * α (-y) =
      (Fintype.card G : ℂ) * D.projection j x y := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hw (w : G) : ∑ α : AddChar G ℂ, D.projection j x w * α w * α (-y) =
        D.projection j x w * (if w - y = 0 then (Fintype.card G : ℂ) else 0) := by
      rw [← AddChar.sum_apply_eq_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, mul_assoc]
    simp only [hw, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    ring
  simp only [D.projection_mulVec_char hT, ite_apply, Pi.zero_apply, ite_mul, zero_mul,
    Finset.sum_ite, Finset.sum_const_zero, add_zero] at key
  rw [key, D.projection_apply]
  field_simp

/-- The special case `y = 0`: `Q_j(r(x, 0)) = ∑_{κ(α) = j} α(x)`. -/
theorem Q_eq_sum_char_zero (hT : S.IsTranslation) (j : I) (x : G) :
    D.Q (S.relation x 0) j =
      ∑ α ∈ univ.filter (fun α : AddChar G ℂ => D.charClass hT α = j), α x := by
  simpa using D.Q_eq_sum_char hT j x 0

/-- Every class contains a character. -/
theorem exists_char_of_class (hT : S.IsTranslation) (j : I) :
    ∃ α : AddChar G ℂ, D.charClass hT α = j := by
  by_contra! h
  apply D.nonzero j
  ext x y
  rw [D.projection_apply, D.Q_eq_sum_char hT]
  simp [h]

/-- The trivial character is alone in class `0`. -/
theorem charClass_eq_zero_iff (hT : S.IsTranslation) (α : AddChar G ℂ) :
    D.charClass hT α = 0 ↔ α = 0 := by
  constructor
  · intro h
    have hev : ∀ i, S.charEigenvalue α i = S.valency i := by
      intro i
      rw [← D.P_charClass hT α, h, D.P_principal]
    have hs := S.sum_charEigenvalue α
    simp only [hev] at hs
    have hv : (∑ i, (S.valency i : ℂ)) = Fintype.card G := by
      exact_mod_cast S.sum_valency 0
    rw [hv] at hs
    by_contra hα
    have h0 : (∑ z, α z) = 0 := by rw [AddChar.sum_eq_ite]; simp [hα]
    rw [h0] at hs
    exact S.card_ne_zero_complex hs
  · rintro rfl
    rw [D.charClass_eq_iff]
    intro i
    rw [D.P_principal, charEigenvalue_zero]

/-- The class of `-α` depends only on the class of `α`. -/
theorem charClass_neg (hT : S.IsTranslation) {α β : AddChar G ℂ}
    (h : D.charClass hT α = D.charClass hT β) :
    D.charClass hT (-α) = D.charClass hT (-β) := by
  rw [D.charClass_eq_iff]
  intro i
  rw [D.P_charClass hT (-β), charEigenvalue_neg hT, charEigenvalue_neg hT,
    ← D.P_charClass hT α, ← D.P_charClass hT β, h]

/-! ## Fourier analysis on the character group -/

omit [DecidableEq G] in
/-- Fourier inversion on `Ĝ`: a function on characters is determined by its
transform `x ↦ ∑_β H(β) β(x)`. -/
theorem eq_of_transform_eq (H₁ H₂ : AddChar G ℂ → ℂ)
    (h : ∀ x : G, ∑ β, H₁ β * β x = ∑ β, H₂ β * β x) : H₁ = H₂ := by
  have hX : (Fintype.card G : ℂ) ≠ 0 := by
    have : Nonempty G := ⟨0⟩
    exact_mod_cast Fintype.card_ne_zero
  have inv (H : AddChar G ℂ → ℂ) (ω : AddChar G ℂ) :
      ∑ x, (∑ β, H β * β x) * ω (-x) = (Fintype.card G : ℂ) * H ω := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hb (β : AddChar G ℂ) : ∑ x, H β * β x * ω (-x) =
        H β * (if β - ω = 0 then (Fintype.card G : ℂ) else 0) := by
      rw [← AddChar.sum_eq_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [AddChar.sub_apply, mul_assoc]
    simp only [hb, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    ring
  funext ω
  have h1 := inv H₁ ω
  have h2 := inv H₂ ω
  simp only [h] at h1
  exact mul_left_cancel₀ hX (h1.symm.trans h2)

/-- The indicator of a class of characters. -/
def classIndicator (hT : S.IsTranslation) (a : I) (α : AddChar G ℂ) : ℂ :=
  if D.charClass hT α = a then 1 else 0

theorem transform_classIndicator (hT : S.IsTranslation) (a : I) (x : G) :
    ∑ β, D.classIndicator hT a β * β x = D.Q (S.relation x 0) a := by
  rw [D.Q_eq_sum_char_zero hT, Finset.sum_filter]
  simp [classIndicator]

/-- The number of characters `α` in class `a` with `ω - α` in class `b`. -/
def dualCount (hT : S.IsTranslation) (a b : I) (ω : AddChar G ℂ) : ℕ :=
  (univ.filter fun α : AddChar G ℂ =>
    D.charClass hT α = a ∧ D.charClass hT (ω - α) = b).card

/-- **The intersection numbers of the dual are the Krein parameters:**
`#{α : κ(α) = a, κ(ω - α) = b} = q_{a,b}^{(κ(ω))}`. -/
theorem dualCount_eq_krein (hT : S.IsTranslation) (a b : I) (ω : AddChar G ℂ) :
    (D.dualCount hT a b ω : ℂ) = D.krein a b (D.charClass hT ω) := by
  let conv : AddChar G ℂ → ℂ := fun ω =>
    ∑ α, D.classIndicator hT a α * D.classIndicator hT b (ω - α)
  let rhs : AddChar G ℂ → ℂ := fun ω => ∑ c, D.krein a b c * D.classIndicator hT c ω
  have hconv : conv ω = D.dualCount hT a b ω := by
    simp only [conv, dualCount, classIndicator, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs <;> simp_all
  have hrhs : rhs ω = D.krein a b (D.charClass hT ω) := by
    simp [rhs, classIndicator]
  have heq : conv = rhs := by
    apply eq_of_transform_eq
    intro x
    have hl : ∑ γ, conv γ * γ x =
        (∑ α, D.classIndicator hT a α * α x) * ∑ β, D.classIndicator hT b β * β x := by
      simp only [conv, Finset.sum_mul]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft α)]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [Equiv.coe_addLeft, add_sub_cancel_left, AddChar.add_apply]
      ring
    have hr : ∑ γ, rhs γ * γ x = ∑ c, D.krein a b c * D.Q (S.relation x 0) c := by
      simp only [rhs, Finset.sum_mul, ← D.transform_classIndicator hT, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun β _ => ?_
      ring
    rw [hl, hr, D.transform_classIndicator hT, D.transform_classIndicator hT, D.Q_mul_Q]
  rw [← hconv, ← hrhs, heq]

/-- The dual count depends only on the class of `ω`. -/
theorem dualCount_congr (hT : S.IsTranslation) (a b : I) {ω ω' : AddChar G ℂ}
    (h : D.charClass hT ω = D.charClass hT ω') :
    D.dualCount hT a b ω = D.dualCount hT a b ω' := by
  have h1 := D.dualCount_eq_krein hT a b ω
  have h2 := D.dualCount_eq_krein hT a b ω'
  rw [h, ← h2] at h1
  exact_mod_cast h1

/-- A representative character of each class. -/
def classRep (hT : S.IsTranslation) (j : I) : AddChar G ℂ :=
  Classical.choose (D.exists_char_of_class hT j)

theorem charClass_classRep (hT : S.IsTranslation) (j : I) :
    D.charClass hT (D.classRep hT j) = j :=
  Classical.choose_spec (D.exists_char_of_class hT j)

/-- **Original Theorem 2.9, through the primitive idempotents.** On the character
group, `r*(χ, ψ) = κ(ψ - χ)` defines an association scheme. Its intersection numbers
are the Krein parameters of the original scheme (`dualCount_eq_krein`). -/
def dualScheme (hT : S.IsTranslation) : AssociationScheme (AddChar G ℂ) I where
  relation χ ψ := D.charClass hT (ψ - χ)
  nonempty_relation j := ⟨0, D.classRep hT j, by simp [D.charClass_classRep]⟩
  diagonal χ ψ := by
    rw [D.charClass_eq_zero_iff, sub_eq_zero, eq_comm]
  inverse j := D.charClass hT (-D.classRep hT j)
  reverse χ ψ := by
    rw [← neg_sub]
    exact D.charClass_neg hT (D.charClass_classRep hT _).symm
  intersection a b c := D.dualCount hT a b (D.classRep hT c)
  intersection_count a b χ ψ := by
    rw [← D.dualCount_congr hT a b (D.charClass_classRep hT _).symm]
    unfold dualCount
    refine Finset.card_bij (fun θ _ => θ - χ) ?_ ?_ ?_
    · intro θ hθ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ ⊢
      refine ⟨hθ.1, ?_⟩
      rw [show ψ - χ - (θ - χ) = ψ - θ by abel]
      exact hθ.2
    · intro θ₁ _ θ₂ _ h
      simpa using h
    · intro α hα
      refine ⟨α + χ, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
      refine ⟨by rw [add_sub_cancel_right]; exact hα.1, ?_⟩
      rw [show ψ - (α + χ) = ψ - χ - α by abel]
      exact hα.2
  intersection_comm a b c := by
    have h1 := D.dualCount_eq_krein hT a b (D.classRep hT c)
    have h2 := D.dualCount_eq_krein hT b a (D.classRep hT c)
    rw [D.krein_comm] at h1
    exact_mod_cast h1.trans h2.symm

theorem dualScheme_relation (hT : S.IsTranslation) (χ ψ : AddChar G ℂ) :
    (D.dualScheme hT).relation χ ψ = D.charClass hT (ψ - χ) := rfl

/-- The dual scheme is again a translation scheme. -/
theorem dualScheme_isTranslation (hT : S.IsTranslation) :
    (D.dualScheme hT).IsTranslation := by
  intro χ ψ ω
  simp only [dualScheme_relation, add_sub_add_right_eq_sub]

/-- The evaluation vector `ê_x = (χ(x))_χ` of a point `x ∈ G`. -/
def evalVec (x : G) : AddChar G ℂ → ℂ := fun χ => χ x

/-- **Original Theorem 2.9, `P* = Q`:** the evaluation vector `ê_x` is an
eigenvector of the dual adjacency matrix `D*_a` with eigenvalue `Q_a(r(x, 0))`. -/
theorem dual_adjacency_mulVec_evalVec (hT : S.IsTranslation) (a : I) (x : G) :
    (D.dualScheme hT).adjacency ℂ a *ᵥ evalVec x =
      D.Q (S.relation x 0) a • evalVec x := by
  ext χ
  simp only [Matrix.mulVec, dotProduct, adjacency, dualScheme_relation, evalVec,
    Pi.smul_apply, smul_eq_mul]
  rw [D.Q_eq_sum_char_zero hT, Finset.sum_filter, Finset.sum_mul]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft χ)]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, AddChar.add_apply]
  split_ifs <;> ring

/-- **Original Theorem 2.9, `Q* = P`:** `|G| E*_i = ∑_a P_i(a) D*_a`. -/
theorem dualProjection_expansion (hT : S.IsTranslation) (i : I) :
    (Fintype.card G : ℂ) • S.dualProjection i =
      ∑ a, D.P a i • (D.dualScheme hT).adjacency ℂ a := by
  have hX := S.card_ne_zero_complex
  ext χ ψ
  rw [Matrix.smul_apply, dualProjection_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hX,
    one_mul]
  have hR : (∑ a, D.P a i • (D.dualScheme hT).adjacency ℂ a) χ ψ =
      D.P (D.charClass hT (ψ - χ)) i := by
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, adjacency, dualScheme_relation, smul_eq_mul]
    rw [Finset.sum_eq_single (D.charClass hT (ψ - χ))]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  rw [hR, D.P_charClass, charEigenvalue, Finset.sum_filter, Finset.sum_filter]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.neg G)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.neg_apply]
  rw [hT.relation_zero_neg, AddChar.sub_apply, neg_neg]
  split_ifs <;> ring

end ComplexCanonicalSpectralData
end
end Delsarte.AssociationScheme
