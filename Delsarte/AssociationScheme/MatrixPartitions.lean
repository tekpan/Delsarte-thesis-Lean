module
public import Delsarte.AssociationScheme.Converse
public import Delsarte.AssociationScheme.CharacteristicMatrices
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Partitions of orthogonal matrices (original Section 2.6.1)

Let `S : X × X'` be a real matrix with `S Sᵀ = Sᵀ S = |X| I` and let `σ : X' → K`
partition its columns. The blocks give orthogonal idempotents
`J_k = |X|⁻¹ S_k S_kᵀ` (original (2.33)), and the map
`f(x, y) = (J_k(x, y))_k` (original (2.34)) partitions `X²` into the relations
`R_v = {(x, y) : f(x, y) = v}` (original (2.35)).

* Original Lemma 2.5: each `J_k` is a combination of the adjacency matrices of the
  relations (2.37), and there are at least as many relations as blocks.
* Original Theorem 2.7: if there are exactly as many relations as blocks and
  `f(x, x)` is constant, the relations form an association scheme whose
  Bose–Mesner algebra contains every `J_k`. With a real matrix the scheme is
  symmetric.
-/

namespace Delsarte.MatrixPartition
open Finset Matrix
noncomputable section

variable {X X' K : Type*} [Fintype X] [Fintype X'] [Fintype K]
  [DecidableEq X] [DecidableEq X'] [DecidableEq K]
variable (S : Matrix X X' ℝ) (σ : X' → K)

/-- The block idempotent `J_k = |X|⁻¹ S_k S_kᵀ` (original (2.33)). -/
def blockIdem (k : K) : Matrix X X ℝ :=
  (Fintype.card X : ℝ)⁻¹ • (S * diagonal (fun x' => if σ x' = k then (1 : ℝ) else 0) * Sᵀ)

/-- The value map `f(x, y) = (J_k(x, y))_k` (original (2.34), up to the factor `|X|`). -/
def value (x y : X) : K → ℝ := fun k => blockIdem S σ k x y

/-- The set of values of `f`, one for each relation `R_i(σ)`. -/
def values : Finset (K → ℝ) := (univ : Finset (X × X)).image fun p => value S σ p.1 p.2

/-- The adjacency matrix of the relation `{(x, y) : f(x, y) = v}`. -/
def classAdj (v : K → ℝ) : Matrix X X ℝ := fun x y => if value S σ x y = v then 1 else 0

omit [DecidableEq X] in
/-- Original (2.37): `J_k = ∑_v v_k D_v`. -/
theorem blockIdem_eq_sum (k : K) :
    blockIdem S σ k = ∑ v ∈ values S σ, v k • classAdj S σ v := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, classAdj, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq]
  have hmem : value S σ x y ∈ values S σ :=
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩
  simp only [hmem, ite_true]
  rfl

omit [Fintype K] [DecidableEq X] in
/-- The block idempotents are symmetric. -/
theorem blockIdem_transpose (k : K) : (blockIdem S σ k)ᵀ = blockIdem S σ k := by
  unfold blockIdem
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- The index type of the relations `R_v(σ)`: the values of `f`. -/
abbrev Idx (S : Matrix X X' ℝ) (σ : X' → K) : Type _ := {v // v ∈ values S σ}

omit [DecidableEq X] in
/-- Every value of `f` lies in the value set. -/
theorem value_mem (S : Matrix X X' ℝ) (x y : X) : value S σ x y ∈ values S σ :=
  Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩

/-- The diagonal value `f(e, e)` labels the relation `0`. -/
noncomputable instance [Nonempty X] (S : Matrix X X' ℝ) (σ : X' → K) : Zero (Idx S σ) :=
  ⟨⟨value S σ (Classical.arbitrary X) (Classical.arbitrary X), value_mem σ S _ _⟩⟩

/-- The relation function of the partition: the value `f(x, y)` as an index. -/
def rel (S : Matrix X X' ℝ) (σ : X' → K) (x y : X) : Idx S σ :=
  ⟨value S σ x y, value_mem σ S x y⟩

omit [DecidableEq X] in
/-- Original (2.37) with the relation function of the partition. -/
theorem blockIdem_eq_sum_relAdj (k : K) :
    blockIdem S σ k = ∑ v : Idx S σ, v.1 k • relAdj (rel S σ) v := by
  ext x y
  rw [sum_smul_relAdj_apply]
  rfl

variable {S}
variable (hS : Sᵀ * S = (Fintype.card X : ℝ) • (1 : Matrix X' X' ℝ))
variable (hS' : S * Sᵀ = (Fintype.card X : ℝ) • (1 : Matrix X X ℝ))
include hS

omit [Fintype K] [DecidableEq X] in
/-- The block idempotents are orthogonal idempotents. -/
theorem blockIdem_mul (hX : (Fintype.card X : ℝ) ≠ 0) (k l : K) :
    blockIdem S σ k * blockIdem S σ l = if k = l then blockIdem S σ k else 0 := by
  have key : S * diagonal (fun x' => if σ x' = k then (1 : ℝ) else 0) * Sᵀ *
      (S * diagonal (fun x' => if σ x' = l then (1 : ℝ) else 0) * Sᵀ) =
      (Fintype.card X : ℝ) • (S * diagonal (fun x' => (if σ x' = k then (1 : ℝ) else 0) *
        (if σ x' = l then 1 else 0)) * Sᵀ) := by
    calc _ = S * diagonal (fun x' => if σ x' = k then (1 : ℝ) else 0) * (Sᵀ * S) *
          diagonal (fun x' => if σ x' = l then (1 : ℝ) else 0) * Sᵀ := by
            simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hS, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_assoc S, diagonal_mul_diagonal]
  unfold blockIdem
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, key, smul_smul]
  split_ifs with hkl
  · subst hkl
    have hd : (fun x' => (if σ x' = k then (1 : ℝ) else 0) * (if σ x' = k then 1 else 0)) =
        fun x' => if σ x' = k then (1 : ℝ) else 0 := by
      funext x'
      by_cases h : σ x' = k <;> simp [h]
    rw [hd]
    congr 1
    field_simp
  · have hd : (fun x' => (if σ x' = k then (1 : ℝ) else 0) * (if σ x' = l then 1 else 0)) =
        0 := by
      funext x'
      by_cases h1 : σ x' = k
      · have h2 : ¬ σ x' = l := fun h2 => hkl (h1.symm.trans h2)
        simp [h1, hkl]
      · simp [h1]
    rw [hd, show (diagonal (0 : X' → ℝ)) = 0 from diagonal_zero, Matrix.mul_zero,
      Matrix.zero_mul, smul_zero]

omit [Fintype K] [DecidableEq X] in
/-- The trace of `J_k` is the size of the `k`-th block. -/
theorem trace_blockIdem (hX : (Fintype.card X : ℝ) ≠ 0) (k : K) :
    (blockIdem S σ k).trace = ((univ.filter fun x' => σ x' = k).card : ℝ) := by
  unfold blockIdem
  rw [Matrix.trace_smul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hX, one_mul, Matrix.trace_diagonal, Finset.sum_boole]

omit [Fintype K] [DecidableEq X] in
/-- A nonempty block gives a nonzero idempotent. -/
theorem blockIdem_ne_zero (hX : (Fintype.card X : ℝ) ≠ 0) {k : K} (hk : ∃ x', σ x' = k) :
    blockIdem S σ k ≠ 0 := by
  intro h
  have ht := trace_blockIdem σ hS hX k
  rw [h, Matrix.trace_zero] at ht
  obtain ⟨x', hx'⟩ := hk
  have : 0 < (univ.filter fun x' => σ x' = k).card :=
    Finset.card_pos.mpr ⟨x', by simp [hx']⟩
  have : (0 : ℝ) < (univ.filter fun x' => σ x' = k).card := by exact_mod_cast this
  linarith

omit [DecidableEq X] in
/-- Nonzero orthogonal idempotents are linearly independent. -/
theorem blockIdem_linearIndependent (hX : (Fintype.card X : ℝ) ≠ 0)
    (hσ : Function.Surjective σ) : LinearIndependent ℝ (blockIdem S σ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h := congrArg (fun M => M * blockIdem S σ k) hc
  simp only [Finset.sum_mul, Matrix.smul_mul, blockIdem_mul σ hS hX, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.zero_mul] at h
  by_contra hck
  exact blockIdem_ne_zero σ hS hX (hσ k) ((smul_eq_zero.mp h).resolve_left hck)

omit [DecidableEq X] in
/-- **Original Lemma 2.5.** Every `J_k` is a combination of the adjacency matrices
of the relations `R_v(σ)`, and (for a partition into nonempty blocks) there are at
least as many relations as blocks. -/
theorem card_le_card_values (hX : (Fintype.card X : ℝ) ≠ 0) (hσ : Function.Surjective σ) :
    (∀ k, blockIdem S σ k ∈ Submodule.span ℝ ((values S σ).image (classAdj S σ) :
      Set (Matrix X X ℝ))) ∧ Fintype.card K ≤ (values S σ).card := by
  have hmem : ∀ k, blockIdem S σ k ∈ Submodule.span ℝ ((values S σ).image (classAdj S σ) :
      Set (Matrix X X ℝ)) := by
    intro k
    rw [blockIdem_eq_sum]
    exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv)))
  refine ⟨hmem, ?_⟩
  have hli := blockIdem_linearIndependent σ hS hX hσ
  have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range (blockIdem S σ))) =
      Fintype.card K := finrank_span_eq_card hli
  have h2 : Submodule.span ℝ (Set.range (blockIdem S σ)) ≤
      Submodule.span ℝ ((values S σ).image (classAdj S σ) : Set (Matrix X X ℝ)) :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hmem k)
  have h3 := Submodule.finrank_mono h2
  have h4 := finrank_span_finset_le_card (R := ℝ) ((values S σ).image (classAdj S σ))
  have h5 := Finset.card_image_le (s := values S σ) (f := classAdj S σ)
  unfold Set.finrank at h4
  omega

include hS' in
omit hS in
/-- The block idempotents sum to the identity. -/
theorem sum_blockIdem (hX : (Fintype.card X : ℝ) ≠ 0) : ∑ k, blockIdem S σ k = 1 := by
  unfold blockIdem
  rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
  have hsum : ∑ a, diagonal (fun x' => if σ x' = a then (1 : ℝ) else 0) = 1 := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  rw [hsum, Matrix.mul_one, hS', smul_smul, inv_mul_cancel₀ hX, one_smul]

include hS' in
omit hS in
/-- Original (2.38): `∑_k J_k(x, y) = δ_{x,y}`. -/
theorem sum_value (hX : (Fintype.card X : ℝ) ≠ 0) (x y : X) :
    ∑ k, value S σ x y k = if x = y then 1 else 0 := by
  have h := congrFun (congrFun (sum_blockIdem σ hS' hX) x) y
  simpa [value, Matrix.sum_apply, Matrix.one_apply] using h

omit [DecidableEq X] in
/-- Products in the span of orthogonal idempotents. -/
theorem mul_of_combination (hX : (Fintype.card X : ℝ) ≠ 0) (a b : K → ℝ) :
    (∑ k, a k • blockIdem S σ k) * (∑ l, b l • blockIdem S σ l) =
      ∑ k, (a k * b k) • blockIdem S σ k := by
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    blockIdem_mul σ hS hX, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, smul_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]

include hS' in
/-- **Original Theorem 2.7 (real form).** If the partition `σ` into nonempty blocks
is symmetric of type `(n, n)` (as many relations as blocks, and `f(x, x)` constant),
then the relations `R_v(σ)` form a symmetric association scheme, and every block
idempotent `J_k` lies in its Bose–Mesner algebra. -/
theorem exists_scheme [Nonempty X] (hσ : Function.Surjective σ)
    (hcard : (values S σ).card = Fintype.card K)
    (hconst : ∀ x y, value S σ x x = value S σ y y) :
    ∃ sch : AssociationScheme X (Idx S σ), sch.relation = rel S σ ∧ sch.IsSymmetric ∧
      ∀ k, blockIdem S σ k ∈ sch.boseMesner ℝ := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set D := relAdj (rel S σ) with hD
  -- the two spans coincide
  have hJD : Submodule.span ℝ (Set.range (blockIdem S σ)) ≤ Submodule.span ℝ (Set.range D) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      rw [blockIdem_eq_sum_relAdj]
      exact Submodule.sum_mem _ fun v _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩))
  have hspan : Submodule.span ℝ (Set.range (blockIdem S σ)) = Submodule.span ℝ (Set.range D) := by
    refine Submodule.eq_of_le_of_finrank_le hJD ?_
    rw [finrank_span_eq_card (blockIdem_linearIndependent σ hS hX hσ)]
    have h1 := finrank_range_le_card (R := ℝ) D
    unfold Set.finrank at h1
    have h2 : Fintype.card (Idx S σ) = (values S σ).card := Fintype.card_coe _
    omega
  have hcomb : ∀ A ∈ Submodule.span ℝ (Set.range D), ∃ a : K → ℝ,
      ∑ k, a k • blockIdem S σ k = A := by
    intro A hA
    rw [← hspan] at hA
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp hA
  have hDmem : ∀ v, D v ∈ Submodule.span ℝ (Set.range D) :=
    fun v => Submodule.subset_span ⟨v, rfl⟩
  have hmul : ∀ i j, D i * D j ∈ Submodule.span ℝ (Set.range D) := by
    intro i j
    obtain ⟨a, ha⟩ := hcomb _ (hDmem i)
    obtain ⟨b, hb⟩ := hcomb _ (hDmem j)
    rw [← ha, ← hb, mul_of_combination σ hS hX, ← hspan]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hcomm : ∀ i j, D i * D j = D j * D i := by
    intro i j
    obtain ⟨a, ha⟩ := hcomb _ (hDmem i)
    obtain ⟨b, hb⟩ := hcomb _ (hDmem j)
    rw [← ha, ← hb, mul_of_combination σ hS hX, mul_of_combination σ hS hX]
    simp_rw [mul_comm (a _)]
  have hne : ∀ v : Idx S σ, ∃ x y, rel S σ x y = v := by
    rintro ⟨v, hv⟩
    obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨x, y, rfl⟩
  have hdiag : ∀ x y, rel S σ x y = 0 ↔ x = y := by
    intro x y
    constructor
    · intro h
      have h' : value S σ x y = value S σ (Classical.arbitrary X) (Classical.arbitrary X) :=
        congrArg Subtype.val h
      have hs := sum_value σ hS' hX x y
      rw [h', sum_value σ hS' hX] at hs
      by_contra hxy
      simp [hxy] at hs
    · rintro rfl
      exact Subtype.ext (hconst x _)
  have hrev : ∀ x y, rel S σ y x = id (rel S σ x y) := by
    intro x y
    apply Subtype.ext
    funext k
    change blockIdem S σ k y x = blockIdem S σ k x y
    rw [← Matrix.transpose_apply (blockIdem S σ k) x y, blockIdem_transpose]
  refine ⟨AssociationScheme.ofAlgebra (rel S σ) hne hdiag id hrev hmul hcomm, rfl,
    fun x y => (hrev x y).symm, fun k => ?_⟩
  change blockIdem S σ k ∈ Submodule.span ℝ (Set.range D)
  rw [← hspan]
  exact Submodule.subset_span ⟨k, rfl⟩

end
end Delsarte.MatrixPartition

/-! ## From a scheme to a symmetric partition (original Theorem 2.6) -/

namespace Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame
open Finset Matrix MatrixPartition
noncomputable section

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I} {D : S.CanonicalSpectralData}
variable {C : I → Type*} [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
variable (F : D.SpectralFrame C)

/-- The orthogonal matrix `S` assembled from the blocks of a spectral frame; its
columns are indexed by pairs `(k, c)` and partitioned by `k`. -/
def toMatrix : Matrix X (Σ k, C k) ℝ := fun x p => F.mat p.1 x p.2

/-- `S_k = E_k S_k`: the columns of `S_k` lie in the `k`-th eigenspace. -/
theorem projection_mul_mat (k : I) : D.projection k * F.mat k = F.mat k := by
  have hX := S.card_ne_zero_real
  have h : (Fintype.card X : ℝ) • D.projection k * F.mat k =
      (Fintype.card X : ℝ) • F.mat k := by
    rw [← F.factor k, Matrix.mul_assoc, F.orth k, Matrix.mul_smul, Matrix.mul_one]
  rw [Matrix.smul_mul] at h
  exact smul_right_injective _ hX h

/-- The blocks are mutually orthogonal: `S_kᵀ S_l = 0` for `k ≠ l`. -/
theorem mat_transpose_mul_mat {k l : I} (hkl : k ≠ l) : (F.mat k)ᵀ * F.mat l = 0 := by
  rw [← F.projection_mul_mat k, ← F.projection_mul_mat l, Matrix.transpose_mul,
    (D.symmetric k).eq, Matrix.mul_assoc, ← Matrix.mul_assoc (D.projection k),
    D.orthogonal k l hkl, Matrix.zero_mul, Matrix.mul_zero]

theorem toMatrix_transpose_mul :
    (F.toMatrix)ᵀ * F.toMatrix = (Fintype.card X : ℝ) • (1 : Matrix (Σ k, C k) _ ℝ) := by
  ext ⟨k, c⟩ ⟨l, d⟩
  change ∑ x, F.mat k x c * F.mat l x d = _
  by_cases hkl : k = l
  · subst hkl
    have h := congrFun (congrFun (F.orth k) c) d
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at h ⊢
    rw [h]
    by_cases hcd : c = d
    · subst hcd; simp
    · simp [hcd]
  · have h := congrFun (congrFun (F.mat_transpose_mul_mat hkl) c) d
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    rw [h]
    simp [hkl]

theorem blockIdem_toMatrix (k : I) :
    blockIdem F.toMatrix Sigma.fst k = D.projection k := by
  have hX := S.card_ne_zero_real
  ext x y
  have h := congrFun (congrFun (F.factor k) x) y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [blockIdem, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    diagonal_apply, toMatrix, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · simp only [ite_true]
    rw [h]
    field_simp
  · intro l _ hlk
    simp [hlk]
  · simp

theorem toMatrix_mul_transpose :
    F.toMatrix * (F.toMatrix)ᵀ = (Fintype.card X : ℝ) • (1 : Matrix X X ℝ) := by
  have hX := S.card_ne_zero_real
  have h := sum_blockIdem (S := F.toMatrix) (Sigma.fst)
  have hb : ∑ k, blockIdem F.toMatrix Sigma.fst k = 1 := by
    simp only [F.blockIdem_toMatrix, D.complete]
  ext x y
  have := congrFun (congrFun hb x) y
  simp only [blockIdem, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum] at this
  rw [Finset.sum_comm] at this
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← this]
  field_simp

/-- The value map of the frame partition is `f(x, y)_k = Q_k(r(x, y)) / |X|`. -/
theorem value_toMatrix (x y : X) :
    value F.toMatrix Sigma.fst x y = fun k => D.Q (S.relation x y) k / Fintype.card X := by
  funext k
  simp only [value, F.blockIdem_toMatrix, D.projection_apply]

/-- Distinct relations have distinct rows of `Q`. -/
theorem Q_row_injective : Function.Injective fun i : I => fun k => D.Q i k := by
  intro i j h
  have hX := S.card_ne_zero_real
  have hQP := D.Q_mul_P
  have hi := congrFun (congrFun hQP i) i
  have hj := congrFun (congrFun hQP j) i
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hi hj
  have hrow : ∀ k, D.Q i k = D.Q j k := fun k => congrFun h k
  simp only [hrow] at hi
  rw [hi] at hj
  by_contra hij
  simp [hX] at hj
  exact hij hj.symm

/-- **Original Theorem 2.6 (real form).** For a symmetric scheme with a spectral
frame, the column partition of the assembled orthogonal matrix is symmetric of type
`(n, n)`, and its relations are exactly the relations of the scheme. -/
theorem partition_of_scheme :
    (F.toMatrix)ᵀ * F.toMatrix = (Fintype.card X : ℝ) • 1 ∧
      F.toMatrix * (F.toMatrix)ᵀ = (Fintype.card X : ℝ) • 1 ∧
      (values F.toMatrix Sigma.fst).card = Fintype.card I ∧
      (∀ x y, value F.toMatrix Sigma.fst x x = value F.toMatrix Sigma.fst y y) ∧
      ∀ x y x' y', value F.toMatrix Sigma.fst x y = value F.toMatrix Sigma.fst x' y' ↔
        S.relation x y = S.relation x' y' := by
  have hX := S.card_ne_zero_real
  have hinj : ∀ i j : I, (fun k => D.Q i k / (Fintype.card X : ℝ)) =
      (fun k => D.Q j k / Fintype.card X) → i = j := by
    intro i j h
    apply Q_row_injective (D := D)
    funext k
    have := congrFun h k
    simpa [div_left_inj₀ hX] using this
  refine ⟨F.toMatrix_transpose_mul, F.toMatrix_mul_transpose, ?_, ?_, ?_⟩
  · have hv : values F.toMatrix Sigma.fst =
        univ.image fun i : I => fun k => D.Q i k / (Fintype.card X : ℝ) := by
      ext v
      simp only [values, Finset.mem_image, Finset.mem_univ, true_and, F.value_toMatrix]
      constructor
      · rintro ⟨⟨x, y⟩, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨x, y, hxy⟩ := S.nonempty_relation i
        exact ⟨(x, y), by simp [hxy]⟩
    rw [hv, Finset.card_image_of_injective _ fun i j h => hinj i j h, Finset.card_univ]
  · intro x y
    simp [F.value_toMatrix]
  · intro x y x' y'
    rw [F.value_toMatrix, F.value_toMatrix]
    exact ⟨hinj _ _, fun h => by rw [h]⟩

end
end Delsarte.AssociationScheme.CanonicalSpectralData.SpectralFrame
