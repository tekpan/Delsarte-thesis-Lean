module
public import Delsarte.AssociationScheme.MatrixPartitions
public import Delsarte.AssociationScheme.Complex.Orthogonality

@[expose] public section

/-!
# Partitions of complex orthogonal matrices (original Section 2.6.1, complex case)

This is the complex counterpart of `MatrixPartitions`. Let `S : X × X'` be a complex
matrix with `S Sᴴ = Sᴴ S = |X| I` and let `σ : X' → K` partition its columns. The
block idempotents are `J_k = |X|⁻¹ S_k S_kᴴ`, and `f(x, y) = (J_k(x, y))_k` sorts the
pairs into relations.

* Original Lemma 2.5: there are at least as many relations as blocks.
* Original Theorem 2.7: a partition of type `(n, n)` with `f(x, x)` constant gives an
  association scheme, in general not symmetric; the inverse of a relation is the
  conjugate value, and every `J_k` lies in the complex Bose–Mesner algebra.
* Original Theorem 2.6: for any scheme, the blocks of a complex spectral frame form a
  complex orthogonal matrix whose column partition is of type `(n, n)` and whose
  relations are those of the scheme.
-/

namespace Delsarte.ComplexMatrixPartition
open Finset Matrix
noncomputable section

variable {X X' K : Type*} [Fintype X] [Fintype X'] [Fintype K]
  [DecidableEq X] [DecidableEq X'] [DecidableEq K]
variable (S : Matrix X X' ℂ) (σ : X' → K)

/-- The block idempotent `J_k = |X|⁻¹ S_k S_kᴴ` (original (2.33)). -/
def blockIdem (k : K) : Matrix X X ℂ :=
  (Fintype.card X : ℂ)⁻¹ • (S * diagonal (fun x' => if σ x' = k then (1 : ℂ) else 0) * Sᴴ)

/-- The value map `f(x, y) = (J_k(x, y))_k` (original (2.34)). -/
def value (x y : X) : K → ℂ := fun k => blockIdem S σ k x y

/-- The set of values of `f`. -/
def values : Finset (K → ℂ) := (univ : Finset (X × X)).image fun p => value S σ p.1 p.2

/-- The adjacency matrix of the relation `{(x, y) : f(x, y) = v}`. -/
def classAdj (v : K → ℂ) : Matrix X X ℂ := fun x y => if value S σ x y = v then 1 else 0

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
/-- The block idempotents are Hermitian. -/
theorem blockIdem_conjTranspose (k : K) : (blockIdem S σ k)ᴴ = blockIdem S σ k := by
  unfold blockIdem
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc]
  have hd : star (fun x' => if σ x' = k then (1 : ℂ) else 0) =
      fun x' => if σ x' = k then (1 : ℂ) else 0 := by
    funext x'
    simp only [Pi.star_apply]
    split_ifs <;> simp
  rw [hd]
  simp

omit [Fintype K] [DecidableEq X] in
/-- Reversing a pair conjugates its value. -/
theorem value_swap (x y : X) : value S σ y x = star (value S σ x y) := by
  funext k
  have h := congrArg (fun A : Matrix X X ℂ => A y x) (blockIdem_conjTranspose S σ k)
  simpa [value, Matrix.conjTranspose_apply] using h.symm

/-- The index type of the relations: the values of `f`. -/
abbrev Idx (S : Matrix X X' ℂ) (σ : X' → K) : Type _ := {v // v ∈ values S σ}

omit [DecidableEq X] in
theorem value_mem (S : Matrix X X' ℂ) (x y : X) : value S σ x y ∈ values S σ :=
  Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩

/-- The diagonal value `f(e, e)` labels the relation `0`. -/
noncomputable instance [Nonempty X] (S : Matrix X X' ℂ) (σ : X' → K) : Zero (Idx S σ) :=
  ⟨⟨value S σ (Classical.arbitrary X) (Classical.arbitrary X), value_mem σ S _ _⟩⟩

/-- The relation function of the partition. -/
def rel (S : Matrix X X' ℂ) (σ : X' → K) (x y : X) : Idx S σ :=
  ⟨value S σ x y, value_mem σ S x y⟩

/-- Conjugation of values, the inverse-relation map. -/
def conjIdx (S : Matrix X X' ℂ) (σ : X' → K) (v : Idx S σ) : Idx S σ := by
  classical
  exact if h : star v.1 ∈ values S σ then ⟨star v.1, h⟩ else v

omit [DecidableEq X] in
theorem rel_swap (x y : X) : rel S σ y x = conjIdx S σ (rel S σ x y) := by
  classical
  have hm : star (value S σ x y) ∈ values S σ := by
    rw [← value_swap]; exact value_mem σ S y x
  unfold conjIdx rel
  simp only [hm, ↓reduceDIte]
  exact Subtype.ext (value_swap S σ x y)

/-- The complex adjacency matrix of a relation function. -/
def relAdjC {I : Type*} [DecidableEq I] (r : X → X → I) (i : I) : Matrix X X ℂ :=
  (Delsarte.relAdj r i).map (algebraMap ℝ ℂ)

omit [Fintype X] [DecidableEq X] in
theorem sum_smul_relAdjC_apply {I : Type*} [Fintype I] [DecidableEq I] (r : X → X → I)
    (c : I → ℂ) (x y : X) : (∑ k, c k • relAdjC r k) x y = c (r x y) := by
  simp only [relAdjC, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Delsarte.relAdj,
    smul_eq_mul]
  rw [Finset.sum_eq_single (r x y)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

omit [DecidableEq X] in
/-- Original (2.37) with the relation function of the partition. -/
theorem blockIdem_eq_sum_relAdjC (k : K) :
    blockIdem S σ k = ∑ v : Idx S σ, v.1 k • relAdjC (rel S σ) v := by
  ext x y
  rw [sum_smul_relAdjC_apply]
  rfl

variable {S}
variable (hS : Sᴴ * S = (Fintype.card X : ℂ) • (1 : Matrix X' X' ℂ))
variable (hS' : S * Sᴴ = (Fintype.card X : ℂ) • (1 : Matrix X X ℂ))
include hS

omit [Fintype K] [DecidableEq X] in
/-- The block idempotents are orthogonal idempotents. -/
theorem blockIdem_mul (hX : (Fintype.card X : ℂ) ≠ 0) (k l : K) :
    blockIdem S σ k * blockIdem S σ l = if k = l then blockIdem S σ k else 0 := by
  have key : S * diagonal (fun x' => if σ x' = k then (1 : ℂ) else 0) * Sᴴ *
      (S * diagonal (fun x' => if σ x' = l then (1 : ℂ) else 0) * Sᴴ) =
      (Fintype.card X : ℂ) • (S * diagonal (fun x' => (if σ x' = k then (1 : ℂ) else 0) *
        (if σ x' = l then 1 else 0)) * Sᴴ) := by
    calc _ = S * diagonal (fun x' => if σ x' = k then (1 : ℂ) else 0) * (Sᴴ * S) *
          diagonal (fun x' => if σ x' = l then (1 : ℂ) else 0) * Sᴴ := by
            simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hS, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_assoc S, diagonal_mul_diagonal]
  unfold blockIdem
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, key, smul_smul]
  split_ifs with hkl
  · subst hkl
    have hd : (fun x' => (if σ x' = k then (1 : ℂ) else 0) * (if σ x' = k then 1 else 0)) =
        fun x' => if σ x' = k then (1 : ℂ) else 0 := by
      funext x'
      by_cases h : σ x' = k <;> simp [h]
    rw [hd]
    congr 1
    field_simp
  · have hd : (fun x' => (if σ x' = k then (1 : ℂ) else 0) * (if σ x' = l then 1 else 0)) =
        0 := by
      funext x'
      by_cases h1 : σ x' = k
      · have h2 : ¬ σ x' = l := fun h2 => hkl (h1.symm.trans h2)
        simp [h1, hkl]
      · simp [h1]
    rw [hd, show (diagonal (0 : X' → ℂ)) = 0 from diagonal_zero, Matrix.mul_zero,
      Matrix.zero_mul, smul_zero]

omit [Fintype K] [DecidableEq X] in
/-- The trace of `J_k` is the size of the `k`-th block. -/
theorem trace_blockIdem (hX : (Fintype.card X : ℂ) ≠ 0) (k : K) :
    (blockIdem S σ k).trace = ((univ.filter fun x' => σ x' = k).card : ℂ) := by
  unfold blockIdem
  rw [Matrix.trace_smul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hX, one_mul, Matrix.trace_diagonal, Finset.sum_boole]

omit [Fintype K] [DecidableEq X] in
theorem blockIdem_ne_zero (hX : (Fintype.card X : ℂ) ≠ 0) {k : K} (hk : ∃ x', σ x' = k) :
    blockIdem S σ k ≠ 0 := by
  intro h
  have ht := trace_blockIdem σ hS hX k
  rw [h, Matrix.trace_zero] at ht
  obtain ⟨x', hx'⟩ := hk
  have : 0 < (univ.filter fun x' => σ x' = k).card :=
    Finset.card_pos.mpr ⟨x', by simp [hx']⟩
  have h0 : ((univ.filter fun x' => σ x' = k).card : ℂ) ≠ 0 := by exact_mod_cast this.ne'
  exact h0 ht.symm

omit [DecidableEq X] in
theorem blockIdem_linearIndependent (hX : (Fintype.card X : ℂ) ≠ 0)
    (hσ : Function.Surjective σ) : LinearIndependent ℂ (blockIdem S σ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h := congrArg (fun M => M * blockIdem S σ k) hc
  simp only [Finset.sum_mul, Matrix.smul_mul, blockIdem_mul σ hS hX, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.zero_mul] at h
  by_contra hck
  exact blockIdem_ne_zero σ hS hX (hσ k) ((smul_eq_zero.mp h).resolve_left hck)

omit [DecidableEq X] in
/-- **Original Lemma 2.5, complex form.** Every `J_k` is a combination of the
adjacency matrices of the relations, and there are at least as many relations as
blocks. -/
theorem card_le_card_values (hX : (Fintype.card X : ℂ) ≠ 0) (hσ : Function.Surjective σ) :
    (∀ k, blockIdem S σ k ∈ Submodule.span ℂ ((values S σ).image (classAdj S σ) :
      Set (Matrix X X ℂ))) ∧ Fintype.card K ≤ (values S σ).card := by
  have hmem : ∀ k, blockIdem S σ k ∈ Submodule.span ℂ ((values S σ).image (classAdj S σ) :
      Set (Matrix X X ℂ)) := by
    intro k
    rw [blockIdem_eq_sum]
    exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv)))
  refine ⟨hmem, ?_⟩
  have hli := blockIdem_linearIndependent σ hS hX hσ
  have h1 : Module.finrank ℂ (Submodule.span ℂ (Set.range (blockIdem S σ))) =
      Fintype.card K := finrank_span_eq_card hli
  have h2 : Submodule.span ℂ (Set.range (blockIdem S σ)) ≤
      Submodule.span ℂ ((values S σ).image (classAdj S σ) : Set (Matrix X X ℂ)) :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hmem k)
  have h3 := Submodule.finrank_mono h2
  have h4 := finrank_span_finset_le_card (R := ℂ) ((values S σ).image (classAdj S σ))
  have h5 := Finset.card_image_le (s := values S σ) (f := classAdj S σ)
  unfold Set.finrank at h4
  omega

include hS' in
omit hS in
theorem sum_blockIdem (hX : (Fintype.card X : ℂ) ≠ 0) : ∑ k, blockIdem S σ k = 1 := by
  unfold blockIdem
  rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
  have hsum : ∑ a, diagonal (fun x' => if σ x' = a then (1 : ℂ) else 0) = 1 := by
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
theorem sum_value (hX : (Fintype.card X : ℂ) ≠ 0) (x y : X) :
    ∑ k, value S σ x y k = if x = y then 1 else 0 := by
  have h := congrFun (congrFun (sum_blockIdem σ hS' hX) x) y
  simpa [value, Matrix.sum_apply, Matrix.one_apply] using h

omit [DecidableEq X] in
theorem mul_of_combination (hX : (Fintype.card X : ℂ) ≠ 0) (a b : K → ℂ) :
    (∑ k, a k • blockIdem S σ k) * (∑ l, b l • blockIdem S σ l) =
      ∑ k, (a k * b k) • blockIdem S σ k := by
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    blockIdem_mul σ hS hX, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, smul_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]

omit [Fintype X'] [DecidableEq X] [DecidableEq X'] hS in
/-- A real zero-one matrix product that lies in the complex span of the adjacency
matrices already lies in their real span. -/
theorem relAdj_mul_mem_real_span {I : Type*} [Fintype I] [DecidableEq I] (r : X → X → I)
    (i j : I) (h : relAdjC r i * relAdjC r j ∈ Submodule.span ℂ (Set.range (relAdjC r))) :
    Delsarte.relAdj r i * Delsarte.relAdj r j ∈
      Submodule.span ℝ (Set.range (Delsarte.relAdj r)) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun k => (c k).re, ?_⟩
  ext x y
  have he := congrFun (congrFun hc x) y
  rw [sum_smul_relAdjC_apply] at he
  have hmap : (relAdjC r i * relAdjC r j) x y =
      (((Delsarte.relAdj r i * Delsarte.relAdj r j) x y : ℝ) : ℂ) := by
    simp only [relAdjC, ← Matrix.map_mul]
    rfl
  rw [Delsarte.sum_smul_relAdj_apply, he, hmap, Complex.ofReal_re]

include hS' in
/-- **Original Theorem 2.7, complex form.** If the partition `σ` into nonempty blocks
is of type `(n, n)` (as many relations as blocks, and `f(x, x)` constant), then the
relations form an association scheme, not necessarily symmetric, whose inverse map
conjugates values and whose complex Bose–Mesner algebra contains every `J_k`. -/
theorem exists_scheme [Nonempty X] (hσ : Function.Surjective σ)
    (hcard : (values S σ).card = Fintype.card K)
    (hconst : ∀ x y, value S σ x x = value S σ y y) :
    ∃ sch : AssociationScheme X (Idx S σ), sch.relation = rel S σ ∧
      sch.inverse = conjIdx S σ ∧ ∀ k, blockIdem S σ k ∈ sch.boseMesner ℂ := by
  have hX : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set D := relAdjC (rel S σ) with hD
  have hJD : Submodule.span ℂ (Set.range (blockIdem S σ)) ≤ Submodule.span ℂ (Set.range D) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      rw [blockIdem_eq_sum_relAdjC]
      exact Submodule.sum_mem _ fun v _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩))
  have hspan : Submodule.span ℂ (Set.range (blockIdem S σ)) = Submodule.span ℂ (Set.range D) := by
    refine Submodule.eq_of_le_of_finrank_le hJD ?_
    rw [finrank_span_eq_card (blockIdem_linearIndependent σ hS hX hσ)]
    have h1 := finrank_range_le_card (R := ℂ) D
    unfold Set.finrank at h1
    have h2 : Fintype.card (Idx S σ) = (values S σ).card := Fintype.card_coe _
    omega
  have hcomb : ∀ A ∈ Submodule.span ℂ (Set.range D), ∃ a : K → ℂ,
      ∑ k, a k • blockIdem S σ k = A := by
    intro A hA
    rw [← hspan] at hA
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hA
  have hDmem : ∀ v, D v ∈ Submodule.span ℂ (Set.range D) :=
    fun v => Submodule.subset_span ⟨v, rfl⟩
  have hmulC : ∀ i j, D i * D j ∈ Submodule.span ℂ (Set.range D) := by
    intro i j
    obtain ⟨a, ha⟩ := hcomb _ (hDmem i)
    obtain ⟨b, hb⟩ := hcomb _ (hDmem j)
    rw [← ha, ← hb, mul_of_combination σ hS hX, ← hspan]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hcommC : ∀ i j, D i * D j = D j * D i := by
    intro i j
    obtain ⟨a, ha⟩ := hcomb _ (hDmem i)
    obtain ⟨b, hb⟩ := hcomb _ (hDmem j)
    rw [← ha, ← hb, mul_of_combination σ hS hX, mul_of_combination σ hS hX]
    simp_rw [mul_comm (a _)]
  have hmul : ∀ i j, Delsarte.relAdj (rel S σ) i * Delsarte.relAdj (rel S σ) j ∈
      Submodule.span ℝ (Set.range (Delsarte.relAdj (rel S σ))) :=
    fun i j => relAdj_mul_mem_real_span (rel S σ) i j (hmulC i j)
  have hcomm : ∀ i j, Delsarte.relAdj (rel S σ) i * Delsarte.relAdj (rel S σ) j =
      Delsarte.relAdj (rel S σ) j * Delsarte.relAdj (rel S σ) i := by
    intro i j
    have h := hcommC i j
    simp only [hD, relAdjC, ← Matrix.map_mul] at h
    exact Matrix.map_injective (f := algebraMap ℝ ℂ) (FaithfulSMul.algebraMap_injective ℝ ℂ) h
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
  have hrev : ∀ x y, rel S σ y x = conjIdx S σ (rel S σ x y) := rel_swap S σ
  refine ⟨AssociationScheme.ofAlgebra (rel S σ) hne hdiag (conjIdx S σ) hrev hmul hcomm, rfl,
    rfl, fun k => ?_⟩
  have hk : blockIdem S σ k ∈ Submodule.span ℂ (Set.range D) := by
    rw [← hspan]
    exact Submodule.subset_span ⟨k, rfl⟩
  change blockIdem S σ k ∈ Submodule.span ℂ _
  convert hk using 3
  funext v
  ext x y
  simp only [AssociationScheme.adjacency, hD, relAdjC, Delsarte.relAdj, Matrix.map_apply,
    AssociationScheme.ofAlgebra_relation]
  by_cases h : rel S σ x y = v <;> simp [h]

end
end Delsarte.ComplexMatrixPartition

/-! ## From a scheme to a partition (original Theorem 2.6, complex form) -/

namespace Delsarte.AssociationScheme.ComplexCanonicalSpectralData
open Finset Matrix ComplexMatrixPartition
noncomputable section

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I} (D : S.ComplexCanonicalSpectralData)

/-- A complex Hermitian idempotent factors as `B Bᴴ` with orthonormal columns. -/
theorem exists_orthonormal_factor (E : Matrix X X ℂ) (hE : E.IsHermitian) (hEE : E * E = E) :
    ∃ (C : Type u_1) (_ : Fintype C) (_ : DecidableEq C) (B : Matrix X C ℂ),
      B * Bᴴ = E ∧ Bᴴ * B = 1 := by
  classical
  set U : Matrix X X ℂ := (hE.eigenvectorUnitary : Matrix X X ℂ) with hU
  set ev := hE.eigenvalues with hev
  have hstar : star U = Uᴴ := Matrix.star_eq_conjTranspose U
  have hUU : Uᴴ * U = 1 := by
    rw [← hstar]; exact Unitary.coe_star_mul_self hE.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    rw [← hstar]; exact Unitary.coe_mul_star_self hE.eigenvectorUnitary
  have hspec : E = U * Matrix.diagonal (fun j => (ev j : ℂ)) * Uᴴ := by
    have h := hE.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [← hstar]
    convert h using 3
    ext a b
    simp [hev, Matrix.diagonal_apply]
  have hD : Matrix.diagonal (fun j => (ev j : ℂ)) = Uᴴ * E * U := by
    rw [hspec]
    simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
  have hDD : Matrix.diagonal (fun j => (ev j : ℂ)) * Matrix.diagonal (fun j => (ev j : ℂ)) =
      Matrix.diagonal (fun j => (ev j : ℂ)) := by
    rw [hD]
    calc Uᴴ * E * U * (Uᴴ * E * U) = Uᴴ * E * (U * Uᴴ) * E * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * E * U := by rw [hUU', Matrix.mul_one, Matrix.mul_assoc Uᴴ E E, hEE]
  have hev01 : ∀ j, ev j = 0 ∨ ev j = 1 := by
    intro j
    have h := congrFun (congrFun hDD j) j
    simp only [diagonal_mul_diagonal, diagonal_apply_eq] at h
    have h' : (ev j : ℂ) * ((ev j : ℂ) - 1) = 0 := by rw [mul_sub, h]; ring
    rcases mul_eq_zero.mp h' with h' | h'
    · exact Or.inl (by exact_mod_cast h')
    · exact Or.inr (by exact_mod_cast sub_eq_zero.mp h')
  refine ⟨{j : X // ev j = 1}, inferInstance, inferInstance,
    U.submatrix id Subtype.val, ?_, ?_⟩
  · ext x y
    conv_rhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [← Finset.sum_subtype (Finset.univ.filter fun j => ev j = 1) (by simp)
      (fun j => U x j * star (U y j))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hev01 j with h | h <;> simp [h]
  · ext a b
    have h := congrFun (congrFun hUU a.1) b.1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, h,
      Matrix.one_apply, Subtype.ext_iff]

/-- A complex spectral frame: `S_k S_kᴴ = |X| E_k` and `S_kᴴ S_k = |X| I`. -/
structure SpectralFrame (C : I → Type*) [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)] where
  /-- The block `S_k`. -/
  mat : ∀ k, Matrix X (C k) ℂ
  /-- `S_k S_kᴴ = |X| E_k`. -/
  factor : ∀ k, mat k * (mat k)ᴴ = (Fintype.card X : ℂ) • D.projection k
  /-- The columns are orthogonal with squared length `|X|`. -/
  orth : ∀ k, (mat k)ᴴ * mat k = (Fintype.card X : ℂ) • (1 : Matrix (C k) (C k) ℂ)

/-- Every complete complex spectral system admits a spectral frame. -/
theorem exists_spectralFrame :
    ∃ (C : I → Type u_1) (_ : ∀ k, Fintype (C k)) (_ : ∀ k, DecidableEq (C k)),
      Nonempty (D.SpectralFrame C) := by
  have h := fun k => exists_orthonormal_factor (D.projection k) (D.hermitian k)
    (D.idempotent k)
  choose C hF hDec B hB1 hB2 using h
  let := hF
  let := hDec
  have hc : (0 : ℝ) ≤ Fintype.card X := by positivity
  have hsq : ((Real.sqrt (Fintype.card X) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card X) : ℝ) : ℂ) =
      (Fintype.card X : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]; simp
  have hst : star ((Real.sqrt (Fintype.card X) : ℝ) : ℂ) = ((Real.sqrt (Fintype.card X) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  refine ⟨C, hF, hDec, ⟨SpectralFrame.mk
    (fun k => ((Real.sqrt (Fintype.card X) : ℝ) : ℂ) • B k) ?_ ?_⟩⟩
  · intro k
    rw [Matrix.conjTranspose_smul, hst, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, hB1]
  · intro k
    rw [Matrix.conjTranspose_smul, hst, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, hB2]

namespace SpectralFrame
variable {D} {C : I → Type*} [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
variable (F : D.SpectralFrame C)

/-- The complex orthogonal matrix assembled from the blocks of a spectral frame. -/
def toMatrix : Matrix X (Σ k, C k) ℂ := fun x p => F.mat p.1 x p.2

theorem projection_mul_mat (k : I) : D.projection k * F.mat k = F.mat k := by
  have hX := S.card_ne_zero_complex
  have h : (Fintype.card X : ℂ) • D.projection k * F.mat k =
      (Fintype.card X : ℂ) • F.mat k := by
    rw [← F.factor k, Matrix.mul_assoc, F.orth k, Matrix.mul_smul, Matrix.mul_one]
  rw [Matrix.smul_mul] at h
  exact smul_right_injective _ hX h

theorem mat_conjTranspose_mul_mat {k l : I} (hkl : k ≠ l) : (F.mat k)ᴴ * F.mat l = 0 := by
  rw [← F.projection_mul_mat k, ← F.projection_mul_mat l, Matrix.conjTranspose_mul,
    (D.hermitian k).eq, Matrix.mul_assoc, ← Matrix.mul_assoc (D.projection k),
    D.orthogonal k l hkl, Matrix.zero_mul, Matrix.mul_zero]

theorem toMatrix_conjTranspose_mul :
    (F.toMatrix)ᴴ * F.toMatrix = (Fintype.card X : ℂ) • (1 : Matrix (Σ k, C k) _ ℂ) := by
  ext ⟨k, c⟩ ⟨l, d⟩
  change ∑ x, star (F.mat k x c) * F.mat l x d = _
  by_cases hkl : k = l
  · subst hkl
    have h := congrFun (congrFun (F.orth k) c) d
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at h ⊢
    rw [h]
    by_cases hcd : c = d
    · subst hcd; simp
    · simp [hcd]
  · have h := congrFun (congrFun (F.mat_conjTranspose_mul_mat hkl) c) d
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at h
    rw [h]
    simp [hkl]

theorem blockIdem_toMatrix (k : I) :
    blockIdem F.toMatrix Sigma.fst k = D.projection k := by
  have hX := S.card_ne_zero_complex
  ext x y
  have h := congrFun (congrFun (F.factor k) x) y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    smul_eq_mul] at h
  simp only [blockIdem, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    diagonal_apply, toMatrix, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · simp only [ite_true]
    rw [h]
    field_simp
  · intro l _ hlk
    simp [hlk]
  · simp

theorem toMatrix_mul_conjTranspose :
    F.toMatrix * (F.toMatrix)ᴴ = (Fintype.card X : ℂ) • (1 : Matrix X X ℂ) := by
  have hX := S.card_ne_zero_complex
  have hb : ∑ k, blockIdem F.toMatrix Sigma.fst k = 1 := by
    simp only [F.blockIdem_toMatrix, D.complete]
  ext x y
  have := congrFun (congrFun hb x) y
  simp only [blockIdem, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum] at this
  rw [Finset.sum_comm] at this
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← this]
  field_simp

/-- The value map of the frame partition is `f(x, y)_k = Q_k(r(x, y)) / |X|`. -/
theorem value_toMatrix (x y : X) :
    value F.toMatrix Sigma.fst x y = fun k => D.Q (S.relation x y) k / Fintype.card X := by
  funext k
  simp only [value, F.blockIdem_toMatrix, D.projection_apply]

omit [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)] F in
/-- Distinct relations have distinct rows of `Q`. -/
theorem Q_row_injective : Function.Injective fun i : I => fun k => D.Q i k := by
  intro i j h
  have hX := S.card_ne_zero_complex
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

/-- **Original Theorem 2.6, complex form.** For every association scheme with a
complex spectral frame, the column partition of the assembled matrix `S`
(`S Sᴴ = Sᴴ S = |X| I`) is of type `(n, n)`, and its relations are exactly the
relations of the scheme. -/
theorem partition_of_scheme :
    (F.toMatrix)ᴴ * F.toMatrix = (Fintype.card X : ℂ) • 1 ∧
      F.toMatrix * (F.toMatrix)ᴴ = (Fintype.card X : ℂ) • 1 ∧
      (values F.toMatrix Sigma.fst).card = Fintype.card I ∧
      (∀ x y, value F.toMatrix Sigma.fst x x = value F.toMatrix Sigma.fst y y) ∧
      ∀ x y x' y', value F.toMatrix Sigma.fst x y = value F.toMatrix Sigma.fst x' y' ↔
        S.relation x y = S.relation x' y' := by
  have hX := S.card_ne_zero_complex
  have hinj : ∀ i j : I, (fun k => D.Q i k / (Fintype.card X : ℂ)) =
      (fun k => D.Q j k / Fintype.card X) → i = j := by
    intro i j h
    apply Q_row_injective (D := D)
    funext k
    have := congrFun h k
    simpa [div_left_inj₀ hX] using this
  refine ⟨F.toMatrix_conjTranspose_mul, F.toMatrix_mul_conjTranspose, ?_, ?_, ?_⟩
  · have hv : values F.toMatrix Sigma.fst =
        univ.image fun i : I => fun k => D.Q i k / (Fintype.card X : ℂ) := by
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

end SpectralFrame
end
end Delsarte.AssociationScheme.ComplexCanonicalSpectralData
