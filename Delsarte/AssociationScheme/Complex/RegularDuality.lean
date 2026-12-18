module
public import Delsarte.AssociationScheme.Complex.MatrixPartitions
public import Delsarte.AssociationScheme.Complex.CharacteristicMatrices

@[expose] public section

/-!
# Duality of regular schemes (original Theorem 2.8)

Let `(X, R)` be a commutative association scheme and let `S ∈ ℂ(X, X')` be the matrix
assembled from a complex spectral frame, so `S Sᴴ = Sᴴ S = |X| I` and the column
classes `X'_k` (the blocks of the frame) give the primitive idempotents
`E_k = |X|⁻¹ S_k S_kᴴ`. Fix a point `e ∈ X` and let `τ(X, e)` be the partition of
`X` into the classes `X_i = {x | (e, x) ∈ R_i}`.

The scheme is **regular with respect to `e` and `S`** if the row of `e` in `S` is the
all-one vector, and the partition `τ(X, e)` of the rows is regular with respect to
`Sᴴ`: with `J'_i = |X|⁻¹ (S^{(i)})ᴴ S^{(i)}` and `f'(x', y') = (J'_i(x', y'))_i`, the set
of values `{f'(x', y') | x' ∈ X'}` does not depend on `y'`. We also fix a column `e'`
of `S` that is the all-one vector (it spans the block of `E_0`).

**Theorem 2.8.** Then `f'` takes exactly `n + 1` values, `f'(x', x')` is constant, so
the relations `R'` of `τ(X, e)` with respect to `Sᴴ` form an association scheme on
`X'` with `n` classes (Theorem 2.7), whose Bose–Mesner algebra contains every `J'_i`.
Moreover `f'(x', e') = |X|⁻¹ conj(P_k(·))` for `x' ∈ X'_k` (original (2.41)), so the
relation of `(x', e')` determines the block of `x'`: `τ(X', e') = π(X', S)`. The
dual valency of the class of `X'_k` is `|X'_k| = μ_k`, and the second eigenmatrix of
the dual scheme is read off from `f'(·, e')`, which is the conjugate of `P`
(`Q' = P` in the thesis, where the pairing is taken with the conjugate).
-/

open Finset Matrix

namespace Delsarte.AssociationScheme.ComplexCanonicalSpectralData.SpectralFrame
open Delsarte.ComplexMatrixPartition
variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I} {D : S.ComplexCanonicalSpectralData}
variable {C : I → Type*} [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
variable (F : D.SpectralFrame C)

noncomputable section

/-- The relation index of the partition `τ(X, e)`: `x ↦ i` when `(e, x) ∈ R_i`. -/
def tau (e : X) : X → I := S.relation e

/-- **Regularity (Section 2.6.2).** The row of `e` is the all-one vector, and the
values of `f'` in each column `y'` are the same as in the column `e'`. -/
structure IsRegular (e : X) (e' : Σ k, C k) : Prop where
  /-- The row `S^{(0)}` for `X_0 = {e}` is the all-one vector. -/
  row_one : ∀ x', F.toMatrix e x' = 1
  /-- The column `e'` is the all-one vector. -/
  col_one : ∀ x, F.toMatrix x e' = 1
  /-- `τ(X, e)` is regular with respect to `Sᴴ`. -/
  regular : ∀ y', (Set.range fun x' => value (F.toMatrix)ᴴ (S.relation e) x' y') =
    Set.range fun x' => value (F.toMatrix)ᴴ (S.relation e) x' e'

include F in
/-- `|X'| = |X|`. -/
theorem card_sigma : Fintype.card (Σ k, C k) = Fintype.card X := by
  have h1 := congrArg Matrix.trace F.toMatrix_conjTranspose_mul
  have h2 := congrArg Matrix.trace F.toMatrix_mul_conjTranspose
  rw [Matrix.trace_mul_comm, h2, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_one] at h1
  simp only [smul_eq_mul] at h1
  exact_mod_cast (mul_left_cancel₀ S.card_ne_zero_complex h1).symm

/-- `A_i S_k = P_k(i) S_k`. -/
theorem adjacency_mul_mat (i k : I) :
    S.adjacency ℂ i * F.mat k = D.P k i • F.mat k := by
  rw [← F.projection_mul_mat k, ← Matrix.mul_assoc, D.adjacency_mul_projection,
    Matrix.smul_mul, F.projection_mul_mat]

/-- If the row of `e` is all ones, then `Σ_{x ∈ X_i} S(x, x') = P_k(i)` for
`x' ∈ X'_k`. -/
theorem sum_class_toMatrix {e : X} (hrow : ∀ x', F.toMatrix e x' = 1) (i : I)
    (x' : Σ k, C k) :
    ∑ x, (if S.relation e x = i then (1 : ℂ) else 0) * F.toMatrix x x' = D.P x'.1 i := by
  have h := congrFun (congrFun (F.adjacency_mul_mat i x'.1) e) x'.2
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
  have hr := hrow x'
  simp only [toMatrix] at hr
  rw [hr, mul_one] at h
  rw [← h]
  refine Fintype.sum_congr _ _ fun x => ?_
  simp [AssociationScheme.adjacency, toMatrix]

/-- **Original (2.41).** `f'(x', e') = |X|⁻¹ conj(P_k(·))` for `x' ∈ X'_k`. -/
theorem value_col {e : X} {e' : Σ k, C k} (hrow : ∀ x', F.toMatrix e x' = 1)
    (hcol : ∀ x, F.toMatrix x e' = 1) (x' : Σ k, C k) :
    value (F.toMatrix)ᴴ (S.relation e) x' e' =
      fun i => star (D.P x'.1 i) / Fintype.card X := by
  funext i
  have h := F.sum_class_toMatrix hrow i x'
  simp only [value, blockIdem, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, star_star, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hcol, mul_one, F.card_sigma]
  rw [← h, star_sum, div_eq_inv_mul]
  congr 1
  refine Fintype.sum_congr _ _ fun x => ?_
  by_cases hx : S.relation e x = i <;> simp [hx]

omit [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)] F in
/-- Distinct primitive idempotents have distinct rows of `P`. -/
theorem P_row_injective : Function.Injective fun k : I => fun i => D.P k i := by
  intro k l h
  have hX := S.card_ne_zero_complex
  have hPQ := D.P_mul_Q
  have hk := congrFun (congrFun hPQ k) k
  have hl := congrFun (congrFun hPQ l) k
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hk hl
  have hrow : ∀ i, D.P k i = D.P l i := fun i => congrFun h i
  simp only [hrow] at hk
  rw [hk] at hl
  by_contra hkl
  simp [hX] at hl
  exact hkl hl.symm

/-- **Original Theorem 2.8, `τ(X', e') = π(X', S)`.** The value `f'(x', e')` determines
the block of `x'`. -/
theorem value_col_eq_iff {e : X} {e' : Σ k, C k} (hrow : ∀ x', F.toMatrix e x' = 1)
    (hcol : ∀ x, F.toMatrix x e' = 1) (x' y' : Σ k, C k) :
    value (F.toMatrix)ᴴ (S.relation e) x' e' = value (F.toMatrix)ᴴ (S.relation e) y' e' ↔
      x'.1 = y'.1 := by
  rw [F.value_col hrow hcol, F.value_col hrow hcol]
  constructor
  · intro h
    apply P_row_injective (D := D)
    funext i
    have := congrFun h i
    rw [div_left_inj₀ S.card_ne_zero_complex] at this
    exact star_injective this
  · intro h
    rw [h]

include F in
/-- Every block of the frame is nonempty. -/
theorem nonempty_block (k : I) : Nonempty (C k) := by
  have h := F.card_col k
  rw [D.multiplicity_eq_real] at h
  have hpos := D.realMultiplicity_pos k
  have h' : (Fintype.card (C k) : ℝ) = D.realMultiplicity k := by exact_mod_cast h
  have : (0 : ℝ) < Fintype.card (C k) := by rw [h']; exact hpos
  exact Fintype.card_pos_iff.mp (by exact_mod_cast this)

/-- **Original Theorem 2.8.** If the scheme is regular with respect to `e` and to the
frame matrix `S`, then the relations of `τ(X, e)` with respect to `Sᴴ` form an
association scheme on `X'` with as many classes as the original one, whose
Bose–Mesner algebra contains the idempotents `J'_i`; `f'(x', e')` is `|X|⁻¹` times the
conjugate of the row `k` of `P` for `x' ∈ X'_k`, so that `τ(X', e') = π(X', S)`; and
the class of `X'_k` has `μ_k` elements. -/
theorem regular_dual [Nonempty (Σ k, C k)] {e : X} {e' : Σ k, C k} (hreg : F.IsRegular e e') :
    (∃ S' : AssociationScheme (Σ k, C k) (Idx (F.toMatrix)ᴴ (S.relation e)),
        S'.relation = rel (F.toMatrix)ᴴ (S.relation e) ∧
        ∀ i, blockIdem (F.toMatrix)ᴴ (S.relation e) i ∈ S'.boseMesner ℂ) ∧
      Fintype.card (Idx (F.toMatrix)ᴴ (S.relation e)) = Fintype.card I ∧
      (∀ x', value (F.toMatrix)ᴴ (S.relation e) x' e' =
        fun i => star (D.P x'.1 i) / Fintype.card X) ∧
      (∀ x' y', rel (F.toMatrix)ᴴ (S.relation e) x' e' =
        rel (F.toMatrix)ᴴ (S.relation e) y' e' ↔ x'.1 = y'.1) ∧
      ∀ k, ((univ.filter fun x' : Σ k, C k => x'.1 = k).card : ℂ) = D.multiplicity k := by
  have hX := S.card_ne_zero_complex
  set M := F.toMatrix
  set N := Mᴴ
  have hcard' : (Fintype.card (Σ k, C k) : ℂ) = Fintype.card X := by
    exact_mod_cast F.card_sigma
  have hS : Nᴴ * N = (Fintype.card (Σ k, C k) : ℂ) • (1 : Matrix X X ℂ) := by
    rw [Matrix.conjTranspose_conjTranspose, hcard']; exact F.toMatrix_mul_conjTranspose
  have hS' : N * Nᴴ = (Fintype.card (Σ k, C k) : ℂ) • (1 : Matrix (Σ k, C k) _ ℂ) := by
    rw [Matrix.conjTranspose_conjTranspose, hcard']; exact F.toMatrix_conjTranspose_mul
  have hX' : (Fintype.card (Σ k, C k) : ℂ) ≠ 0 := by rw [hcard']; exact hX
  have hσ : Function.Surjective (S.relation e) := by
    intro i
    have h := S.valency_count i e
    have hpos := S.valency_pos i
    rw [← h] at hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  have hvals : values N (S.relation e) =
      univ.image fun k : I => fun i => star (D.P k i) / (Fintype.card X : ℂ) := by
    ext v
    simp only [values, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x', y'⟩, rfl⟩
      have hm : value N (S.relation e) x' y' ∈
          Set.range fun z' => value N (S.relation e) z' y' := ⟨x', rfl⟩
      rw [hreg.regular y'] at hm
      obtain ⟨z', hz'⟩ := hm
      exact ⟨z'.1, by rw [← F.value_col hreg.row_one hreg.col_one z']; exact hz'⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨c⟩ := F.nonempty_block k
      exact ⟨(⟨k, c⟩, e'), F.value_col hreg.row_one hreg.col_one _⟩
  have hinj : Function.Injective fun k : I => fun i => star (D.P k i) / (Fintype.card X : ℂ) := by
    intro k l h
    apply P_row_injective (D := D)
    funext i
    have := congrFun h i
    rw [div_left_inj₀ hX] at this
    exact star_injective this
  have hcard : (values N (S.relation e)).card = Fintype.card I := by
    rw [hvals, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hconst : ∀ x' y', value N (S.relation e) x' x' = value N (S.relation e) y' y' := by
    have key : ∀ y', value N (S.relation e) y' y' = value N (S.relation e) e' e' := by
      intro y'
      have hm : value N (S.relation e) y' y' ∈
          Set.range fun z' => value N (S.relation e) z' y' := ⟨y', rfl⟩
      rw [hreg.regular y'] at hm
      obtain ⟨z', hz'⟩ := hm
      have hs1 := sum_value (S.relation e) hS' hX' y' y'
      have hs2 := sum_value (S.relation e) hS' hX' z' e'
      rw [← hz'] at hs1
      rw [hs1] at hs2
      have hze : z' = e' := by
        by_contra h
        simp [h] at hs2
      rw [← hz', hze]
    intro x' y'
    rw [key x', key y']
  obtain ⟨S', hrel, -, hmem⟩ := exists_scheme (S := N) (S.relation e) hS hS' hσ hcard hconst
  refine ⟨⟨S', hrel, hmem⟩, ?_, F.value_col hreg.row_one hreg.col_one, ?_, ?_⟩
  · rw [Fintype.card_coe, hcard]
  · intro x' y'
    rw [← F.value_col_eq_iff hreg.row_one hreg.col_one x' y']
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  · intro k
    rw [← F.card_col k]
    have hf : (univ.filter fun x' : Σ k, C k => x'.1 = k) =
        (univ : Finset (C k)).map ⟨Sigma.mk k, sigma_mk_injective⟩ := by
      ext ⟨l, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro rfl; exact ⟨c, rfl⟩
      · rintro ⟨c', hc'⟩; exact (congrArg Sigma.fst hc').symm
    rw [hf, Finset.card_map, Finset.card_univ]

/-- **Involution in Theorem 2.8.** The column partition `π(X', S)` is regular with
respect to `S` itself: for every `y`, the values `f(x, y) = |X|⁻¹ Q(r(x, y))` over `x`
are the `n + 1` rows of `Q` divided by `|X|`, independently of `y`. Together with the
all-one row `e'` and column `e` of `Sᴴ`, this is the regularity of the dual scheme
with respect to `e'` and `Sᴴ`. -/
theorem regular_frame (y z : X) :
    (Set.range fun x => value F.toMatrix Sigma.fst x y) =
      Set.range fun x => value F.toMatrix Sigma.fst x z := by
  have hall : ∀ w : X, (Set.range fun x => value F.toMatrix Sigma.fst x w) =
      Set.range fun i : I => fun k => D.Q i k / Fintype.card X := by
    intro w
    ext v
    simp only [Set.mem_range, F.value_toMatrix]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      have h := card_relation_to S i w
      have hpos := S.valency_pos i
      rw [← h] at hpos
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨x, by rw [(Finset.mem_filter.mp hx).2]⟩
  rw [hall y, hall z]

end
end Delsarte.AssociationScheme.ComplexCanonicalSpectralData.SpectralFrame
