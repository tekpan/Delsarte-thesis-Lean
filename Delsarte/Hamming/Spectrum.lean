module
public import Delsarte.Hamming.Scheme
public import Delsarte.Hamming.Krawtchouk
public import Delsarte.AssociationScheme.Orthogonality

@[expose] public section

/-!
# The eigenmatrices of the Hamming scheme (original Theorems 4.1 and 4.2)

For a coordinate set `T ⊆ ι` let `E_T` be the tensor product, over the coordinates,
of `I - J/q` (for `t ∈ T`) and `J/q` (for `t ∉ T`). These are pairwise orthogonal
idempotents summing to the identity, and

`E_j = ∑_{|T| = j} E_T`

are the primitive idempotents of `H(n, q)`. We compute

* `q^n E_j(x, y) = K_j(d(x, y))`, so the second eigenmatrix is `Q_j(i) = K_j(i)`;
* `A_i = ∑_j K_i(j) E_j`, so the first eigenmatrix is `P_i(j) = K_i(j)`.

Everything is proved from scratch: the canonical spectral data is *constructed*
explicitly, and the general theory of Chapter 2 then yields the valencies,
multiplicities, and the orthogonality and symmetry relations of the Krawtchouk
numbers as corollaries.
-/

namespace Delsarte.Hamming
open Finset

noncomputable section

section Tensor

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]

/-- The coordinate factor of `E_T`: `δ - 1/q` on `T` and `1/q` off `T`. -/
def factor (T : Finset ι) (t : ι) (a c : F) : ℝ :=
  if t ∈ T then (if a = c then 1 else 0) - (Fintype.card F : ℝ)⁻¹
  else (Fintype.card F : ℝ)⁻¹

/-- The tensor idempotent `E_T`. -/
def tensorIdempotent (T : Finset ι) : Matrix (ι → F) (ι → F) ℝ :=
  Matrix.of fun x y => ∏ t, factor T t (x t) (y t)

/-- A product over all coordinates of a two-case expression, summed over all
coordinate sets, is the product of the sums of the two cases. -/
theorem sum_prod_ite {R : Type*} [CommRing R] (f g : ι → R) :
    ∑ T : Finset ι, ∏ t, (if t ∈ T then f t else g t) = ∏ t, (f t + g t) := by
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro T _
  rw [← Finset.prod_mul_prod_compl T]
  congr 1
  · exact Finset.prod_congr rfl fun t ht => by simp [ht]
  · exact Finset.prod_congr rfl fun t ht => by simp [Finset.mem_compl.mp ht]

omit [Fintype ι] in
/-- The one-coordinate multiplication table of `I - J/q` and `J/q`. -/
theorem sum_factor_mul_factor [Nonempty F] (T T' : Finset ι) (t : ι) (a b : F) :
    ∑ c, factor T t a c * factor T' t c b =
      if (t ∈ T ↔ t ∈ T') then factor T t a b else 0 := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases h₁ : t ∈ T <;> by_cases h₂ : t ∈ T' <;>
    simp [factor, h₁, h₂, sub_mul, mul_sub, Finset.sum_sub_distrib]

/-- **Orthogonality of the tensor idempotents.** -/
theorem tensorIdempotent_mul [Nonempty F] (T T' : Finset ι) :
    tensorIdempotent (F := F) T * tensorIdempotent T' =
      if T = T' then tensorIdempotent T else 0 := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [tensorIdempotent, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t c => factor T t (x t) c * factor T' t c (y t))]
  simp_rw [sum_factor_mul_factor]
  split_ifs with h
  · subst h
    simp [Matrix.of_apply]
  · obtain ⟨t, ht⟩ : ∃ t, ¬(t ∈ T ↔ t ∈ T') := by
      by_contra hne
      push Not at hne
      exact h (Finset.ext hne)
    rw [Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

/-- **Completeness of the tensor idempotents.** -/
theorem sum_tensorIdempotent :
    ∑ T : Finset ι, tensorIdempotent (F := F) T = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [tensorIdempotent, Matrix.of_apply, factor]
  rw [sum_prod_ite]
  simp only [sub_add_cancel, Finset.prod_boole, Finset.mem_univ, true_implies,
    Matrix.one_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (funext h₁) h₂
  · exact absurd (congrFun h₂) h₁
  · rfl

/-- The entries of `E_T`. -/
theorem tensorIdempotent_apply [Nonempty F] (T : Finset ι) (x y : ι → F) :
    tensorIdempotent T x y = ((Fintype.card F : ℝ)⁻¹) ^ Fintype.card ι *
      ∏ t ∈ T, (if t ∈ univ.filter (fun t => x t ≠ y t) then (-1 : ℝ)
        else (Fintype.card F : ℝ) - 1) := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h : ∀ t, factor T t (x t) (y t) = (Fintype.card F : ℝ)⁻¹ *
      (if t ∈ T then (if t ∈ univ.filter (fun t => x t ≠ y t) then (-1 : ℝ)
        else (Fintype.card F : ℝ) - 1) else 1) := by
    intro t
    by_cases hT : t ∈ T <;> by_cases hxy : x t = y t <;> simp [factor, hT, hxy]
    field_simp
  simp only [tensorIdempotent, Matrix.of_apply, h, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Finset.prod_ite_mem_eq]

end Tensor

section Scheme

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]

/-- The size of a coordinate set as an index in `Fin (n + 1)`. -/
def cardIndex (T : Finset ι) : Fin (Fintype.card ι + 1) :=
  ⟨T.card, Nat.lt_succ_of_le (Finset.card_le_univ T)⟩

omit [DecidableEq ι] in
theorem filter_cardIndex (j : Fin (Fintype.card ι + 1)) :
    univ.filter (fun T : Finset ι => cardIndex T = j) = powersetCard j univ := by
  ext T
  simp [cardIndex, Fin.ext_iff, mem_powersetCard]

/-- The `j`th primitive idempotent `E_j = ∑_{|T| = j} E_T` of `H(n, q)`. -/
def idempotent (j : Fin (Fintype.card ι + 1)) : Matrix (ι → F) (ι → F) ℝ :=
  ∑ T ∈ univ.filter (fun T : Finset ι => cardIndex T = j), tensorIdempotent T

/-- `E_i E_j = δ_{ij} E_i`. -/
theorem idempotent_mul [Nonempty F] (j k : Fin (Fintype.card ι + 1)) :
    idempotent (F := F) j * idempotent k = if j = k then idempotent j else 0 := by
  unfold idempotent
  rw [Finset.sum_mul_sum]
  simp_rw [tensorIdempotent_mul]
  simp only [Finset.sum_ite_eq]
  split_ifs with h
  · subst h
    exact Finset.sum_congr rfl fun T hT => by simp [hT]
  · refine Finset.sum_eq_zero fun T hT => ?_
    have hT' : T ∉ univ.filter (fun T : Finset ι => cardIndex T = k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      rw [hT]
      exact h
    simp [hT']

/-- `∑_j E_j = I`. -/
theorem sum_idempotent : ∑ j, idempotent (ι := ι) (F := F) j = 1 := by
  unfold idempotent
  rw [Finset.sum_fiberwise univ cardIndex tensorIdempotent, sum_tensorIdempotent]

/-- **Original (4.6).** `q^n E_j(x, y) = K_j(d(x, y))`, written with `q^{-n}`. -/
theorem idempotent_apply [Nonempty F] (j : Fin (Fintype.card ι + 1)) (x y : ι → F) :
    idempotent j x y = ((Fintype.card F : ℝ)⁻¹) ^ Fintype.card ι *
      (krawtchouk (Fintype.card ι) (Fintype.card F) j (hammingDist x y) : ℝ) := by
  unfold idempotent
  rw [Matrix.sum_apply, filter_cardIndex]
  simp_rw [tensorIdempotent_apply]
  rw [← Finset.mul_sum, sum_powersetCard_prod_eq_krawtchouk]
  rfl

/-- `|X| E_j(x, y) = K_j(d(x, y))`. -/
theorem card_mul_idempotent_apply [Nonempty F] (j : Fin (Fintype.card ι + 1))
    (x y : ι → F) :
    (Fintype.card (ι → F) : ℝ) * idempotent j x y =
      (krawtchouk (Fintype.card ι) (Fintype.card F) j (hammingDist x y) : ℝ) := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [idempotent_apply, Fintype.card_fun, Nat.cast_pow, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hq, one_pow, one_mul]

variable [Nontrivial F]

/-- The second eigenmatrix of `H(n, q)`: `Q_j(i) = K_j(i)`. -/
def secondEigenmatrix : Matrix (Fin (Fintype.card ι + 1)) (Fin (Fintype.card ι + 1)) ℝ :=
  Matrix.of fun i j => (krawtchouk (Fintype.card ι) (Fintype.card F) j i : ℝ)

/-- The adjacency matrix of `H(n, q)` as a combination of the `E_j`
(original Theorem 4.2): `A_i = ∑_j K_i(j) E_j`. -/
theorem adjacency_eq_sum (i : Fin (Fintype.card ι + 1)) :
    (scheme (ι := ι) (F := F)).adjacency ℝ i =
      ∑ j : Fin (Fintype.card ι + 1),
        (krawtchouk (Fintype.card ι) (Fintype.card F) i j : ℝ) • idempotent j := by
  ext x y
  rw [scheme_adjacency_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, idempotent, Matrix.sum_apply, Finset.mul_sum]
  have hf : ∀ c : Fin (Fintype.card ι + 1),
      ∑ T ∈ univ.filter (fun T : Finset ι => cardIndex T = c),
        (krawtchouk (Fintype.card ι) (Fintype.card F) i c : ℝ) * tensorIdempotent (F := F) T x y =
      ∑ T ∈ univ.filter (fun T : Finset ι => cardIndex T = c),
        (krawtchouk (Fintype.card ι) (Fintype.card F) i (cardIndex T) : ℝ) *
          tensorIdempotent (F := F) T x y :=
    fun c => Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
  rw [Finset.sum_congr rfl fun c _ => hf c, Finset.sum_fiberwise univ cardIndex
    (fun T => (krawtchouk (Fintype.card ι) (Fintype.card F) i (cardIndex T) : ℝ) *
      tensorIdempotent (F := F) T x y)]
  simp only [cardIndex]
  -- expand the Krawtchouk number as a sum over coordinate sets `S` of size `i`
  simp_rw [← sum_powersetCard_prod_eq_krawtchouk (R := ℝ), Finset.sum_mul]
  rw [Finset.sum_comm]
  set q : ℝ := (Fintype.card F : ℝ) with hq_def
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let D : Finset ι := univ.filter fun t => x t ≠ y t
  have key : ∀ S : Finset ι,
      ∑ T : Finset ι, (∏ t ∈ S, if t ∈ T then (-1 : ℝ) else q - 1) *
        tensorIdempotent T x y = if S = D then 1 else 0 := by
    intro S
    have h₁ : ∀ T : Finset ι, (∏ t ∈ S, if t ∈ T then (-1 : ℝ) else q - 1) *
        tensorIdempotent T x y =
        ∏ t, if t ∈ T then (if t ∈ S then -1 else 1) * factor T t (x t) (y t)
          else (if t ∈ S then q - 1 else 1) * factor T t (x t) (y t) := by
      intro T
      rw [← Finset.prod_ite_mem_eq, tensorIdempotent, Matrix.of_apply,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      by_cases hS : t ∈ S <;> by_cases hT : t ∈ T <;> simp [hS, hT]
    simp_rw [h₁]
    have h₂ : ∀ T : Finset ι, (∏ t, if t ∈ T then (if t ∈ S then -1 else 1) *
          factor T t (x t) (y t)
          else (if t ∈ S then q - 1 else 1) * factor T t (x t) (y t)) =
        ∏ t, if t ∈ T then (if t ∈ S then -1 else 1) *
          ((if x t = y t then 1 else 0) - q⁻¹)
          else (if t ∈ S then q - 1 else 1) * q⁻¹ := by
      intro T
      refine Finset.prod_congr rfl fun t _ => ?_
      by_cases hT : t ∈ T <;> simp [hT, factor, hq_def]
    simp_rw [h₂]
    rw [sum_prod_ite]
    have h₃ : ∀ t, ((if t ∈ S then -1 else 1) * ((if x t = y t then 1 else 0) - q⁻¹) +
        (if t ∈ S then q - 1 else 1) * q⁻¹ : ℝ) = if (t ∈ S ↔ t ∈ D) then 1 else 0 := by
      intro t
      by_cases hS : t ∈ S <;> by_cases hxy : x t = y t <;>
        simp [hS, hxy, D] <;> field_simp <;> ring
    simp_rw [h₃]
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies]
    congr 1
    exact propext ⟨fun h => Finset.ext h, fun h t => by rw [h]⟩
  simp_rw [key]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
  have hD : D.card = hammingDist x y := rfl
  rw [hD]

variable (ι F) in
/-- **Original Theorem 4.1.** The primitive idempotents of `H(n, q)`, with second
eigenmatrix given by the Krawtchouk numbers. -/
def spectralData : (scheme (ι := ι) (F := F)).CanonicalSpectralData where
  projection := idempotent (ι := ι) (F := F)
  Q := secondEigenmatrix (ι := ι) (F := F)
  symmetric j := by
    refine Matrix.IsSymm.ext fun x y => ?_
    rw [idempotent_apply, idempotent_apply, hammingDist_comm]
  idempotent j := by simp [idempotent_mul]
  expansion j := by
    ext x y
    rw [Matrix.smul_apply, smul_eq_mul, card_mul_idempotent_apply, Matrix.sum_apply]
    simp only [Matrix.smul_apply, scheme_adjacency_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, secondEigenmatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single (distIndex x y)]
    · simp
    · intro b _ hb
      have h : hammingDist x y ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [h]
    · simp
  principal := by
    ext x y
    rw [Matrix.smul_apply, smul_eq_mul, card_mul_idempotent_apply]
    simp
  nonzero j := by
    intro h
    let x : ι → F := fun _ => Classical.arbitrary F
    have hx := congrFun (congrFun h x) x
    rw [idempotent_apply, Matrix.zero_apply, hammingDist_self, krawtchouk_zero_right] at hx
    have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
    have hc : (Fintype.card ι).choose j ≠ 0 :=
      (Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)).ne'
    have : ((Fintype.card F : ℝ)⁻¹) ^ Fintype.card ι *
        (((Fintype.card F : ℝ) - 1) ^ (j : ℕ) * ((Fintype.card ι).choose j : ℝ)) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero (by linarith)))
        (mul_ne_zero (pow_ne_zero _ (by linarith)) (by exact_mod_cast hc))
    exact this (by exact_mod_cast hx)
  orthogonal i j hij := by simp [idempotent_mul, hij]
  complete := sum_idempotent
  independent := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (· * idempotent i) hg
    simp only [Finset.sum_mul, smul_mul_assoc, idempotent_mul, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_mul] at h
    by_contra hgi
    have hx := congrFun (congrFun ((smul_eq_zero.mp h).resolve_left hgi)
      (fun _ => Classical.arbitrary F)) (fun _ => Classical.arbitrary F)
    rw [idempotent_apply, Matrix.zero_apply, hammingDist_self, krawtchouk_zero_right] at hx
    have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
    have hc : (Fintype.card ι).choose i ≠ 0 :=
      (Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt)).ne'
    have : ((Fintype.card F : ℝ)⁻¹) ^ Fintype.card ι *
        (((Fintype.card F : ℝ) - 1) ^ (i : ℕ) * ((Fintype.card ι).choose i : ℝ)) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero (by linarith)))
        (mul_ne_zero (pow_ne_zero _ (by linarith)) (by exact_mod_cast hc))
    exact this (by exact_mod_cast hx)
  spanning A hA := by
    obtain ⟨c, rfl⟩ := ((scheme (ι := ι) (F := F)).mem_adjacencySpan_iff ℝ A).mp hA
    refine ⟨fun j => ∑ i, c i * (krawtchouk (Fintype.card ι) (Fintype.card F) i j : ℝ), ?_⟩
    simp_rw [adjacency_eq_sum, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]

end Scheme

end

end Delsarte.Hamming
