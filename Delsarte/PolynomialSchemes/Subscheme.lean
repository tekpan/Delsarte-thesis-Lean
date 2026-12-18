module
public import Delsarte.PolynomialSchemes.Strength
public import Delsarte.AssociationScheme.Converse

@[expose] public section

/-!
# The subscheme theorem

Original Theorem 5.25. Let `Y` be a design of degree `s` and maximum strength
`t ≥ 2s - 2` in a Q-polynomial scheme. Then the restriction of the scheme to `Y`,
with the `s + 1` relations `R_i ∩ Y²` for `i = 0` and the `s` classes occurring in
`Y`, is an association scheme with `s` classes (`subscheme`).

The proof follows the thesis, with one simplification. By Theorem 5.18 the
characteristic matrices satisfy `H_kᵀ H_l = δ_{kl} |Y| I` for `k, l ≤ s - 1`, so the
matrices `J_k = |Y|⁻¹ H_k H_kᵀ`, `k < s`, together with `J_s = I - Σ_{k<s} J_k` are
mutually orthogonal idempotents (the thesis completes `G_{s-1}` to a square orthogonal
matrix instead). They are nonzero: `J_s = 0` would make the Wilson polynomial
`Ψ_{s-1}` vanish at the `s` nodes of the classes occurring in `Y`. By Theorem 3.13
they lie in the span `V` of the restricted adjacency matrices, which has dimension at
most `s + 1`; hence they span `V`. So `V` is a commutative algebra, and Theorem 2.1
gives the scheme.
-/

namespace Delsarte.AssociationScheme
open Finset Polynomial Matrix Delsarte.PolynomialTheory
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
variable {S : AssociationScheme X (Fin (n + 1))}

namespace CanonicalSpectralData
variable (D : S.CanonicalSpectralData)

/-- A scheme with canonical spectral data is symmetric: every adjacency matrix is a
combination of the symmetric projections. -/
theorem isSymmetric (D : S.CanonicalSpectralData) : S.IsSymmetric := by
  intro x y
  have h : ∀ i, (S.adjacency ℝ i)ᵀ = S.adjacency ℝ i := by
    intro i
    rw [← D.P_expansion i, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_smul, (D.symmetric j).eq]
  have := congrFun (congrFun (h (S.relation x y)) y) x
  simp only [Matrix.transpose_apply, adjacency, ite_true] at this
  by_contra hne
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hne))] at this
  exact one_ne_zero this

variable {D}

/-- The relation indices of the restriction to `Y`: `0` and the classes occurring in
`Y`. -/
abbrev SubIdx (Y : Finset X) := {i : Fin (n + 1) // i = 0 ∨ i ∈ degreeSet (S := S) Y}

instance (Y : Finset X) : Zero (SubIdx (S := S) Y) := ⟨⟨0, Or.inl rfl⟩⟩

@[simp] theorem SubIdx.zero_val (Y : Finset X) : ((0 : SubIdx (S := S) Y) : Fin (n + 1)) = 0 :=
  rfl

/-- The relation of two points of `Y`, as an index of the restriction. -/
def subRel (Y : Finset X) (y y' : Y) : SubIdx (S := S) Y :=
  ⟨S.relation y y', by
    by_cases h : (y : X) = y'
    · left
      exact (S.diagonal _ _).mpr h
    · right
      simp only [degreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h0 => h ((S.diagonal _ _).mp h0),
        innerDistribution_ne_zero_of_mem Y y y' y.2 y'.2 rfl⟩⟩

@[simp] theorem subRel_val (Y : Finset X) (y y' : Y) :
    (subRel (S := S) Y y y' : Fin (n + 1)) = S.relation y y' := rfl

theorem card_subIdx (Y : Finset X) :
    Fintype.card (SubIdx (S := S) Y) = S.degree Y + 1 := by
  classical
  rw [Fintype.card_subtype]
  have : (univ.filter fun i : Fin (n + 1) => i = 0 ∨ i ∈ degreeSet (S := S) Y) =
      insert 0 (degreeSet (S := S) Y) := by
    ext i
    simp
  rw [this, Finset.card_insert_of_notMem (by simp [degreeSet])]
  rfl

/-- A class occurring in `Y` is realized by a pair of points of `Y`. -/
theorem exists_pair_of_innerDistribution_ne_zero (Y : Finset X) (i : Fin (n + 1))
    (h : S.innerDistribution Y i ≠ 0) : ∃ y ∈ Y, ∃ y' ∈ Y, S.relation y y' = i := by
  by_contra hcon
  push Not at hcon
  apply h
  simp only [innerDistribution, subsetForm_eq_sum, adjacency]
  rw [div_eq_zero_iff]
  left
  refine Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun y' hy' => ?_
  simp [hcon y hy y' hy']

/-- The restriction to `Y` of the adjacency matrix of a relation index. -/
theorem restrict_adjacency (Y : Finset X) (i : Fin (n + 1)) :
    SpectralFrame.restrict Y (S.adjacency ℝ i) =
      if h : i = 0 ∨ i ∈ degreeSet (S := S) Y then relAdj (subRel Y) ⟨i, h⟩ else 0 := by
  ext y y'
  split_ifs with h
  · simp only [SpectralFrame.restrict, adjacency, relAdj, Subtype.ext_iff, subRel_val]
  · simp only [SpectralFrame.restrict, adjacency, Matrix.zero_apply]
    have hne : S.relation y y' ≠ i := by
      intro he
      have hm := (subRel (S := S) Y y y').2
      simp only [subRel_val] at hm
      rw [he] at hm
      exact h hm
    simp [hne]

/-- Sums of restricted adjacency matrices only involve the classes occurring in `Y`. -/
theorem sum_restrict_adjacency (Y : Finset X) (f : Fin (n + 1) → ℝ) :
    ∑ i, f i • SpectralFrame.restrict Y (S.adjacency ℝ i) =
      ∑ v : SubIdx (S := S) Y, f v • relAdj (subRel Y) v := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun i => i = 0 ∨ i ∈ degreeSet (S := S) Y)]
  · rw [Finset.sum_subtype (univ.filter fun i => i = 0 ∨ i ∈ degreeSet (S := S) Y)
      (p := fun i => i = 0 ∨ i ∈ degreeSet (S := S) Y)
      (fun i => by rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and])]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [restrict_adjacency, v.2, ↓reduceDIte]
  · intro i _ hi
    by_contra h
    simp only [restrict_adjacency, h, ↓reduceDIte, smul_zero] at hi
    exact hi rfl

variable {C : Fin (n + 1) → Type*} [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
variable (F : D.SpectralFrame C)

namespace SpectralFrame

/-- The span of the restricted adjacency matrices. -/
abbrev subSpan (Y : Finset X) : Submodule ℝ (Matrix Y Y ℝ) :=
  Submodule.span ℝ (Set.range (relAdj (subRel (S := S) Y)))

/-- `H_k H_kᵀ` lies in the span of the restricted adjacency matrices (Theorem 3.13). -/
theorem charMat_mul_transpose_mem (Y : Finset X) (k : Fin (n + 1)) :
    F.charMat Y k * (F.charMat Y k)ᵀ ∈ subSpan (S := S) Y := by
  rw [F.charMat_mul_transpose, sum_restrict_adjacency]
  exact Submodule.sum_mem _ fun v _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

/-- The idempotents `J_k = |Y|⁻¹ H_k H_kᵀ` for `k < s`, and `J_s = I - Σ_{k<s} J_k`
(indexed by `none`). -/
def subIdem (Y : Finset X) : Option {k : Fin (n + 1) // k.val < S.degree Y} → Matrix Y Y ℝ
  | some k => (Y.card : ℝ)⁻¹ • (F.charMat Y k.1 * (F.charMat Y k.1)ᵀ)
  | none => 1 - ∑ k : {k : Fin (n + 1) // k.val < S.degree Y},
      (Y.card : ℝ)⁻¹ • (F.charMat Y k.1 * (F.charMat Y k.1)ᵀ)

theorem subIdem_mem (Y : Finset X) (a : Option {k : Fin (n + 1) // k.val < S.degree Y}) :
    F.subIdem Y a ∈ subSpan (S := S) Y := by
  cases a with
  | some k => exact Submodule.smul_mem _ _ (F.charMat_mul_transpose_mem Y k.1)
  | none =>
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (F.charMat_mul_transpose_mem Y k.1))
    have : relAdj (subRel (S := S) Y) 0 = 1 := by
      ext y y'
      simp only [relAdj, Matrix.one_apply, Subtype.ext_iff, subRel_val, SubIdx.zero_val,
        S.diagonal]
    rw [← this]
    exact Submodule.subset_span ⟨0, rfl⟩

/-- An entry of `H_k H_kᵀ` (Theorem 3.13): `(H_k H_kᵀ)(y, y') = Q_k(ρ(y, y'))`. -/
theorem charMat_mul_transpose_apply (Y : Finset X) (k : Fin (n + 1)) (y y' : Y) :
    (F.charMat Y k * (F.charMat Y k)ᵀ) y y' = D.Q (S.relation y y') k := by
  rw [F.charMat_mul_transpose_eq]
  simp only [restrict, Matrix.smul_apply, smul_eq_mul, D.projection_apply]
  field_simp [S.card_ne_zero_real]

variable {F}

theorem subIdem_some_mul (Y : Finset X) (hne : Y.Nonempty)
    (hG : F.GramOrth Y (S.degree Y - 1)) (k l : {k : Fin (n + 1) // k.val < S.degree Y}) :
    F.subIdem Y (some k) * F.subIdem Y (some l) =
      if k = l then F.subIdem Y (some k) else 0 := by
  have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  simp only [subIdem]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hassoc : F.charMat Y k.1 * (F.charMat Y k.1)ᵀ * (F.charMat Y l.1 * (F.charMat Y l.1)ᵀ) =
      F.charMat Y k.1 * ((F.charMat Y k.1)ᵀ * F.charMat Y l.1) * (F.charMat Y l.1)ᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc]
  have hk : k.1.val ≤ S.degree Y - 1 := by have := k.2; omega
  have hl : l.1.val ≤ S.degree Y - 1 := by have := l.2; omega
  split_ifs with hkl
  · subst hkl
    rw [hG.2 k.1 hk, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul]
    congr 1
    field_simp
  · have hne' : k.1 ≠ l.1 := fun h => hkl (Subtype.ext h)
    rw [hG.1 k.1 l.1 hk hl hne', Matrix.mul_zero, Matrix.zero_mul, smul_zero]

/-- The `J`'s are mutually orthogonal idempotents. -/
theorem subIdem_mul (Y : Finset X) (hne : Y.Nonempty) (hG : F.GramOrth Y (S.degree Y - 1))
    (a b : Option {k : Fin (n + 1) // k.val < S.degree Y}) :
    F.subIdem Y a * F.subIdem Y b = if a = b then F.subIdem Y a else 0 := by
  classical
  set T := ∑ k : {k : Fin (n + 1) // k.val < S.degree Y}, F.subIdem Y (some k) with hT
  have hnone : F.subIdem Y none = 1 - T := rfl
  have hTl : ∀ l, T * F.subIdem Y (some l) = F.subIdem Y (some l) := by
    intro l
    rw [hT, Finset.sum_mul]
    simp only [subIdem_some_mul Y hne hG]
    simp
  have hlT : ∀ l, F.subIdem Y (some l) * T = F.subIdem Y (some l) := by
    intro l
    rw [hT, Finset.mul_sum]
    simp only [subIdem_some_mul Y hne hG]
    simp
  have hTT : T * T = T := by
    calc T * T = ∑ l, T * F.subIdem Y (some l) := by rw [← Finset.mul_sum]
      _ = T := by simp only [hTl]; exact hT.symm
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [ite_true, hnone]
      rw [sub_mul, mul_sub, mul_sub, hTT, one_mul, mul_one, one_mul]
      abel
    | some l =>
      simp only [reduceCtorEq, ite_false, hnone]
      rw [sub_mul, one_mul, hTl, sub_self]
  | some k =>
    cases b with
    | none =>
      simp only [reduceCtorEq, ite_false, hnone]
      rw [mul_sub, mul_one, hlT, sub_self]
    | some l =>
      rw [subIdem_some_mul Y hne hG]
      by_cases hkl : k = l
      · simp [hkl]
      · simp [hkl]

theorem degree_le (Y : Finset X) : S.degree Y ≤ n := by
  have h : degreeSet (S := S) Y ⊆ univ.erase 0 := by
    intro k hk
    simp only [degreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [hk.1]
  have := Finset.card_le_card h
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem card_lt_degree (Y : Finset X) :
    Fintype.card {k : Fin (n + 1) // k.val < S.degree Y} = S.degree Y := by
  have hs := degree_le (S := S) Y
  let e : {k : Fin (n + 1) // k.val < S.degree Y} ≃ Fin (S.degree Y) :=
    ⟨fun k => ⟨k.1.val, k.2⟩, fun j => ⟨⟨j.val, by omega⟩, j.2⟩, fun k => by simp,
      fun j => by simp⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- The idempotents are nonzero. For `J_s` this uses the Wilson polynomial
`Ψ_{s-1}`, which cannot vanish at the `s` nodes of the classes occurring in `Y`. -/
theorem subIdem_ne_zero (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (a : Option {k : Fin (n + 1) // k.val < S.degree Y}) : F.subIdem Y a ≠ 0 := by
  classical
  have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  cases a with
  | some k =>
    intro h
    have htr := congrArg Matrix.trace h
    simp only [subIdem, Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul] at htr
    rw [Matrix.trace_mul_comm, F.trace_charMat] at htr
    have hμ := D.multiplicity_pos k.1
    have : (Y.card : ℝ)⁻¹ * (Y.card * D.multiplicity k.1) = D.multiplicity k.1 := by
      field_simp
    rw [this] at htr
    exact hμ.ne' htr
  | none =>
    intro h
    obtain ⟨y0, hy0⟩ := hne
    by_cases hs : S.degree Y = 0
    · -- no `J_k` with `k < s`, so `J_s = 1`
      have hT : (∑ k : {k : Fin (n + 1) // k.val < S.degree Y},
          (Y.card : ℝ)⁻¹ • (F.charMat Y k.1 * (F.charMat Y k.1)ᵀ)) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        exact absurd k.2 (by omega)
      simp only [subIdem, hT, sub_zero] at h
      have := congrFun (congrFun h ⟨y0, hy0⟩) ⟨y0, hy0⟩
      simp at this
    · -- off-diagonal entries: `Σ_{k<s} Q_k(i) = 0` for every class `i` in `Y`
      have hoff : ∀ i ∈ degreeSet (S := S) Y,
          (D.wilson pres (S.degree Y - 1)).eval (pres.node i) = 0 := by
        intro i hi
        have hi' := hi
        simp only [degreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
        obtain ⟨y, hy, y', hy', hyy⟩ := exists_pair_of_innerDistribution_ne_zero Y i hi'.2
        have hne' : (⟨y, hy⟩ : Y) ≠ ⟨y', hy'⟩ := by
          intro h'
          apply hi'.1
          have hyy' : y = y' := congrArg Subtype.val h'
          rw [← hyy, hyy']
          exact S.relation_self _
        have hentry := congrFun (congrFun h ⟨y, hy⟩) ⟨y', hy'⟩
        simp only [subIdem, Matrix.sub_apply, Matrix.one_apply_ne hne', Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, F.charMat_mul_transpose_apply, zero_sub,
          Matrix.zero_apply, neg_eq_zero] at hentry
        rw [← Finset.mul_sum] at hentry
        have hsum := (mul_eq_zero.mp hentry).resolve_left (inv_ne_zero hYc)
        rw [D.wilson_eval]
        rw [← hsum]
        rw [hyy]
        rw [← Finset.sum_subtype (ball (n := n) (S.degree Y - 1))
          (p := fun k : Fin (n + 1) => k.val < S.degree Y) (fun k => by simp; omega)]
      have hzero : D.wilson pres (S.degree Y - 1) = 0 := by
        apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (D.wilson pres (S.degree Y - 1))
          (f := fun t : degreeSet (S := S) Y => pres.node t.1)
          (fun s t hst => Subtype.ext (pres.node_injective hst))
        · intro t
          exact hoff t.1 t.2
        · rw [Fintype.card_coe]
          have := D.wilson_natDegree_le pres (S.degree Y - 1)
          have hs' : S.degree Y = #(degreeSet (S := S) Y) := rfl
          omega
      have h0 := D.wilson_eval pres (S.degree Y - 1) 0
      rw [hzero, eval_zero] at h0
      simp only [D.Q_principal] at h0
      exact (D.sum_ball_multiplicity_pos (S.degree Y - 1)).ne' h0.symm

/-- Nonzero mutually orthogonal idempotents are linearly independent. -/
theorem subIdem_linearIndependent (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (hG : F.GramOrth Y (S.degree Y - 1)) : LinearIndependent ℝ (F.subIdem Y) := by
  classical
  rw [linearIndependent_iff']
  intro t g hg b hb
  have h := congrArg (· * F.subIdem Y b) hg
  simp only [Finset.sum_mul, Matrix.smul_mul, subIdem_mul Y hne hG, smul_ite, smul_zero,
    Matrix.zero_mul] at h
  rw [Finset.sum_ite_eq' t b] at h
  simp only [hb, ↓reduceIte] at h
  by_contra hgb
  exact F.subIdem_ne_zero pres Y hne b (by simpa [hgb] using h)

/-- The idempotents span the restricted Bose-Mesner space. -/
theorem span_subIdem (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (hG : F.GramOrth Y (S.degree Y - 1)) :
    Submodule.span ℝ (Set.range (F.subIdem Y)) = subSpan (S := S) Y := by
  classical
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact F.subIdem_mem Y a)
  · rw [finrank_span_eq_card (F.subIdem_linearIndependent pres Y hne hG),
      Fintype.card_option, card_lt_degree, ← card_subIdx (S := S) Y]
    exact finrank_range_le_card _

/-- Products of combinations of the idempotents multiply coefficientwise. -/
theorem sum_subIdem_mul (Y : Finset X) (hne : Y.Nonempty) (hG : F.GramOrth Y (S.degree Y - 1))
    (c d : Option {k : Fin (n + 1) // k.val < S.degree Y} → ℝ) :
    (∑ a, c a • F.subIdem Y a) * (∑ b, d b • F.subIdem Y b) =
      ∑ a, (c a * d a) • F.subIdem Y a := by
  classical
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, subIdem_mul Y hne hG, smul_ite, smul_zero,
    smul_smul]
  rw [Finset.sum_ite_eq Finset.univ a]
  simp only [Finset.mem_univ, ↓reduceIte, mul_comm (d a) (c a)]

/-- The idempotents sum to the identity. -/
theorem sum_subIdem (Y : Finset X) : ∑ a, F.subIdem Y a = 1 := by
  rw [Fintype.sum_option]
  simp only [subIdem]
  abel

/-- The expansion of `J_k`, `k < s`, in the restricted adjacency matrices: the
coefficient of the class `v` is `Φ_k(z_v)`. -/
theorem subIdem_some_expansion (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (k : {k : Fin (n + 1) // k.val < S.degree Y}) :
    (Y.card : ℝ) • F.subIdem Y (some k) =
      ∑ v : SubIdx (S := S) Y, (pres.poly k.1).eval (pres.node v) • relAdj (subRel Y) v := by
  have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  ext y y'
  rw [sum_smul_relAdj_apply]
  simp only [subIdem, Matrix.smul_apply, smul_eq_mul,
    F.charMat_mul_transpose_apply, subRel_val, pres.values]
  field_simp

end SpectralFrame

/-- The annihilator polynomial of `Y`: value `|Y|` at `z_0 = 0`, and zero at the
nodes of the classes occurring in `Y`. -/
def designAnnihilator (pres : D.QPolynomial) (Y : Finset X) : ℝ[X] :=
  annihilator (Y.card : ℝ) ((degreeSet (S := S) Y).image pres.node)

theorem designAnnihilator_eval (pres : D.QPolynomial) (Y : Finset X) (y y' : Y) :
    (designAnnihilator pres Y).eval (pres.node (S.relation y y')) =
      if y = y' then (Y.card : ℝ) else 0 := by
  classical
  split_ifs with h
  · rw [h, S.relation_self, pres.node_zero, designAnnihilator, annihilator_eval_zero]
  · have hm := (subRel (S := S) Y y y').2
    have h0 : S.relation y y' ≠ 0 := fun h0 =>
      h (Subtype.ext ((S.diagonal _ _).mp h0))
    simp only [subRel_val] at hm
    apply annihilator_eval_mem _ _ _ (Finset.mem_image_of_mem _ (hm.resolve_left h0))
    rw [← pres.node_zero]
    exact fun he => h0 (pres.node_injective he)

namespace SpectralFrame

/-- The expansion of `J_s`: the coefficient of the class `v` is
`α(z_v) - Ψ_{s-1}(z_v)`, with `α` the annihilator polynomial of `Y`. -/
theorem subIdem_none_expansion (pres : D.QPolynomial) (Y : Finset X)
    (hs : S.degree Y ≠ 0) :
    (Y.card : ℝ) • F.subIdem Y none =
      ∑ v : SubIdx (S := S) Y, ((designAnnihilator pres Y).eval (pres.node v) -
        (D.wilson pres (S.degree Y - 1)).eval (pres.node v)) • relAdj (subRel Y) v := by
  ext y y'
  rw [sum_smul_relAdj_apply]
  simp only [subRel_val, designAnnihilator_eval, D.wilson_eval]
  simp only [subIdem, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul,
    F.charMat_mul_transpose_apply, Matrix.one_apply]
  have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero_of_mem y.2
  rw [← Finset.mul_sum, mul_sub, ← mul_assoc, mul_inv_cancel₀ hYc, one_mul]
  have hsum : (∑ k : {k : Fin (n + 1) // k.val < S.degree Y}, D.Q (S.relation y y') k.1) =
      ∑ k ∈ ball (n := n) (S.degree Y - 1), D.Q (S.relation y y') k := by
    rw [Finset.sum_subtype (ball (n := n) (S.degree Y - 1))
      (p := fun k : Fin (n + 1) => k.val < S.degree Y) (fun k => by simp; omega)]
  rw [hsum]
  split_ifs <;> simp

end SpectralFrame

/-- **Corollary 5.26.** In the situation of Theorem 5.25 (with `s ≥ 1`), the matrices
`J_0, …, J_s` are nonzero orthogonal idempotents summing to `I` and spanning the
Bose-Mesner algebra of the subscheme, so they are its primitive idempotents. Their
expansions give the second eigenmatrix: `Q'_k(v) = Φ_k(z_{i_v})` for `k < s` and
`Q'_s(v) = α(z_{i_v}) - Ψ_{s-1}(z_{i_v})`. -/
theorem subscheme_eigenmatrix (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (hs : S.degree Y ≠ 0)
    (hY : S.IsDesign D.toSpectralData Y (strengthSet (2 * (S.degree Y - 1))))
    {C : Fin (n + 1) → Type*} [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    (F : D.SpectralFrame C) :
    (∀ a b, F.subIdem Y a * F.subIdem Y b = if a = b then F.subIdem Y a else 0) ∧
    (∀ a, F.subIdem Y a ≠ 0) ∧ ∑ a, F.subIdem Y a = 1 ∧
    Submodule.span ℝ (Set.range (F.subIdem Y)) =
      Submodule.span ℝ (Set.range (relAdj (subRel (S := S) Y))) ∧
    (∀ k, (Y.card : ℝ) • F.subIdem Y (some k) =
      ∑ v : SubIdx (S := S) Y, (pres.poly k.1).eval (pres.node v) • relAdj (subRel Y) v) ∧
    (Y.card : ℝ) • F.subIdem Y none =
      ∑ v : SubIdx (S := S) Y, ((designAnnihilator pres Y).eval (pres.node v) -
        (D.wilson pres (S.degree Y - 1)).eval (pres.node v)) • relAdj (subRel Y) v := by
  have hG := (F.isDesign_two_mul_iff pres Y hne (S.degree Y - 1)).mp hY
  exact ⟨SpectralFrame.subIdem_mul Y hne hG, F.subIdem_ne_zero pres Y hne, F.sum_subIdem Y,
    F.span_subIdem pres Y hne hG, F.subIdem_some_expansion pres Y hne,
    F.subIdem_none_expansion pres Y hs⟩

/-- **Theorem 5.25.** In a Q-polynomial scheme, a design `Y` of degree `s` and
strength at least `2s - 2` carries an association scheme: the relation indices are `0`
and the `s` classes occurring in `Y`, and two points of `Y` are related as in `X`. -/
theorem subscheme (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (hY : S.IsDesign D.toSpectralData Y (strengthSet (2 * (S.degree Y - 1)))) :
    ∃ S' : AssociationScheme Y (SubIdx (S := S) Y), S'.relation = subRel (S := S) Y := by
  classical
  obtain ⟨C, _, _, ⟨F⟩⟩ := D.exists_spectralFrame
  have hG := (F.isDesign_two_mul_iff pres Y hne (S.degree Y - 1)).mp hY
  have hsym := D.isSymmetric
  have hne' : ∀ v : SubIdx (S := S) Y, ∃ y y', subRel (S := S) Y y y' = v := by
    rintro ⟨v, hv | hv⟩
    · obtain ⟨y0, hy0⟩ := hne
      refine ⟨⟨y0, hy0⟩, ⟨y0, hy0⟩, Subtype.ext ?_⟩
      simp only [subRel_val, hv]
      exact (S.diagonal _ _).mpr rfl
    · have hv' := hv
      simp only [degreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      obtain ⟨y, hy, y', hy', h⟩ := exists_pair_of_innerDistribution_ne_zero Y v hv'.2
      exact ⟨⟨y, hy⟩, ⟨y', hy'⟩, Subtype.ext h⟩
  have hdiag : ∀ y y' : Y, subRel (S := S) Y y y' = 0 ↔ y = y' := by
    intro y y'
    rw [Subtype.ext_iff, subRel_val, SubIdx.zero_val, S.diagonal, Subtype.ext_iff]
  have hrev : ∀ y y' : Y, subRel (S := S) Y y' y = id (subRel (S := S) Y y y') := by
    intro y y'
    exact Subtype.ext (hsym _ _).symm
  have hmem : ∀ v, relAdj (subRel (S := S) Y) v ∈
      Submodule.span ℝ (Set.range (F.subIdem Y)) := by
    intro v
    rw [F.span_subIdem pres Y hne hG]
    exact Submodule.subset_span ⟨v, rfl⟩
  refine (isScheme_iff_algebra (subRel (S := S) Y) hne' hdiag id hrev).mpr ⟨fun v w => ?_, fun v w => ?_⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hmem v)
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hmem w)
    rw [← hc, ← hd, SpectralFrame.sum_subIdem_mul Y hne hG]
    change _ ∈ SpectralFrame.subSpan (S := S) Y
    rw [← F.span_subIdem pres Y hne hG]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hmem v)
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hmem w)
    rw [← hc, ← hd, SpectralFrame.sum_subIdem_mul Y hne hG,
      SpectralFrame.sum_subIdem_mul Y hne hG]
    simp only [mul_comm]

end CanonicalSpectralData
end
end Delsarte.AssociationScheme
