module
public import Delsarte.PolynomialSchemes.QPolynomial
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

/-!
# The ideal characterization of Q-polynomial schemes (original Theorem 5.17)

Fix distinct real numbers `z_0, …, z_n`. A polynomial `f` of degree at most `n`
gives the matrix `D^{(f)} = Σ_i f(z_i) D_i` (`polyMat`), and the matrix product
induces a product `*` on `ℝ_n[z]`. Theorem 5.17 says that the scheme is
Q-polynomial with respect to the `z_i`, for a suitable numbering of its primitive
idempotents, exactly when `deg (f * g) ≤ min (deg f, deg g)` (`DegreeIdeal`,
`isQPolynomialWrt_iff`).

The polynomial `φ_j` interpolating `Q_j(z_i)` maps to `|X| J_j` (`polyMat_interp`).
If the degree property holds, a nonzero component of `D^{(f)}` on `J_j` puts `J_j`
into the ideal `A_d` of polynomials of degree at most `d = deg f`, so `deg φ_j ≤ d`.
Hence `A_d` is spanned by the `φ_j` of degree at most `d`, and a dimension count
shows that exactly `d + 1` of them qualify. So the degrees `deg φ_j` are a
permutation of `0, …, n`. Conversely, in a Q-polynomial numbering the components of
`D^{(f)}` vanish beyond `deg f`, and the product multiplies components.
-/

namespace Delsarte.AssociationScheme
open Finset Polynomial
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

/-- The matrix `D^{(f)} = Σ_i f(z_i) D_i` of a polynomial `f` (original (5.33)). -/
def polyMat (S : AssociationScheme X (Fin (n + 1))) (z : Fin (n + 1) → ℝ) (f : ℝ[X]) :
    Matrix X X ℝ :=
  ∑ i, f.eval (z i) • S.adjacency ℝ i

variable {S : AssociationScheme X (Fin (n + 1))}

theorem polyMat_eq_iff (z : Fin (n + 1) → ℝ) (f g : ℝ[X]) :
    S.polyMat z f = S.polyMat z g ↔ ∀ i, f.eval (z i) = g.eval (z i) := by
  constructor
  · intro h i
    have h' : ∑ i, (f.eval (z i) - g.eval (z i)) • S.adjacency ℝ i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h
    have := Fintype.linearIndependent_iff.mp S.adjacency_linearIndependent _ h' i
    exact sub_eq_zero.mp this
  · intro h
    simp only [polyMat, h]

theorem polyMat_smul (z : Fin (n + 1) → ℝ) (c : ℝ) (f : ℝ[X]) :
    S.polyMat z (c • f) = c • S.polyMat z f := by
  simp only [polyMat, eval_smul, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem polyMat_sum {ι : Type*} (s : Finset ι) (z : Fin (n + 1) → ℝ) (f : ι → ℝ[X]) :
    S.polyMat z (∑ a ∈ s, f a) = ∑ a ∈ s, S.polyMat z (f a) := by
  simp only [polyMat, eval_finsetSum, Finset.sum_smul]
  exact Finset.sum_comm

/-- Two polynomials of degree at most `n` that agree at `n + 1` distinct nodes are
equal. -/
theorem eq_of_eval_nodes {z : Fin (n + 1) → ℝ} (hz : Function.Injective z) {f g : ℝ[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) (h : ∀ i, f.eval (z i) = g.eval (z i)) :
    f = g := by
  rw [← sub_eq_zero]
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f - g) hz
  · intro i
    rw [eval_sub, h, sub_self]
  · rw [Fintype.card_fin]
    exact (natDegree_sub_le f g).trans_lt (by omega)

namespace CanonicalSpectralData
variable (D : S.CanonicalSpectralData)

/-- The polynomial of degree at most `n` taking the values `Q_j(i)` at the nodes. -/
def interp (z : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ[X] :=
  Lagrange.interpolate univ z (fun i => D.Q i j)

theorem interp_eval {z : Fin (n + 1) → ℝ} (hz : Function.Injective z) (j i : Fin (n + 1)) :
    (D.interp z j).eval (z i) = D.Q i j :=
  Lagrange.eval_interpolate_at_node _ (hz.injOn) (Finset.mem_univ i)

theorem interp_natDegree_le {z : Fin (n + 1) → ℝ} (hz : Function.Injective z)
    (j : Fin (n + 1)) : (D.interp z j).natDegree ≤ n := by
  have h := Lagrange.degree_interpolate_lt (s := univ) (v := z) (r := fun i => D.Q i j)
    hz.injOn
  rw [Finset.card_univ, Fintype.card_fin] at h
  by_cases h0 : D.interp z j = 0
  · rw [h0, natDegree_zero]; exact Nat.zero_le _
  · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h0).mpr h)

theorem polyMat_interp {z : Fin (n + 1) → ℝ} (hz : Function.Injective z) (j : Fin (n + 1)) :
    S.polyMat z (D.interp z j) = (Fintype.card X : ℝ) • D.projection j := by
  rw [D.expansion]
  simp only [polyMat, D.interp_eval hz]

/-- The eigenvalue `Σ_i f(z_i) P_i(j)` of `D^{(f)}` on the `j`th eigenspace, as a
linear functional of `f`. -/
def coef (z : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ[X] →ₗ[ℝ] ℝ :=
  ∑ i, D.P j i • Polynomial.leval (z i)

theorem coef_apply (z : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (f : ℝ[X]) :
    D.coef z j f = ∑ i, D.P j i * f.eval (z i) := by
  simp [coef, LinearMap.sum_apply]

theorem polyMat_eq_sum (z : Fin (n + 1) → ℝ) (f : ℝ[X]) :
    S.polyMat z f = ∑ j, D.coef z j f • D.projection j := by
  simp only [polyMat, ← D.P_expansion, Finset.smul_sum, smul_smul, D.coef_apply,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

theorem coef_interp {z : Fin (n + 1) → ℝ} (hz : Function.Injective z) (j l : Fin (n + 1)) :
    D.coef z j (D.interp z l) = if j = l then (Fintype.card X : ℝ) else 0 := by
  rw [coef_apply]
  simp only [D.interp_eval hz]
  have := congrFun (congrFun D.P_mul_Q j) l
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

/-- Every polynomial of degree at most `n` expands in the interpolation polynomials. -/
theorem eq_sum_interp {z : Fin (n + 1) → ℝ} (hz : Function.Injective z) (f : ℝ[X])
    (hf : f.natDegree ≤ n) :
    f = ∑ j, ((Fintype.card X : ℝ)⁻¹ * D.coef z j f) • D.interp z j := by
  apply eq_of_eval_nodes hz hf
  · refine (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_)
    exact (natDegree_smul_le _ _).trans (D.interp_natDegree_le hz j)
  · intro i
    rw [eval_finsetSum]
    simp only [eval_smul, D.interp_eval hz, smul_eq_mul, D.coef_apply]
    have hQP (i' : Fin (n + 1)) : ∑ j, D.Q i j * D.P j i' =
        if i = i' then (Fintype.card X : ℝ) else 0 := by
      have := congrFun (congrFun D.Q_mul_P i) i'
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    calc f.eval (z i) = (Fintype.card X : ℝ)⁻¹ *
          ∑ i', f.eval (z i') * ∑ j, D.Q i j * D.P j i' := by
          simp only [hQP, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          field_simp [S.card_ne_zero_real]
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i' _ => ?_
          ring

theorem interp_linearIndependent {z : Fin (n + 1) → ℝ} (hz : Function.Injective z) :
    LinearIndependent ℝ (D.interp z) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  apply D.eq_zero_of_sum_mul_Q c _ m
  intro u
  have := congrArg (fun p => p.eval (z u)) hc
  simpa [eval_finsetSum, D.interp_eval hz] using this

theorem sum_smul_projection_mul (a b : Fin (n + 1) → ℝ) :
    (∑ j, a j • D.projection j) * (∑ l, b l • D.projection l) =
      ∑ j, (a j * b j) • D.projection j := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single j]
  · rw [Matrix.smul_mul, Matrix.mul_smul, D.idempotent, smul_smul]
  · intro l _ hl
    rw [Matrix.smul_mul, Matrix.mul_smul, D.orthogonal j l (Ne.symm hl), smul_zero, smul_zero]
  · simp

theorem polyMat_mul_projection (z : Fin (n + 1) → ℝ) (f : ℝ[X]) (j : Fin (n + 1)) :
    S.polyMat z f * D.projection j = D.coef z j f • D.projection j := by
  rw [D.polyMat_eq_sum, Finset.sum_mul, Finset.sum_eq_single j]
  · rw [Matrix.smul_mul, D.idempotent]
  · intro l _ hl
    rw [Matrix.smul_mul, D.orthogonal l j hl, smul_zero]
  · simp

theorem mem_degreeLT_succ {f : ℝ[X]} {d : ℕ} : f ∈ degreeLT ℝ (d + 1) ↔ f.natDegree ≤ d := by
  rw [mem_degreeLT]
  by_cases h0 : f = 0
  · simp only [h0, degree_zero, natDegree_zero, zero_le, iff_true]
    exact WithBot.bot_lt_coe _
  · rw [← natDegree_lt_iff_degree_lt h0]
    omega

instance (d : ℕ) : Module.Finite ℝ (degreeLT ℝ d) :=
  Module.Finite.equiv (degreeLTEquiv ℝ d).symm

theorem finrank_degreeLT (d : ℕ) : Module.finrank ℝ (degreeLT ℝ d) = d := by
  rw [(degreeLTEquiv ℝ d).finrank_eq, Module.finrank_fin_fun]

/-- The span of the interpolation polynomials indexed by `s`. -/
abbrev interpSpan (z : Fin (n + 1) → ℝ) (s : Finset (Fin (n + 1))) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ (Set.range fun j : s => D.interp z j)

instance (z : Fin (n + 1) → ℝ) (s : Finset (Fin (n + 1))) :
    Module.Finite ℝ (D.interpSpan z s) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem finrank_interpSpan {z : Fin (n + 1) → ℝ} (hz : Function.Injective z)
    (s : Finset (Fin (n + 1))) : Module.finrank ℝ (D.interpSpan z s) = s.card := by
  have h := finrank_span_eq_card
    ((D.interp_linearIndependent hz).comp (Subtype.val : s → _) Subtype.val_injective)
  rw [Fintype.card_coe] at h
  exact h

theorem interpSpan_le {z : Fin (n + 1) → ℝ} (s : Finset (Fin (n + 1))) (d : ℕ)
    (hs : ∀ j ∈ s, (D.interp z j).natDegree ≤ d) :
    D.interpSpan z s ≤ degreeLT ℝ (d + 1) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact mem_degreeLT_succ.mpr (hs j j.2)

theorem card_le_of_natDegree_le {z : Fin (n + 1) → ℝ} (hz : Function.Injective z)
    (s : Finset (Fin (n + 1))) (d : ℕ) (hs : ∀ j ∈ s, (D.interp z j).natDegree ≤ d) :
    s.card ≤ d + 1 := by
  have := Submodule.finrank_mono (D.interpSpan_le s d hs)
  rwa [D.finrank_interpSpan hz, finrank_degreeLT] at this

theorem interpSpan_eq {z : Fin (n + 1) → ℝ} (hz : Function.Injective z)
    (s : Finset (Fin (n + 1))) (d : ℕ) (hs : ∀ j ∈ s, (D.interp z j).natDegree ≤ d)
    (hcard : s.card = d + 1) : D.interpSpan z s = degreeLT ℝ (d + 1) := by
  apply Submodule.eq_of_le_of_finrank_le (D.interpSpan_le s d hs)
  rw [D.finrank_interpSpan hz, finrank_degreeLT, hcard]

theorem coef_eq_zero_of_mem_interpSpan {z : Fin (n + 1) → ℝ} (hz : Function.Injective z)
    (s : Finset (Fin (n + 1))) {f : ℝ[X]} (hf : f ∈ D.interpSpan z s) {j : Fin (n + 1)}
    (hj : j ∉ s) : D.coef z j f = 0 := by
  have hle : D.interpSpan z s ≤ LinearMap.ker (D.coef z j) := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, D.coef_interp hz]
    split_ifs with h
    · exact absurd (h ▸ l.2) hj
    · rfl
  exact hle hf

/-- The degree condition (5.34): `deg (f * g) ≤ min (deg f, deg g)` for the product
`*` on `ℝ_n[z]` corresponding to the matrix product. -/
def DegreeIdeal (S : AssociationScheme X (Fin (n + 1))) (z : Fin (n + 1) → ℝ) : Prop :=
  ∀ f g : ℝ[X], f.natDegree ≤ n → g.natDegree ≤ n →
    ∃ h : ℝ[X], h.natDegree ≤ min f.natDegree g.natDegree ∧
      S.polyMat z f * S.polyMat z g = S.polyMat z h

/-- Q-polynomial with respect to the nodes `z`, for some numbering of the
idempotents fixing `J_0`: `Q_{σ(k)}(i) = Φ_k(z_i)` with `deg Φ_k = k`. -/
def IsQPolynomialWrt (z : Fin (n + 1) → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin (n + 1)), σ 0 = 0 ∧ ∃ Φ : Fin (n + 1) → ℝ[X],
    ∀ k, (Φ k).natDegree = k ∧ ∀ i, (Φ k).eval (z i) = D.Q i (σ k)

/-- In a Q-polynomial numbering the products have the degree property. -/
theorem degreeIdeal_of_isQPolynomialWrt {z : Fin (n + 1) → ℝ} (hz : Function.Injective z)
    (hQ : D.IsQPolynomialWrt z) : DegreeIdeal S z := by
  classical
  obtain ⟨σ, -, Φ, hΦ⟩ := hQ
  have hinterp : ∀ k, D.interp z (σ k) = Φ k := fun k =>
    eq_of_eval_nodes hz (D.interp_natDegree_le hz _) ((hΦ k).1.le.trans (by omega))
      (fun i => by rw [D.interp_eval hz, (hΦ k).2])
  have hdeg : ∀ j, (D.interp z j).natDegree = (σ.symm j).val := fun j => by
    conv_lhs => rw [← σ.apply_symm_apply j]
    rw [hinterp, (hΦ _).1]
  -- the coefficients of `f` vanish beyond its degree
  have hvan : ∀ f : ℝ[X], f.natDegree ≤ n → ∀ j, D.coef z j f ≠ 0 →
      (D.interp z j).natDegree ≤ f.natDegree := by
    intro f hf j hj
    set d := f.natDegree
    set s := univ.filter fun j : Fin (n + 1) => (σ.symm j).val ≤ d
    have hs : ∀ j ∈ s, (D.interp z j).natDegree ≤ d := fun j hj => by
      rw [hdeg]; exact (Finset.mem_filter.mp hj).2
    have hcard : s.card = d + 1 := by
      have : s = (univ.filter fun k : Fin (n + 1) => k.val ≤ d).map σ.toEmbedding := by
        ext j
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
      rw [this, Finset.card_map]
      have h2 : (univ.filter fun k : Fin (n + 1) => k.val ≤ d) = Finset.Iic ⟨d, by omega⟩ := by
        ext k
        simp [Fin.le_def]
      rw [h2, Fin.card_Iic]
    have hmem : f ∈ D.interpSpan z s := by
      rw [D.interpSpan_eq hz s d hs hcard]
      exact mem_degreeLT_succ.mpr le_rfl
    by_contra hlt
    exact hj (D.coef_eq_zero_of_mem_interpSpan hz s hmem (fun hjs => hlt (hs j hjs)))
  intro f g hf hg
  refine ⟨∑ j, ((Fintype.card X : ℝ)⁻¹ * (D.coef z j f * D.coef z j g)) • D.interp z j,
    ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    by_cases h0 : D.coef z j f * D.coef z j g = 0
    · simp [h0]
    · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h0
      exact (natDegree_smul_le _ _).trans (le_min (hvan f hf j h1) (hvan g hg j h2))
  · rw [D.polyMat_eq_sum, D.polyMat_eq_sum, D.sum_smul_projection_mul, polyMat_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [polyMat_smul, D.polyMat_interp hz, smul_smul]
    congr 1
    field_simp [S.card_ne_zero_real]

/-- The converse: the degree property gives a Q-polynomial numbering. -/
theorem isQPolynomialWrt_of_degreeIdeal {z : Fin (n + 1) → ℝ} (hz : Function.Injective z)
    (H : DegreeIdeal S z) : D.IsQPolynomialWrt z := by
  classical
  -- a nonzero coefficient forces the idempotent into the ideal `A_d`
  have hA : ∀ (f : ℝ[X]) (d : ℕ), f.natDegree ≤ d → d ≤ n → ∀ j, D.coef z j f ≠ 0 →
      (D.interp z j).natDegree ≤ d := by
    intro f d hf hd j hj
    obtain ⟨h, hh, hm⟩ := H f (D.interp z j) (hf.trans hd) (D.interp_natDegree_le hz j)
    have hprod : S.polyMat z f * S.polyMat z (D.interp z j) =
        S.polyMat z (D.coef z j f • D.interp z j) := by
      rw [D.polyMat_interp hz, Matrix.mul_smul, D.polyMat_mul_projection, polyMat_smul,
        D.polyMat_interp hz, smul_comm]
    rw [hprod, polyMat_eq_iff] at hm
    have heq := eq_of_eval_nodes hz ((natDegree_smul_le _ _).trans
      (D.interp_natDegree_le hz j)) (hh.trans ((min_le_left _ _).trans (hf.trans hd)))
      (fun i => hm i)
    have hdeg : (D.coef z j f • D.interp z j).natDegree ≤ d := by
      rw [heq]
      exact (hh.trans (min_le_left _ _)).trans hf
    rwa [natDegree_smul _ hj] at hdeg
  set s : ℕ → Finset (Fin (n + 1)) := fun d =>
    univ.filter fun j => (D.interp z j).natDegree ≤ d with hsdef
  have hs : ∀ d, ∀ j ∈ s d, (D.interp z j).natDegree ≤ d := fun d j hj =>
    (Finset.mem_filter.mp hj).2
  have hcount : ∀ d ≤ n, (s d).card = d + 1 := by
    intro d hd
    refine le_antisymm (D.card_le_of_natDegree_le hz (s d) d (hs d)) ?_
    have hle : degreeLT ℝ (d + 1) ≤ D.interpSpan z (s d) := by
      intro f hf
      rw [mem_degreeLT_succ] at hf
      rw [D.eq_sum_interp hz f (hf.trans hd)]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hc : D.coef z j f = 0
      · simp [hc]
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, ?_⟩, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA f d hf hd j hc⟩
    have := Submodule.finrank_mono hle
    rwa [D.finrank_interpSpan hz, finrank_degreeLT] at this
  -- the degree map is a bijection of `{0, …, n}`
  let e : Fin (n + 1) → Fin (n + 1) := fun j =>
    ⟨(D.interp z j).natDegree, Nat.lt_succ_of_le (D.interp_natDegree_le hz j)⟩
  have hinj : Function.Injective e := by
    intro j l hjl
    have hd : (D.interp z l).natDegree = (D.interp z j).natDegree :=
      (congrArg Fin.val hjl).symm
    set d := (D.interp z j).natDegree
    have hdn : d ≤ n := D.interp_natDegree_le hz j
    have hT : (univ.filter fun i => (D.interp z i).natDegree = d).card ≤ 1 := by
      rcases d.eq_zero_or_pos with h0 | hpos
      · have := hcount 0 (Nat.zero_le _)
        calc _ ≤ (s 0).card := Finset.card_le_card fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsdef] at hi ⊢
              omega
          _ = 1 := this
      · have hsub : s (d - 1) ⊆ s d := fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsdef] at hi ⊢
          omega
        have hT' : (univ.filter fun i => (D.interp z i).natDegree = d) = s d \ s (d - 1) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hsdef]
          omega
        rw [hT', Finset.card_sdiff_of_subset hsub, hcount d hdn, hcount (d - 1) (by omega)]
        omega
    exact Finset.card_le_one.mp hT j (by simp [d]) l (by simp [hd])
  let E := Equiv.ofBijective e (Finite.injective_iff_bijective.mp hinj)
  have hone : D.interp z 0 = 1 :=
    eq_of_eval_nodes hz (D.interp_natDegree_le hz 0) (by simp)
      (fun i => by rw [D.interp_eval hz, D.Q_zero, eval_one])
  refine ⟨E.symm, ?_, fun k => D.interp z (E.symm k), fun k => ⟨?_, fun i => D.interp_eval hz _ i⟩⟩
  · rw [Equiv.symm_apply_eq]
    apply Fin.ext
    simp [E, e, hone]
  · have := congrArg Fin.val (E.apply_symm_apply k)
    exact this

/-- **Theorem 5.17.** A symmetric association scheme is Q-polynomial with respect to
distinct numbers `z_i` (for a suitable numbering of its idempotents) if and only if
`deg (f * g) ≤ min (deg f, deg g)` in the algebra `ℝ_n[z]`. -/
theorem isQPolynomialWrt_iff {z : Fin (n + 1) → ℝ} (hz : Function.Injective z) :
    D.IsQPolynomialWrt z ↔ DegreeIdeal S z :=
  ⟨D.degreeIdeal_of_isQPolynomialWrt hz, D.isQPolynomialWrt_of_degreeIdeal hz⟩

/-- A Q-polynomial presentation satisfies the degree property for its nodes. -/
theorem QPolynomial.degreeIdeal (pres : D.QPolynomial) : DegreeIdeal S pres.node :=
  D.degreeIdeal_of_isQPolynomialWrt pres.node_injective
    ⟨1, rfl, pres.poly, fun k => ⟨pres.degree k, fun i => pres.values i k⟩⟩

end CanonicalSpectralData
end
end Delsarte.AssociationScheme
