module
public import Delsarte.Hamming.RestrictedScheme

@[expose] public section

/-!
# The dual scheme on the cosets of the dual code (Theorem 6.11)

First, a general criterion. If the adjacency matrices of relations satisfying A1
and A2 are simultaneously diagonalized by a family of vectors spanning all
functions, then the relations form a scheme exactly when the eigenvalue functions
span an algebra.

Let `Y` be an additive code whose restricted distance relations form an association
scheme. Represent the cosets of `Y^⊥` by a transversal `R`, and relate two cosets
according to the weight distribution of the coset of their difference. The
character vectors `ψ_y = (⟨y, c⟩)_c`, `y ∈ Y`, diagonalize these relations, the
class `v` acting on `ψ_y` by `μ_v(y) = Σ_{d ∈ R, B'(d) = v} ⟨y, d⟩`.

Since `Y` carries a scheme, the indicator of each class `v` is a combination
`Σ_k α_k λ_k` of the eigenvalue functions of Theorem 6.10, and a Fourier computation
gives `μ_v(y) = |Y| α_{w(y)}`. So `μ` takes at most as many values as there are
weights, which by Theorem 6.10 is the number of classes: by the interpolation
criterion the coset relations form a scheme (**Theorem 6.11**). The same identity
says that the eigenvalue tables `P` of `Y` and `P'` of the coset scheme satisfy
`P P' = |Y| I`, that is `P' = Q`: the coset scheme is the dual of `Y`.
-/

open Finset Matrix

namespace Delsarte.CommonEigen

variable {P K : Type*} [Fintype P] [DecidableEq P] [Fintype K]

/-- `M` acts on each vector `v k` as multiplication by `c k`. -/
def ActsOn (v : K → P → ℂ) (M : Matrix P P ℂ) (c : K → ℂ) : Prop :=
  ∀ k p, ∑ q, M p q * v k q = c k * v k p

/-- The vectors `v k` span all functions on `P`. -/
def Spans (v : K → P → ℂ) : Prop :=
  ∀ q, ∃ a : K → ℂ, ∀ p, (if p = q then (1 : ℂ) else 0) = ∑ k, a k * v k p

variable {v : K → P → ℂ}

omit [DecidableEq P] [Fintype K] in
/-- Products act by products. -/
theorem ActsOn.mul {M N : Matrix P P ℂ} {a b : K → ℂ} (hM : ActsOn v M a)
    (hN : ActsOn v N b) : ActsOn v (M * N) (a * b) := by
  intro k p
  calc ∑ q, (M * N) p q * v k q
      = ∑ z, M p z * ∑ q, N z q * v k q := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun q => by ring
    _ = b k * ∑ z, M p z * v k z := by
        rw [Finset.mul_sum]
        exact Fintype.sum_congr _ _ fun z => by rw [hN k z]; ring
    _ = (a * b) k * v k p := by rw [hM k p, Pi.mul_apply]; ring

omit [DecidableEq P] [Fintype K] in
/-- Combinations act by combinations. -/
theorem ActsOn.sum {ι : Type*} [Fintype ι] {M : ι → Matrix P P ℂ} {a : ι → K → ℂ}
    (h : ∀ i, ActsOn v (M i) (a i)) (c : ι → ℂ) :
    ActsOn v (∑ i, c i • M i) (∑ i, c i • a i) := by
  intro k p
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply,
    Pi.smul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun i => by
    rw [mul_assoc, ← h i k p, Finset.mul_sum]; simp only [mul_assoc]

/-- A matrix is determined by its action on a spanning family of vectors. -/
theorem ActsOn.eq (hv : Spans v) {M M' : Matrix P P ℂ} {c : K → ℂ} (hM : ActsOn v M c)
    (hM' : ActsOn v M' c) : M = M' := by
  ext p q
  obtain ⟨a, ha⟩ := hv q
  have col : ∀ N : Matrix P P ℂ, N p q = ∑ k, a k * ∑ q', N p q' * v k q' := by
    intro N
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : N p q = ∑ q', N p q' * (if q' = q then 1 else 0) := by simp
    rw [this]
    refine Fintype.sum_congr _ _ fun q' => ?_
    rw [ha q', Finset.mul_sum]
    exact Fintype.sum_congr _ _ fun k => by ring
  rw [col M, col M']
  refine Fintype.sum_congr _ _ fun k => ?_
  rw [hM k p, hM' k p]

omit [DecidableEq P] [Fintype K] in
/-- The eigenvalues are determined by the matrix, given a point where every vector
equals `1`. -/
theorem ActsOn.fun_eq {p₀ : P} (hp₀ : ∀ k, v k p₀ = 1) {M : Matrix P P ℂ} {c c' : K → ℂ}
    (h : ActsOn v M c) (h' : ActsOn v M c') : c = c' := by
  funext k
  have := (h k p₀).symm.trans (h' k p₀)
  simpa [hp₀] using this

section Scheme
variable {I : Type*} [Fintype I] [DecidableEq I] [Zero I]

omit [DecidableEq P] [Fintype I] [Zero I] in
/-- Casting a product of real adjacency matrices to `ℂ`. -/
theorem map_relAdj_mul (r : P → P → I) (i j : I) :
    (relAdj r i * relAdj r j).map ((↑) : ℝ → ℂ) =
      (relAdj r i).map ((↑) : ℝ → ℂ) * (relAdj r j).map (↑) := by
  ext y y'
  simp [Matrix.mul_apply]

variable (hv : Spans v) {p₀ : P} (hp₀ : ∀ k, v k p₀ = 1) (r : P → P → I) {c : I → K → ℂ}
  (hc : ∀ i, ActsOn v ((relAdj r i).map (↑)) (c i))
include hv hc

omit [Fintype I] [Zero I] in
/-- Commonly diagonalized adjacency matrices commute. -/
theorem relAdj_comm (i j : I) : relAdj r i * relAdj r j = relAdj r j * relAdj r i := by
  have h1 := (hc i).mul (hc j)
  have h2 := (hc j).mul (hc i)
  rw [mul_comm (c j)] at h2
  have h := h1.eq hv h2
  rw [← map_relAdj_mul, ← map_relAdj_mul] at h
  exact Matrix.map_injective Complex.ofReal_injective h

omit [Zero I] in
include hp₀ in
/-- Products of adjacency matrices stay in the real span exactly when products of
the eigenvalue functions stay in their complex span. -/
theorem mul_mem_span_iff (i j : I) :
    relAdj r i * relAdj r j ∈ Submodule.span ℝ (Set.range (relAdj r)) ↔
      c i * c j ∈ Submodule.span ℂ (Set.range c) := by
  rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
  have hP := (hc i).mul (hc j)
  rw [← map_relAdj_mul] at hP
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun k => (a k : ℂ), ?_⟩
    have hS := ActsOn.sum hc (fun k => (a k : ℂ))
    have hmap : (∑ k, (a k : ℂ) • (relAdj r k).map ((↑) : ℝ → ℂ)) =
        (relAdj r i * relAdj r j).map (↑) := by
      rw [← ha]
      ext y y'
      simp [Matrix.sum_apply]
    rw [hmap] at hS
    exact hS.fun_eq hp₀ hP
  · rintro ⟨d, hd⟩
    refine ⟨fun k => (d k).re, ?_⟩
    have hS := ActsOn.sum hc d
    rw [hd] at hS
    have h := hS.eq hv hP
    ext y y'
    have := congrArg Complex.re (congrFun (congrFun h y) y')
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero] at this
    rw [← this]
    simp [Matrix.sum_apply]

omit [Zero I] in
/-- The eigenvalue functions are linearly independent when every class meets `p₀`. -/
theorem linearIndependent (hmeet : ∀ i, ∃ p, r p p₀ = i) : LinearIndependent ℂ c := by
  rw [Fintype.linearIndependent_iff]
  intro d hd i
  have hA := ActsOn.sum hc d
  rw [hd] at hA
  have h0 : ActsOn v (0 : Matrix P P ℂ) 0 := fun k p => by simp
  have hM := hA.eq hv h0
  obtain ⟨p, hp⟩ := hmeet i
  have := congrFun (congrFun hM p) p₀
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, relAdj, smul_eq_mul,
    Matrix.zero_apply] at this
  rw [Finset.sum_eq_single i] at this
  · simpa [hp] using this
  · intro j _ hj
    have : r p p₀ ≠ j := fun h => hj (h.symm.trans hp)
    simp [this]
  · simp

include hp₀ in
/-- **Scheme criterion through a common eigenbasis.** Relations satisfying A1 and A2
whose adjacency matrices are diagonalized by a spanning family form an association
scheme exactly when the eigenvalue functions span an algebra. -/
theorem isScheme_iff (hne : ∀ i, ∃ x y, r x y = i) (hdiag : ∀ x y, r x y = 0 ↔ x = y)
    (inv : I → I) (hrev : ∀ x y, r y x = inv (r x y)) :
    (∃ S : AssociationScheme P I, S.relation = r) ↔
      ∀ i j, c i * c j ∈ Submodule.span ℂ (Set.range c) := by
  rw [isScheme_iff_algebra r hne hdiag inv hrev]
  simp only [mul_mem_span_iff hv hp₀ r hc, relAdj_comm hv r hc, implies_true, and_true]

end Scheme
end Delsarte.CommonEigen

namespace Delsarte.Hamming.InnerProduct

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] (B : InnerProduct F)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]

/-- Membership in the dual code is membership in a subgroup. -/
theorem mem_dualCode_iff (x : ι → F) :
    x ∈ B.dualCode (univ.filter (· ∈ Y)) ↔ x ∈ B.dualSubgroup (univ.filter (· ∈ Y)) :=
  (B.mem_dualSubgroup _ x).symm

/-- Coset weight distributions are constant on cosets of the dual code. -/
theorem cosetWeight_add_dual (x : ι → F) {z : ι → F}
    (hz : z ∈ B.dualCode (univ.filter (· ∈ Y))) :
    B.cosetWeight (univ.filter (· ∈ Y)) (x + z) = B.cosetWeight (univ.filter (· ∈ Y)) x := by
  funext k
  simp only [cosetWeight]
  congr 1
  ext x'
  simp only [mem_filter, mem_univ, true_and, mem_dualCode_iff]
  rw [mem_dualCode_iff] at hz
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := AddSubgroup.sub_mem _ h2 hz
    rwa [show x' + (x + z) - z = x' + x by abel] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := AddSubgroup.add_mem _ h2 hz
    rwa [show x' + x + z = x' + (x + z) by abel] at this

/-- Coset weight distributions are invariant under negation. -/
theorem cosetWeight_neg (x : ι → F) :
    B.cosetWeight (univ.filter (· ∈ Y)) (-x) = B.cosetWeight (univ.filter (· ∈ Y)) x := by
  funext k
  simp only [cosetWeight]
  refine card_bij' (fun x' _ => -x') (fun x' _ => -x') ?_ ?_ (fun _ _ => neg_neg _)
    (fun _ _ => neg_neg _)
  · intro x' hx'
    simp only [mem_filter, mem_univ, true_and, mem_dualCode_iff] at hx' ⊢
    refine ⟨by rw [hammingNorm_neg']; exact hx'.1, ?_⟩
    have := AddSubgroup.neg_mem _ hx'.2
    rwa [show -(x' + -x) = -x' + x by abel] at this
  · intro x' hx'
    simp only [mem_filter, mem_univ, true_and, mem_dualCode_iff] at hx' ⊢
    refine ⟨by rw [hammingNorm_neg']; exact hx'.1, ?_⟩
    have := AddSubgroup.neg_mem _ hx'.2
    rwa [show -(x' + x) = -x' + -x by abel] at this

/-- The coset of `x` has the weight distribution of `Y^⊥` itself exactly when
`x ∈ Y^⊥`. -/
theorem cosetWeight_eq_zero_iff (x : ι → F) :
    B.cosetWeight (univ.filter (· ∈ Y)) x = B.cosetWeight (univ.filter (· ∈ Y)) 0 ↔
      x ∈ B.dualCode (univ.filter (· ∈ Y)) := by
  have h0 : ∀ x, B.cosetWeight (univ.filter (· ∈ Y)) x 0 =
      if x ∈ B.dualCode (univ.filter (· ∈ Y)) then 1 else 0 := by
    intro x
    simp only [cosetWeight, hammingNorm_eq_zero]
    split_ifs with hx
    · rw [card_eq_one]
      refine ⟨0, ?_⟩
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl; simpa using hx
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro x' - ⟨rfl, h⟩
      exact hx (by simpa using h)
  constructor
  · intro h
    have := congrFun h 0
    rw [h0, h0] at this
    have hz : (0 : ι → F) ∈ B.dualCode (univ.filter (· ∈ Y)) := by
      rw [mem_dualCode_iff]; exact AddSubgroup.zero_mem _
    by_contra hx
    simp [hx, hz] at this
  · intro hx
    have := B.cosetWeight_add_dual Y 0 hx
    rwa [zero_add] at this

/-- A transversal `R` of the cosets of `Y^⊥`. -/
def IsTransversal (R : Finset (ι → F)) : Prop :=
  ∀ x, ∃! r, r ∈ R ∧ x - r ∈ B.dualCode (univ.filter (· ∈ Y))


/-- The weight distributions of the cosets of the dual code: the relation indices
of the dual scheme. -/
noncomputable def CosetClass : Type _ := Set.range (B.cosetWeight (univ.filter (· ∈ Y)))

noncomputable instance : Fintype (B.CosetClass Y) :=
  have : Finite (B.CosetClass Y) := Set.finite_range _ |>.to_subtype
  Fintype.ofFinite _
noncomputable instance : DecidableEq (B.CosetClass Y) := Classical.decEq _
noncomputable instance : Zero (B.CosetClass Y) := ⟨⟨_, 0, rfl⟩⟩

@[simp] theorem CosetClass.zero_val :
    (0 : B.CosetClass Y).1 = B.cosetWeight (univ.filter (· ∈ Y)) 0 := rfl



/-- The weight distribution of the coset of `x`, as a relation index. -/
noncomputable def cosetClass (x : ι → F) : B.CosetClass Y := ⟨_, x, rfl⟩

/-- The class of a coset does not depend on the representative. -/
theorem cosetClass_add_dual (x : ι → F) {z : ι → F}
    (hz : z ∈ B.dualCode (univ.filter (· ∈ Y))) : B.cosetClass Y (x + z) = B.cosetClass Y x :=
  Subtype.ext (B.cosetWeight_add_dual Y x hz)

/-- The relation between two coset representatives of the dual code: the weight
distribution of the coset of their difference. -/
noncomputable def cosetRel (R : Finset (ι → F)) (c c' : R) : B.CosetClass Y :=
  B.cosetClass Y (c'.1 - c.1)

/-- The character vector `ψ_y = (⟨y, c⟩)_c` on the coset representatives. -/
noncomputable def charVec (R : Finset (ι → F)) (y : Y) (c : R) : ℂ := B.natural y.1 c.1

/-- The eigenvalue of the class `v` of the dual scheme on `ψ_y`:
`μ_v(y) = Σ_{d ∈ R, B'(d) = v} ⟨y, d⟩`. -/
noncomputable def mu (R : Finset (ι → F)) (v : B.CosetClass Y) (y : Y) : ℂ :=
  ∑ d ∈ R, (if B.cosetClass Y d = v then 1 else 0) * B.natural y.1 d

variable {B Y}

/-- The dual code is nonempty. -/
theorem card_dual_ne_zero : ((B.dualCode (univ.filter (· ∈ Y))).card : ℂ) ≠ 0 := by
  have : (0 : ι → F) ∈ B.dualCode (univ.filter (· ∈ Y)) := by
    rw [mem_dualCode_iff]; exact AddSubgroup.zero_mem _
  exact_mod_cast (card_pos.mpr ⟨0, this⟩).ne'

variable {R : Finset (ι → F)} (hR : B.IsTransversal Y R)
include hR

/-- Sums of functions constant on cosets of `Y^⊥` reduce to the transversal. -/
theorem sum_eq_card_mul_sum_transversal (h : (ι → F) → ℂ)
    (hh : ∀ x z, z ∈ B.dualCode (univ.filter (· ∈ Y)) → h (x + z) = h x) :
    ∑ x, h x = ((B.dualCode (univ.filter (· ∈ Y))).card : ℂ) * ∑ r ∈ R, h r := by
  set D := B.dualCode (univ.filter (· ∈ Y))
  have hprod : ∑ x : ι → F, h x = ∑ p ∈ R ×ˢ D, h (p.1 + p.2) := by
    symm
    refine sum_bij (fun p _ => p.1 + p.2) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro p hp p' hp' hpp
      simp only [mem_product] at hp hp'
      have h1 : p.1 + p.2 - p.1 ∈ D := by simpa using hp.2
      have h2 : p.1 + p.2 - p'.1 ∈ D := by rw [hpp]; simpa using hp'.2
      have heq := (hR (p.1 + p.2)).unique ⟨hp.1, h1⟩ ⟨hp'.1, h2⟩
      refine Prod.ext heq ?_
      have := hpp
      rw [heq] at this
      exact add_left_cancel this
    · intro x _
      obtain ⟨r, ⟨hr, hxr⟩, -⟩ := hR x
      exact ⟨(r, x - r), mem_product.mpr ⟨hr, hxr⟩, by simp⟩
  rw [hprod, sum_product, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_congr rfl fun z hz => hh r z hz, sum_const, nsmul_eq_mul]

/-- Shifting does not change a transversal sum of a coset-invariant function. -/
theorem sum_transversal_sub (h : (ι → F) → ℂ)
    (hh : ∀ x z, z ∈ B.dualCode (univ.filter (· ∈ Y)) → h (x + z) = h x) (a : ι → F) :
    ∑ r ∈ R, h (r - a) = ∑ r ∈ R, h r := by
  have hh' : ∀ x z, z ∈ B.dualCode (univ.filter (· ∈ Y)) →
      (fun x => h (x - a)) (x + z) = (fun x => h (x - a)) x := by
    intro x z hz
    simp only
    rw [show x + z - a = x - a + z by abel, hh _ _ hz]
  have e1 := sum_eq_card_mul_sum_transversal hR (fun x => h (x - a)) hh'
  have e2 := sum_eq_card_mul_sum_transversal hR _ hh
  have e3 : ∑ x, h (x - a) = ∑ x, h x := Fintype.sum_equiv (Equiv.subRight a) _ _ fun _ => rfl
  rw [e3, e2] at e1
  exact (mul_left_cancel₀ card_dual_ne_zero e1).symm


/-- The representative of the dual code itself. -/
theorem exists_rep_zero : ∃ r₀ ∈ R, r₀ ∈ B.dualCode (univ.filter (· ∈ Y)) := by
  obtain ⟨r, ⟨hr, h⟩, -⟩ := hR 0
  refine ⟨r, hr, ?_⟩
  rw [mem_dualCode_iff] at h ⊢
  simpa using AddSubgroup.neg_mem _ h

/-- Two representatives in the same coset are equal. -/
theorem eq_of_sub_mem {c c' : ι → F} (hc : c ∈ R) (hc' : c' ∈ R)
    (h : c - c' ∈ B.dualCode (univ.filter (· ∈ Y))) : c = c' := by
  have h0 : c - c ∈ B.dualCode (univ.filter (· ∈ Y)) := by
    rw [sub_self, mem_dualCode_iff]; exact AddSubgroup.zero_mem _
  exact (hR c).unique ⟨hc, h0⟩ ⟨hc', h⟩

/-- The character vectors span all functions on the representatives. -/
theorem spans_charVec : CommonEigen.Spans (B.charVec Y R) := by
  intro q
  have hm : ((univ.filter (· ∈ Y)).card : ℂ) ≠ 0 :=
    by exact_mod_cast (card_pos.mpr ⟨0, by simp [Y.zero_mem]⟩).ne'
  refine ⟨fun y => ((univ.filter (· ∈ Y)).card : ℂ)⁻¹ * B.natural y.1 (-q.1), fun p => ?_⟩
  have h := B.sum_natural_mul_natural_neg Y p.1 q.1
  rw [← sum_code Y (fun y => B.natural y p.1 * B.natural y (-q.1))] at h
  simp only [charVec]
  have : ∑ y : Y, ((univ.filter (· ∈ Y)).card : ℂ)⁻¹ * B.natural y.1 (-q.1) *
      B.natural y.1 p.1 = ((univ.filter (· ∈ Y)).card : ℂ)⁻¹ *
        ∑ y : Y, B.natural y.1 p.1 * B.natural y.1 (-q.1) := by
    rw [Finset.mul_sum]
    exact Fintype.sum_congr _ _ fun y => by ring
  rw [this, h]
  by_cases hpq : p = q
  · subst hpq
    simp [sub_self, inv_mul_cancel₀ hm, mem_dualCode_iff]
  · have : p.1 - q.1 ∉ B.dualCode (univ.filter (· ∈ Y)) := fun h =>
      hpq (Subtype.ext (eq_of_sub_mem hR p.2 q.2 h))
    simp [hpq, this]

/-- **Theorem 6.11, eigenvectors.** The adjacency matrix of the class `v` of the
dual relations acts on `ψ_y` as multiplication by `μ_v(y)`. -/
theorem acts_cosetRel (v : B.CosetClass Y) :
    CommonEigen.ActsOn (B.charVec Y R) ((relAdj (B.cosetRel Y R) v).map (↑))
      (B.mu Y R v) := by
  intro y c
  set g : (ι → F) → ℂ := fun x =>
    (if B.cosetClass Y x = v then 1 else 0) * B.natural y.1 x
  have hg : ∀ x z, z ∈ B.dualCode (univ.filter (· ∈ Y)) → g (x + z) = g x := by
    intro x z hz
    simp only [g]
    rw [B.cosetClass_add_dual Y x hz, B.natural_add_dual Y y.2 x hz]
  have hs := sum_transversal_sub hR g hg c.1
  have : ∑ c' : R, (relAdj (B.cosetRel Y R) v).map ((↑) : ℝ → ℂ) c c' * B.charVec Y R y c' =
      B.natural y.1 c.1 * ∑ c' ∈ R, g (c' - c.1) := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort R]
    refine Fintype.sum_congr _ _ fun c' => ?_
    simp only [Matrix.map_apply, relAdj, cosetRel, charVec, g]
    rw [show B.natural y.1 c'.1 = B.natural y.1 c.1 * B.natural y.1 (c'.1 - c.1) by
      rw [← B.natural_add_right, add_sub_cancel]]
    by_cases h : B.cosetClass Y (c'.1 - c.1) = v <;> simp [h]
  rw [this, hs, mul_comm]
  rfl

omit hR in
/-- The class `0` is the dual code itself. -/
theorem cosetClass_eq_zero_iff (x : ι → F) :
    B.cosetClass Y x = 0 ↔ x ∈ B.dualCode (univ.filter (· ∈ Y)) := by
  rw [← B.cosetWeight_eq_zero_iff Y x]
  exact Subtype.ext_iff

/-- The base point: the representative lying in `Y^⊥`, where every `ψ_y` is `1`. -/
theorem exists_base : ∃ p₀ : R, p₀.1 ∈ B.dualCode (univ.filter (· ∈ Y)) ∧
    ∀ y, B.charVec Y R y p₀ = 1 := by
  obtain ⟨r₀, hr, h⟩ := exists_rep_zero hR
  refine ⟨⟨r₀, hr⟩, h, fun y => ?_⟩
  have h' := h
  simp only [dualCode, mem_filter, mem_univ, true_and] at h'
  exact h' y.1 (by simp)

/-- The dual relations on the coset representatives: every class meets the base
point, the diagonal is class `0`, and the relations are symmetric. -/
theorem cosetRel_props {p₀ : R} (hp₀ : p₀.1 ∈ B.dualCode (univ.filter (· ∈ Y))) :
    (∀ v, ∃ p, B.cosetRel Y R p p₀ = v) ∧ (∀ c c', B.cosetRel Y R c c' = 0 ↔ c = c') ∧
      ∀ c c', B.cosetRel Y R c' c = id (B.cosetRel Y R c c') := by
  refine ⟨fun v => ?_, fun c c' => ?_, fun c c' => ?_⟩
  · obtain ⟨x, hx⟩ := v.2
    obtain ⟨p, ⟨hp, h⟩, -⟩ := hR (-x)
    refine ⟨⟨p, hp⟩, ?_⟩
    have hz : p₀.1 + (-x - p) ∈ B.dualCode (univ.filter (· ∈ Y)) := by
      rw [mem_dualCode_iff] at hp₀ h ⊢
      exact AddSubgroup.add_mem _ hp₀ h
    simp only [cosetRel]
    rw [show p₀.1 - p = x + (p₀.1 + (-x - p)) by abel, B.cosetClass_add_dual Y x hz]
    exact Subtype.ext hx
  · simp only [cosetRel, cosetClass_eq_zero_iff]
    constructor
    · intro h
      exact (Subtype.ext (eq_of_sub_mem hR c'.2 c.2 h)).symm
    · rintro rfl
      rw [sub_self, mem_dualCode_iff]; exact AddSubgroup.zero_mem _
  · simp only [cosetRel, id]
    refine Subtype.ext ?_
    simp only [cosetClass]
    rw [← neg_sub, B.cosetWeight_neg]

/-- **Theorem 6.11, criterion.** The dual relations on the cosets of `Y^⊥` form an
association scheme exactly when the eigenvalue functions `μ_v` span an algebra. -/
theorem isScheme_iff_mu :
    (∃ S : AssociationScheme R (B.CosetClass Y), S.relation = B.cosetRel Y R) ↔
      ∀ u v, B.mu Y R u * B.mu Y R v ∈ Submodule.span ℂ (Set.range (B.mu Y R)) := by
  obtain ⟨p₀, hp₀, h1⟩ := exists_base hR
  obtain ⟨hmeet, hdiag, hrev⟩ := cosetRel_props hR hp₀
  exact CommonEigen.isScheme_iff (spans_charVec hR) h1 (B.cosetRel Y R)
    (acts_cosetRel hR) (fun v => (hmeet v).imp fun p hp => ⟨p₀, hp⟩) hdiag id hrev

/-- The functions `μ_v` are linearly independent. -/
theorem mu_linearIndependent : LinearIndependent ℂ (B.mu Y R) := by
  obtain ⟨p₀, hp₀, -⟩ := exists_base hR
  exact CommonEigen.linearIndependent (spans_charVec hR) (B.cosetRel Y R) (acts_cosetRel hR)
    (cosetRel_props hR hp₀).1

/-- The diagonal class of the dual relations acts as the identity: `μ_0 = 1`. -/
theorem mu_zero : B.mu Y R 0 = 1 := by
  obtain ⟨p₀, hp₀, h1⟩ := exists_base hR
  have hA := acts_cosetRel hR (0 : B.CosetClass Y)
  have hI : CommonEigen.ActsOn (B.charVec Y R) ((relAdj (B.cosetRel Y R) 0).map (↑)) 1 := by
    have hrel : relAdj (B.cosetRel Y R) 0 = 1 := by
      ext c c'
      simp only [relAdj, Matrix.one_apply, (cosetRel_props hR hp₀).2.1]
    rw [hrel]
    intro k p
    simp only [Matrix.map_apply, Matrix.one_apply, Pi.one_apply, one_mul]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  exact hA.fun_eq h1 hI

omit hR in
/-- Fourier transform of an eigenvalue function: `Σ_x λ_k(x) ⟨y, x⟩ = q^n [w(y) = k]`. -/
theorem sum_lam_mul_natural (k : Weight Y) (y : Y) :
    ∑ x, B.lam Y k x * B.natural y.1 x =
      (Fintype.card F : ℂ) ^ Fintype.card ι * if hammingNorm y.1 = k.1 then 1 else 0 := by
  simp only [lam, charEigenvalue, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hu : ∀ u, ∑ x : ι → F, (if hammingNorm u = k.1 then (1 : ℂ) else 0) * B.natural u x *
      B.natural y.1 x = (if hammingNorm u = k.1 then 1 else 0) *
        (if u + y.1 = 0 then (Fintype.card F : ℂ) ^ Fintype.card ι else 0) := by
    intro u
    rw [← B.sum_natural, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun x => ?_
    rw [B.natural_add_left]; ring
  simp only [hu]
  rw [Finset.sum_eq_single (-y.1)]
  · simp [hammingNorm_neg', mul_comm]
  · intro u _ hu'
    have : u + y.1 ≠ 0 := fun h => hu' (eq_neg_of_add_eq_zero_left h)
    simp [this]
  · intro h
    exact absurd (by simp) h

variable [Nontrivial F]

/-- **Theorem 6.11, the eigenvalues.** If `Y` carries a scheme, each class indicator
of the dual relations is a combination `Σ_k α_k λ_k` of the eigenvalue functions,
and the eigenvalue of the dual class on `ψ_y` is `|Y| α_{w(y)}`. -/
theorem exists_coeff_of_isScheme
    (hS : ∃ S : AssociationScheme Y (Weight Y), S.relation = codeRel Y)
    (v : B.CosetClass Y) : ∃ α : Weight Y → ℂ,
      (∀ x, (if B.cosetClass Y x = v then (1 : ℂ) else 0) = ∑ k, α k * B.lam Y k x) ∧
      ∀ (y : Y) (k : Weight Y), hammingNorm y.1 = k.1 →
        B.mu Y R v y = ((univ.filter (· ∈ Y)).card : ℂ) * α k := by
  have hcard := (B.isScheme_iff_card_lam Y).mp hS
  let g : (ι → F) → ℂ := fun x => if B.cosetClass Y x = v then 1 else 0
  have hg : ∀ x x', (fun k => B.lam Y k x) = (fun k => B.lam Y k x') → g x = g x' := by
    intro x x' h
    have : B.cosetClass Y x = B.cosetClass Y x' :=
      Subtype.ext ((B.lam_eq_iff_cosetWeight Y x x').mp h)
    simp only [g, this]
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (FunctionAlgebra.mem_span_of_card _ (B.lam_linearIndependent Y) hcard g hg)
  have hgx : ∀ x, g x = ∑ k, α k * B.lam Y k x := by
    intro x
    rw [← hα]
    simp [Finset.sum_apply]
  refine ⟨α, hgx, fun y k hk => ?_⟩
  have hper : ∀ x z, z ∈ B.dualCode (univ.filter (· ∈ Y)) →
      (fun x => g x * B.natural y.1 x) (x + z) = (fun x => g x * B.natural y.1 x) x := by
    intro x z hz
    simp only [g]
    rw [B.cosetClass_add_dual Y x hz, B.natural_add_dual Y y.2 x hz]
  have h1 := sum_eq_card_mul_sum_transversal hR (fun x => g x * B.natural y.1 x) hper
  have h2 : ∑ x, g x * B.natural y.1 x = (Fintype.card F : ℂ) ^ Fintype.card ι * α k := by
    simp only [hgx, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, sum_lam_mul_natural]
    rw [Finset.sum_eq_single k]
    · simp [hk, mul_comm]
    · intro j _ hj
      have : hammingNorm y.1 ≠ j.1 := fun h => hj (Subtype.ext (h.symm.trans hk))
      simp [this]
    · simp
  have hcd := B.card_mul_card_dual Y
  have hcd' : ((univ.filter (· ∈ Y)).card : ℂ) *
      ((B.dualCode (univ.filter (· ∈ Y))).card : ℂ) =
        (Fintype.card F : ℂ) ^ Fintype.card ι := by exact_mod_cast hcd
  have hmu : B.mu Y R v y = ∑ r ∈ R, g r * B.natural y.1 r := rfl
  rw [hmu]
  apply mul_left_cancel₀ (card_dual_ne_zero (B := B) (Y := Y))
  rw [← h1, h2, ← hcd']
  ring

/-- **Original Theorem 6.11.** If the restriction of the Hamming scheme to an additive
code `Y` is an association scheme, then the cosets of `Y^⊥` (represented by a
transversal `R`), with two cosets related according to the weight distribution of
their difference, also form an association scheme. -/
theorem dual_isScheme (hS : ∃ S : AssociationScheme Y (Weight Y), S.relation = codeRel Y) :
    ∃ S' : AssociationScheme R (B.CosetClass Y), S'.relation = B.cosetRel Y R := by
  rw [isScheme_iff_mu hR, FunctionAlgebra.mul_mem_span_iff_card _ (mu_linearIndependent hR) 0
    (mu_zero hR)]
  refine le_antisymm ?_ (FunctionAlgebra.card_le_natCard_range _ (mu_linearIndependent hR))
  choose α _ hα using fun v => exists_coeff_of_isScheme (R := R) hR hS v
  let G : Weight Y → B.CosetClass Y → ℂ := fun k v =>
    ((univ.filter (· ∈ Y)).card : ℂ) * α v k
  have hsub : (Set.range fun (y : Y) v => B.mu Y R v y) ⊆ Set.range G := by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨hammingNorm y.1, mem_weights Y y.2⟩, funext fun v => (hα v y _ rfl).symm⟩
  have hc1 := Nat.card_mono (Set.finite_range G) hsub
  have hc2 := Finite.card_range_le G
  have hc3 := (B.isScheme_iff_card_cosetWeight Y).mp hS
  have hc4 : Nat.card (Weight Y) = (weights Y).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  have hc5 : Fintype.card (B.CosetClass Y) =
      Nat.card (Set.range (B.cosetWeight (univ.filter (· ∈ Y)))) :=
    (Nat.card_eq_fintype_card).symm
  omega

/-- **Theorem 6.11, duality of the eigenvalues.** With `y_k` any codeword of weight
`k`, `Σ_k λ_k(x) μ_v(y_k) = |Y| [B'(x) = v]`. In matrix form `P P' = |Y| I` for the
eigenvalue tables `P` of the restricted scheme and `P'` of the coset scheme, so
`P' = Q`: the coset scheme is the dual of the restricted scheme. -/
theorem sum_lam_mul_mu (hS : ∃ S : AssociationScheme Y (Weight Y), S.relation = codeRel Y)
    (v : B.CosetClass Y) (yk : Weight Y → Y) (hyk : ∀ k, hammingNorm (yk k).1 = k.1)
    (x : ι → F) :
    ∑ k, B.lam Y k x * B.mu Y R v (yk k) =
      ((univ.filter (· ∈ Y)).card : ℂ) * if B.cosetClass Y x = v then 1 else 0 := by
  obtain ⟨α, hg, hμ⟩ := exists_coeff_of_isScheme (R := R) hR hS v
  rw [hg x, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun k => by rw [hμ (yk k) k (hyk k)]; ring

end Delsarte.Hamming.InnerProduct
