module
public import Delsarte.Hamming.CosetCharacters
public import Delsarte.AssociationScheme.Converse

@[expose] public section

/-!
# Restricting the Hamming scheme to an additive code (Lemma 6.9, Theorem 6.10)

Let `Y` be an additive code in `F^n`. Two codewords `y, y'` are put in relation `k`
when `w(y - y') = k`. The indices are the weights occurring in `Y`, so an `s`-weight
code gives `s + 1` relations. These relations satisfy axioms A1 and A2 and their
adjacency matrices commute, but they need not form an association scheme.

By Theorem 6.7 every character column `ω_x` is a common eigenvector, and the
adjacency matrix of class `k` acts on it by `λ_k(x) = Σ_{y ∈ Y, w(y) = k} ⟨y, x⟩`.
This identifies the span of the adjacency matrices with the span of the functions
`λ_k`, and products with pointwise products. A space of functions containing the
constants is closed under products exactly when its dimension is the number of
distinct values of `x ↦ (λ_k(x))_k` (this is the interpolation argument of Lemma 6.9).
Finally `λ(x)` determines, and is determined by, the weight distribution of the coset
of `x` modulo `Y^⊥` (Corollary 6.8 and the remark after it). This gives
**Theorem 6.10**: the restriction is an association scheme if and only if the cosets
of the dual code have exactly `s + 1` distinct weight distributions.
-/

open Finset Matrix

namespace Delsarte.FunctionAlgebra

variable {Z W : Type*} [Fintype Z] [Fintype W]

/-- **The interpolation argument of Lemma 6.9.** Let the functions `λ_k` on a
finite set be linearly independent, with `λ_{k₀} = 1`. Their span is closed under
pointwise products if and only if the map `z ↦ (λ_k(z))_k` takes exactly as many
values as there are functions. -/
theorem mul_mem_span_iff_card (lam : W → Z → ℂ) (hli : LinearIndependent ℂ lam) (w0 : W)
    (h1 : lam w0 = 1) :
    (∀ i j, lam i * lam j ∈ Submodule.span ℂ (Set.range lam)) ↔
      Nat.card (Set.range fun z k => lam k z) = Fintype.card W := by
  classical
  set Λ : Z → W → ℂ := fun z k => lam k z
  set T := Set.range Λ
  have : Fintype T := Fintype.ofFinite T
  let pr : Z → T := fun z => ⟨Λ z, z, rfl⟩
  have hpr : Function.Surjective pr := fun ⟨_, z, hz⟩ => ⟨z, Subtype.ext hz⟩
  let L : (T → ℂ) →ₐ[ℂ] (Z → ℂ) :=
    { toFun := fun g z => g (pr z)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let μ : W → T → ℂ := fun k p => p.1 k
  have hLμ : ∀ k, L (μ k) = lam k := fun k => rfl
  have hμli : LinearIndependent ℂ μ := by
    have : LinearIndependent ℂ (L.toLinearMap ∘ μ) := by
      convert hli using 1
      exact funext hLμ
    exact this.of_comp
  have hle : Fintype.card W ≤ Fintype.card T := by
    have := hμli.fintype_card_le_finrank
    simpa using this
  rw [Nat.card_eq_fintype_card]
  constructor
  · intro hmul
    set V := Submodule.span ℂ (Set.range lam)
    have hVmul : ∀ f g, f ∈ V → g ∈ V → f * g ∈ V := by
      intro f g hf hg
      have hVV : V * V ≤ V := by
        rw [Submodule.span_mul_span]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
        exact hmul i j
      exact hVV (Submodule.mul_mem_mul hf hg)
    have hone : (1 : Z → ℂ) ∈ V := h1 ▸ Submodule.subset_span ⟨w0, rfl⟩
    have hsep : ∀ p q : T, p ≠ q → ∃ k, p.1 k ≠ q.1 k := by
      intro p q hpq
      by_contra h
      push Not at h
      exact hpq (Subtype.ext (funext h))
    choose κ hκ using hsep
    let ind : T → Z → ℂ := fun p z => if pr z = p then 1 else 0
    let fac : T → T → Z → ℂ := fun p q z => if h : p = q then 1 else
      (lam (κ p q h) z - q.1 (κ p q h)) / (p.1 (κ p q h) - q.1 (κ p q h))
    have hfac : ∀ p q, fac p q ∈ V := by
      intro p q
      by_cases h : p = q
      · have : fac p q = 1 := by funext z; simp [fac, h]
        rw [this]; exact hone
      · have : fac p q = (p.1 (κ p q h) - q.1 (κ p q h))⁻¹ •
            (lam (κ p q h) - q.1 (κ p q h) • 1) := by
          funext z; simp [fac, h, div_eq_inv_mul]
        rw [this]
        exact V.smul_mem _ (V.sub_mem (Submodule.subset_span ⟨_, rfl⟩) (V.smul_mem _ hone))
    have hind : ∀ p, ind p ∈ V := by
      intro p
      have : ind p = ∏ q, fac p q := by
        funext z
        rw [Finset.prod_apply]
        simp only [ind]
        split_ifs with hz
        · symm
          refine Finset.prod_eq_one fun q _ => ?_
          by_cases h : p = q
          · simp [fac, h]
          · have hz' : lam (κ p q h) z = p.1 (κ p q h) := by
              have : ∀ k, lam k z = p.1 k := fun k => by rw [← hz]
              exact this _
            simp only [fac, h, ↓reduceDIte, hz']
            exact div_self (sub_ne_zero.mpr (hκ p q h))
        · symm
          refine Finset.prod_eq_zero (i := pr z) (mem_univ _) ?_
          have h : p ≠ pr z := fun h => hz h.symm
          simp only [fac, h, ↓reduceDIte]
          have : lam (κ p (pr z) h) z = (pr z).1 (κ p (pr z) h) := rfl
          rw [this, sub_self, zero_div]
      rw [this]
      exact Finset.prod_induction _ (· ∈ V) hVmul hone fun q _ => hfac p q
    have hindli : LinearIndependent ℂ ind := by
      rw [Fintype.linearIndependent_iff]
      intro c hc p
      obtain ⟨z, hz⟩ := hpr p
      have := congrFun hc z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ind, mul_ite, mul_one,
        mul_zero, hz] at this
      simpa [Finset.sum_ite_eq'] using this
    let ind' : T → V := fun p => ⟨ind p, hind p⟩
    have hli' : LinearIndependent ℂ ind' := by
      refine LinearIndependent.of_comp V.subtype ?_
      exact hindli
    have h2 := hli'.fintype_card_le_finrank
    have h3 : Module.finrank ℂ V ≤ Fintype.card W := finrank_range_le_card _
    omega
  · intro hcard i j
    have : Nonempty W := ⟨w0⟩
    have hspan : Submodule.span ℂ (Set.range μ) = ⊤ :=
      hμli.span_eq_top_of_card_eq_finrank (by simp [hcard])
    have hm : μ i * μ j ∈ Submodule.span ℂ (Set.range μ) := hspan ▸ Submodule.mem_top
    have := Submodule.mem_map_of_mem (f := L.toLinearMap) hm
    rw [Submodule.map_span, ← Set.range_comp] at this
    have hc : (L.toLinearMap ∘ μ) = lam := funext hLμ
    rw [hc] at this
    simpa [hLμ] using this

/-- Linearly independent functions are at most as many as the values of
`z ↦ (λ_k(z))_k`. -/
theorem card_le_natCard_range (lam : W → Z → ℂ) (hli : LinearIndependent ℂ lam) :
    Fintype.card W ≤ Nat.card (Set.range fun z k => lam k z) := by
  classical
  set T := Set.range fun z k => lam k z
  have : Fintype T := Fintype.ofFinite T
  let pr : Z → T := fun z => ⟨fun k => lam k z, z, rfl⟩
  let L : (T → ℂ) →ₗ[ℂ] (Z → ℂ) :=
    { toFun := fun g z => g (pr z)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let μ : W → T → ℂ := fun k p => p.1 k
  have hμli : LinearIndependent ℂ μ := by
    have : LinearIndependent ℂ (L ∘ μ) := by
      convert hli using 1
      rfl
    exact this.of_comp
  rw [Nat.card_eq_fintype_card]
  simpa using hμli.fintype_card_le_finrank

/-- If there are as many functions as values of `z ↦ (λ_k(z))_k`, every function
constant on the fibres is a combination of the `λ_k`. -/
theorem mem_span_of_card (lam : W → Z → ℂ) (hli : LinearIndependent ℂ lam)
    (hcard : Nat.card (Set.range fun z k => lam k z) = Fintype.card W) (g : Z → ℂ)
    (hg : ∀ z z', (fun k => lam k z) = (fun k => lam k z') → g z = g z') :
    g ∈ Submodule.span ℂ (Set.range lam) := by
  classical
  set T := Set.range fun z k => lam k z
  have : Fintype T := Fintype.ofFinite T
  let pr : Z → T := fun z => ⟨fun k => lam k z, z, rfl⟩
  let L : (T → ℂ) →ₗ[ℂ] (Z → ℂ) :=
    { toFun := fun g z => g (pr z)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let μ : W → T → ℂ := fun k p => p.1 k
  have hLμ : L ∘ μ = lam := rfl
  have hμli : LinearIndependent ℂ μ := by
    have : LinearIndependent ℂ (L ∘ μ) := by rw [hLμ]; exact hli
    exact this.of_comp
  rw [Nat.card_eq_fintype_card] at hcard
  by_cases hW : IsEmpty W
  · have hT : IsEmpty T := Fintype.card_eq_zero_iff.mp (by rw [hcard]; exact Fintype.card_eq_zero)
    have : g = 0 := by
      funext z
      exact (hT.false (pr z)).elim
    rw [this]; exact Submodule.zero_mem _
  · have : Nonempty W := not_isEmpty_iff.mp hW
    have hspan : Submodule.span ℂ (Set.range μ) = ⊤ :=
      hμli.span_eq_top_of_card_eq_finrank (by simp [hcard])
    let ĝ : T → ℂ := fun p => g p.2.choose
    have hm : ĝ ∈ Submodule.span ℂ (Set.range μ) := hspan ▸ Submodule.mem_top
    have := Submodule.mem_map_of_mem (f := L) hm
    rw [Submodule.map_span, ← Set.range_comp, hLμ] at this
    convert this using 1
    funext z
    exact hg _ _ (pr z).2.choose_spec.symm

end Delsarte.FunctionAlgebra

namespace Delsarte.Hamming.InnerProduct

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] (B : InnerProduct F)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)]

/-- The weights occurring in an additive code. -/
def weights : Finset ℕ := (univ.filter (· ∈ Y)).image hammingNorm

/-- The relation indices of the restriction of the Hamming scheme to `Y`. -/
def Weight : Type _ := {k // k ∈ weights Y}

instance : Fintype (Weight Y) := inferInstanceAs (Fintype {k // k ∈ weights Y})
instance : DecidableEq (Weight Y) := inferInstanceAs (DecidableEq {k // k ∈ weights Y})
instance : Zero (Weight Y) :=
  ⟨⟨0, mem_image.mpr ⟨0, by simp [Y.zero_mem], hammingNorm_zero⟩⟩⟩

@[simp] theorem Weight.zero_val : (0 : Weight Y).1 = 0 := rfl

/-- The weight of a codeword occurs in the code. -/
theorem mem_weights {y : ι → F} (hy : y ∈ Y) : hammingNorm y ∈ weights Y :=
  mem_image.mpr ⟨y, by simpa using hy, rfl⟩

/-- The distance relation on the code `Y`. -/
def codeRel (y y' : Y) : Weight Y :=
  ⟨hammingNorm (y.1 - y'.1), mem_weights Y (Y.sub_mem y.2 y'.2)⟩

/-- Two codewords are in relation `k` when their difference has weight `k`. -/
theorem codeRel_eq_iff (y y' : Y) (k : Weight Y) :
    codeRel Y y y' = k ↔ hammingNorm (y.1 - y'.1) = k.1 := Subtype.ext_iff

/-- The eigenvalue of the `k`-th restricted adjacency matrix on `ω_x`. -/
noncomputable def lam (k : Weight Y) (x : ι → F) : ℂ :=
  B.charEigenvalue (univ.filter (· ∈ Y)) (fun m => if m = k.1 then 1 else 0) x


/-- `M` acts on every character column `ω_x` as multiplication by `c x`. -/
def Acts (M : Matrix Y Y ℂ) (c : (ι → F) → ℂ) : Prop :=
  ∀ x (y : Y), ∑ y', M y y' * B.natural y'.1 x = c x * B.natural y.1 x

omit [DecidableEq F] in
/-- A sum over the code as a type is a sum over the filtered words. -/
theorem sum_code (g : (ι → F) → ℂ) : ∑ y : Y, g y.1 = ∑ y ∈ univ.filter (· ∈ Y), g y :=
  (Finset.sum_subtype _ (by simp) g).symm

/-- **Theorem 6.7 for a class.** The adjacency matrix of class `k` acts on `ω_x`
by `λ_k(x)`. -/
theorem acts_relAdj (k : Weight Y) :
    B.Acts Y ((relAdj (codeRel Y) k).map (↑)) (B.lam Y k) := by
  intro x y
  have h := B.weightMatrix_mul_natural Y (fun m => if m = k.1 then 1 else 0) x y.2
  have h2 := sum_code Y (fun y' => (if hammingNorm (y.1 - y') = k.1 then 1 else 0) *
    B.natural y' x)
  rw [lam, ← h, ← h2]
  refine Fintype.sum_congr _ _ fun y' => ?_
  simp only [Matrix.map_apply, relAdj, codeRel_eq_iff]
  split_ifs <;> simp

omit [DecidableEq F] in
/-- Products of matrices act by products of eigenvalues. -/
theorem Acts.mul {M N : Matrix Y Y ℂ} {a b : (ι → F) → ℂ} (hM : B.Acts Y M a)
    (hN : B.Acts Y N b) : B.Acts Y (M * N) (a * b) := by
  intro x y
  calc ∑ y', (M * N) y y' * B.natural y'.1 x
      = ∑ z, M y z * ∑ y', N z y' * B.natural y'.1 x := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun y' => by ring
    _ = b x * ∑ z, M y z * B.natural z.1 x := by
        rw [Finset.mul_sum]
        exact Fintype.sum_congr _ _ fun z => by rw [hN x z]; ring
    _ = (a * b) x * B.natural y.1 x := by rw [hM x y, Pi.mul_apply]; ring

omit [DecidableEq F] in
/-- Combinations of matrices act by combinations of eigenvalues. -/
theorem Acts.sum {κ : Type*} [Fintype κ] {M : κ → Matrix Y Y ℂ} {a : κ → (ι → F) → ℂ}
    (h : ∀ k, B.Acts Y (M k) (a k)) (c : κ → ℂ) :
    B.Acts Y (∑ k, c k • M k) (∑ k, c k • a k) := by
  intro x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply,
    Pi.smul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun k => by
    rw [mul_assoc, ← h k x y, Finset.mul_sum]; simp only [mul_assoc]

/-- A matrix on `Y` is determined by its action on the character columns, since
they span all functions on `Y`. -/
theorem Acts.eq {M M' : Matrix Y Y ℂ} {c : (ι → F) → ℂ} (hM : B.Acts Y M c)
    (hM' : B.Acts Y M' c) : M = M' := by
  have hq : ((Fintype.card F : ℂ) ^ Fintype.card ι) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  ext y y0
  rw [← sub_eq_zero]
  have hD : ∀ x, ∑ y', (M - M') y y' * B.natural y'.1 x = 0 := by
    intro x
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, hM x y, hM' x y, sub_self]
  have key : ∑ x : ι → F, (∑ y', (M - M') y y' * B.natural y'.1 x) *
      B.natural (-y0.1) x = (Fintype.card F : ℂ) ^ Fintype.card ι * (M - M') y y0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ y' : Y, ∑ x : ι → F, (M - M') y y' * B.natural y'.1 x * B.natural (-y0.1) x =
        (M - M') y y' * (if y' = y0 then (Fintype.card F : ℂ) ^ Fintype.card ι else 0) := by
      intro y'
      simp_rw [mul_assoc, ← B.natural_add_left, ← Finset.mul_sum, B.sum_natural]
      congr 1
      have : (y'.1 + -y0.1 = 0) ↔ y' = y0 := by
        rw [← sub_eq_add_neg, sub_eq_zero, Subtype.ext_iff]
      simp only [this]
    simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp only [hD, zero_mul, Finset.sum_const_zero] at key
  rw [← Matrix.sub_apply]
  exact (mul_eq_zero.mp key.symm).resolve_left hq


omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
/-- `⟨0, x⟩ = 1`. -/
theorem natural_zero_left (x : ι → F) : B.natural 0 x = 1 := by
  rw [B.natural_comm, B.natural_zero_right]

omit [DecidableEq F] in
/-- The eigenvalue function of a matrix is unique: evaluate at `y = 0`. -/
theorem Acts.fun_eq {M : Matrix Y Y ℂ} {c c' : (ι → F) → ℂ} (h : B.Acts Y M c)
    (h' : B.Acts Y M c') : c = c' := by
  funext x
  have := (h x 0).symm.trans (h' x 0)
  simpa [natural_zero_left] using this

/-- The diagonal class acts as the identity: `λ_0 = 1`. -/
theorem lam_zero : B.lam Y 0 = 1 := by
  funext x
  simp only [lam, charEigenvalue, Pi.one_apply]
  rw [Finset.sum_eq_single 0]
  · simp [natural_zero_left]
  · intro u _ hu
    have : hammingNorm u ≠ 0 := hammingNorm_ne_zero_iff.mpr hu
    simp [this]
  · simp [Y.zero_mem]

/-- Every occurring weight is the weight of a codeword. -/
theorem exists_of_weight (k : Weight Y) : ∃ y : Y, hammingNorm y.1 = k.1 := by
  obtain ⟨y, hy, hk⟩ := mem_image.mp k.2
  exact ⟨⟨y, by simpa using hy⟩, hk⟩

/-- The relation of a codeword to `0` is its weight. -/
theorem codeRel_zero_right (y : Y) : (codeRel Y y 0).1 = hammingNorm y.1 := by
  simp [codeRel]

/-- The eigenvalue functions `λ_k` are linearly independent, because the
adjacency matrices are. -/
theorem lam_linearIndependent : LinearIndependent ℂ (B.lam Y) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hA := Acts.sum B Y (fun j => B.acts_relAdj Y j) c
  rw [hc] at hA
  have h0 : B.Acts Y 0 0 := fun x y => by simp
  have hM := hA.eq B Y h0
  obtain ⟨y, hy⟩ := exists_of_weight Y k
  have := congrFun (congrFun hM y) 0
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, relAdj, smul_eq_mul,
    Matrix.zero_apply] at this
  rw [Finset.sum_eq_single k] at this
  · have hk : codeRel Y y 0 = k := Subtype.ext (by rw [codeRel_zero_right, hy])
    simpa [hk] using this
  · intro j _ hj
    have : codeRel Y y 0 ≠ j := fun h => hj (by
      rw [← h]; exact Subtype.ext (by rw [codeRel_zero_right, hy]))
    simp [this]
  · simp

/-- Casting a product of real adjacency matrices to `ℂ`. -/
theorem map_relAdj_mul (i j : Weight Y) :
    (relAdj (codeRel Y) i * relAdj (codeRel Y) j).map (↑) =
      (relAdj (codeRel Y) i).map ((↑) : ℝ → ℂ) * (relAdj (codeRel Y) j).map (↑) := by
  ext y y'
  simp [Matrix.mul_apply]

include B in
/-- The restricted adjacency matrices always commute (Theorem 6.7). -/
theorem relAdj_comm (i j : Weight Y) :
    relAdj (codeRel Y) i * relAdj (codeRel Y) j =
      relAdj (codeRel Y) j * relAdj (codeRel Y) i := by
  have h1 := (B.acts_relAdj Y i).mul B Y (B.acts_relAdj Y j)
  have h2 := (B.acts_relAdj Y j).mul B Y (B.acts_relAdj Y i)
  rw [mul_comm (B.lam Y j)] at h2
  have h := h1.eq B Y h2
  rw [← map_relAdj_mul, ← map_relAdj_mul] at h
  exact Matrix.map_injective Complex.ofReal_injective h

/-- A product of adjacency matrices lies in their span exactly when the product
of the eigenvalue functions lies in the span of the `λ_k`. -/
theorem mul_mem_span_iff (i j : Weight Y) :
    relAdj (codeRel Y) i * relAdj (codeRel Y) j ∈
        Submodule.span ℝ (Set.range (relAdj (codeRel Y))) ↔
      B.lam Y i * B.lam Y j ∈ Submodule.span ℂ (Set.range (B.lam Y)) := by
  rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
  have hP := (B.acts_relAdj Y i).mul B Y (B.acts_relAdj Y j)
  rw [← map_relAdj_mul] at hP
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun k => (a k : ℂ), ?_⟩
    have hS := Acts.sum B Y (fun k => B.acts_relAdj Y k) (fun k => (a k : ℂ))
    have hmap : (∑ k, (a k : ℂ) • (relAdj (codeRel Y) k).map ((↑) : ℝ → ℂ)) =
        (relAdj (codeRel Y) i * relAdj (codeRel Y) j).map (↑) := by
      rw [← ha]
      ext y y'
      simp [Matrix.sum_apply]
    rw [hmap] at hS
    exact hS.fun_eq B Y hP
  · rintro ⟨c, hc⟩
    refine ⟨fun k => (c k).re, ?_⟩
    have hS := Acts.sum B Y (fun k => B.acts_relAdj Y k) c
    rw [hc] at hS
    have h := hS.eq B Y hP
    ext y y'
    have := congrArg Complex.re (congrFun (congrFun h y) y')
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero] at this
    rw [← this]
    simp [Matrix.sum_apply]

/-- **Original Theorem 6.10, spectral form.** The restriction of the Hamming scheme
to an additive code `Y` is an association scheme if and only if the eigenvalue
functions of its adjacency matrices span an algebra. -/
theorem isScheme_iff_lam :
    (∃ S : AssociationScheme Y (Weight Y), S.relation = codeRel Y) ↔
      ∀ i j, B.lam Y i * B.lam Y j ∈ Submodule.span ℂ (Set.range (B.lam Y)) := by
  have hne : ∀ k, ∃ y y', codeRel Y y y' = k := by
    intro k
    obtain ⟨y, hy⟩ := exists_of_weight Y k
    exact ⟨y, 0, Subtype.ext (by rw [codeRel_zero_right, hy])⟩
  have hdiag : ∀ y y', codeRel Y y y' = 0 ↔ y = y' := by
    intro y y'
    rw [codeRel_eq_iff, Weight.zero_val, hammingNorm_eq_zero, sub_eq_zero, Subtype.ext_iff]
  have hrev : ∀ y y', codeRel Y y' y = id (codeRel Y y y') := by
    intro y y'
    refine Subtype.ext ?_
    simp only [codeRel, id]
    rw [← neg_sub, hammingNorm_neg']
  rw [isScheme_iff_algebra (codeRel Y) hne hdiag id hrev]
  simp only [mul_mem_span_iff B Y, relAdj_comm B Y, implies_true, and_true]

/-- **Original Lemma 6.9 and Theorem 6.10, eigenvalue form.** The restriction is an
association scheme if and only if the number of distinct eigenvalue vectors
`(λ_k(x))_k` equals the number of relations. -/
theorem isScheme_iff_card_lam :
    (∃ S : AssociationScheme Y (Weight Y), S.relation = codeRel Y) ↔
      Nat.card (Set.range fun x (k : Weight Y) => B.lam Y k x) = Fintype.card (Weight Y) :=
  (B.isScheme_iff_lam Y).trans (FunctionAlgebra.mul_mem_span_iff_card _
    (B.lam_linearIndependent Y) 0 (B.lam_zero Y))

/-- A character sum over `Y` splits along the weights occurring in `Y`. -/
theorem charEigenvalue_eq_sum (f : ℕ → ℂ) (x : ι → F) :
    B.charEigenvalue (univ.filter (· ∈ Y)) f x = ∑ k : Weight Y, f k.1 * B.lam Y k x := by
  simp only [lam, charEigenvalue, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.sum_eq_single ⟨hammingNorm u, mem_weights Y (by simpa using hu)⟩]
  · simp
  · intro k _ hk
    have : hammingNorm u ≠ k.1 := fun h => hk (Subtype.ext h.symm)
    simp [this]
  · intro h; exact absurd (mem_univ _) h

/-- Two words give the same eigenvalue vector exactly when their cosets of `Y^⊥`
have the same weight distribution (Corollary 6.8 and its converse). -/
theorem lam_eq_iff_cosetWeight [Nontrivial F] (x₁ x₂ : ι → F) :
    (fun k : Weight Y => B.lam Y k x₁) = (fun k => B.lam Y k x₂) ↔
      B.cosetWeight (univ.filter (· ∈ Y)) x₁ = B.cosetWeight (univ.filter (· ∈ Y)) x₂ := by
  constructor
  · intro h
    funext k
    have hm : ((univ.filter (· ∈ Y)).card : ℂ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ⟨0, by simp [Y.zero_mem]⟩).ne'
    have e (x : ι → F) : ((univ.filter (· ∈ Y)).card : ℂ) *
        B.cosetWeight (univ.filter (· ∈ Y)) x k = ∑ j : Weight Y,
          (krawtchouk (Fintype.card ι) (Fintype.card F) k j.1 : ℂ) * B.lam Y j x := by
      have := B.charEigenvalue_eq_sum Y
        (fun m => (krawtchouk (Fintype.card ι) (Fintype.card F) k m : ℂ)) x
      rw [← B.sum_krawtchouk_mul_natural Y x k]
      exact this
    have hj : ∀ j, B.lam Y j x₁ = B.lam Y j x₂ := fun j => congrFun h j
    have h12 : ((univ.filter (· ∈ Y)).card : ℂ) * B.cosetWeight (univ.filter (· ∈ Y)) x₁ k =
        ((univ.filter (· ∈ Y)).card : ℂ) * B.cosetWeight (univ.filter (· ∈ Y)) x₂ k := by
      rw [e, e]
      simp only [hj]
    exact_mod_cast mul_left_cancel₀ hm h12
  · intro h
    funext k
    exact B.sum_weight_fun_mul_natural_eq Y (fun m => if m = k.1 then 1 else 0) x₁ x₂
      (fun j => congrFun h j)

/-- Two maps with the same fibers have ranges of the same size. -/
theorem natCard_range_eq {α β γ : Type*} (f : α → β) (g : α → γ)
    (h : ∀ a b, f a = f b ↔ g a = g b) : Nat.card (Set.range f) = Nat.card (Set.range g) := by
  refine Nat.card_congr
    { toFun := fun p => ⟨g p.2.choose, _, rfl⟩
      invFun := fun q => ⟨f q.2.choose, _, rfl⟩
      left_inv := fun p => Subtype.ext ?_
      right_inv := fun q => Subtype.ext ?_ }
  · have h1 := (⟨_, rfl⟩ : ∃ a, g a = g p.2.choose).choose_spec
    simp only
    rw [(h _ _).mpr h1, p.2.choose_spec]
  · have h1 := (⟨_, rfl⟩ : ∃ a, f a = f q.2.choose).choose_spec
    simp only
    rw [(h _ _).mp h1, q.2.choose_spec]

/-- **Original Theorem 6.10.** The restriction of the Hamming scheme to an additive
code `Y` is an association scheme (with the distance relations, one for each weight
occurring in `Y`) if and only if the cosets of the dual code `Y^⊥` have exactly as
many distinct weight distributions as there are weights in `Y`, that is `s + 1` for an
`s`-weight code. -/
theorem isScheme_iff_card_cosetWeight [Nontrivial F] :
    (∃ S : AssociationScheme Y (Weight Y), S.relation = codeRel Y) ↔
      Nat.card (Set.range (B.cosetWeight (univ.filter (· ∈ Y)))) =
        (weights Y).card := by
  rw [isScheme_iff_card_lam, natCard_range_eq _ _ (B.lam_eq_iff_cosetWeight Y)]
  change _ = Fintype.card {k // k ∈ weights Y} ↔ _
  rw [Fintype.card_coe]

end Delsarte.Hamming.InnerProduct