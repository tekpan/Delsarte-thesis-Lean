module
public import Delsarte.Hamming.Duality
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public section

/-!
# Annihilator duality in a finite Abelian group

Original Theorem 6.1 in full generality. Let `X` be a finite Abelian group with an
inner product `⟨·, ·⟩` (a symmetric nondegenerate pairing that is a character in each
variable). For a subgroup `Y`, the dual `Y^⊥ = {x' | ⟨y, x'⟩ = 1 for all y ∈ Y}` is a
subgroup, `Y^⊥⊥ = Y`, and `Y^⊥ ≅ X / Y`.

The proof goes through the characters of `X / Y`. The inner product identifies `X`
with its character group (it is injective by nondegeneracy, and both groups have the
same order). A character of `X / Y` is a character of `X` that is trivial on `Y`, so
`Y^⊥` is isomorphic to the character group of `X / Y`. Finally, every finite Abelian
group is (noncanonically) isomorphic to its character group, by the structure theorem
and the self-duality of the cyclic groups `ZMod n`.
-/

open Finset

namespace Delsarte.Hamming

/-! ## Self-duality of finite Abelian groups -/

section SelfDual
variable {H : Type*} [AddCommGroup H]

/-- Characters transported along an isomorphism of groups. -/
def addCharCongr {G : Type*} [AddCommGroup G] (g : G ≃+ H) : AddChar H ℂ ≃+ AddChar G ℂ where
  toFun ψ := ψ.compAddMonoidHom g.toAddMonoidHom
  invFun χ := χ.compAddMonoidHom g.symm.toAddMonoidHom
  left_inv ψ := by ext; simp
  right_inv χ := by ext; simp
  map_add' ψ χ := by ext; simp

/-- The characters of a product of cyclic groups: `u ↦ (x ↦ ∏_i ψ_{u_i}(x_i))`. -/
noncomputable def piZModChar {ι : Type} [Fintype ι] (n : ι → ℕ) [∀ i, NeZero (n i)] :
    (∀ i, ZMod (n i)) →+ AddChar (∀ i, ZMod (n i)) ℂ where
  toFun u :=
    { toFun := fun x => ∏ i, AddChar.zmodAddEquiv (u i) (x i)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by
        simp only [Pi.add_apply, AddChar.map_add_eq_mul, Finset.prod_mul_distrib] }
  map_zero' := by
    ext x
    simp only [Pi.zero_apply, map_zero, AddChar.zero_apply, AddChar.coe_mk,
      Finset.prod_const_one]
  map_add' u v := by
    ext x
    simp only [Pi.add_apply, map_add, AddChar.add_apply, AddChar.coe_mk,
      Finset.prod_mul_distrib]

theorem piZModChar_injective {ι : Type} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)
    [∀ i, NeZero (n i)] : Function.Injective (piZModChar n) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  funext i
  apply AddChar.zmodAddEquiv.injective
  rw [Pi.zero_apply, map_zero]
  ext a
  have h := congrArg (fun ψ : AddChar (∀ i, ZMod (n i)) ℂ => ψ (Pi.single i a)) hu
  simp only [piZModChar, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddChar.coe_mk,
    AddChar.zero_apply] at h
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj])
    (by simp)] at h
  simpa using h

/-- **Self-duality.** A finite Abelian group is isomorphic to its group of complex
characters (noncanonically). -/
theorem nonempty_addEquiv_addChar (G : Type*) [AddCommGroup G] [Finite G] :
    Nonempty (G ≃+ AddChar G ℂ) := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  have hn : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let g : G ≃+ (∀ i, ZMod (p i ^ e i)) := f.trans (DirectSum.addEquivProd _)
  have hbij : Function.Bijective (piZModChar fun i => p i ^ e i) := by
    rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
    exact ⟨piZModChar_injective _, rfl⟩
  exact ⟨g.trans ((AddEquiv.ofBijective _ hbij).trans (addCharCongr g))⟩

end SelfDual

/-! ## Characters of a quotient -/

section Quotient
variable {G : Type*} [AddCommGroup G] (Y : AddSubgroup G)

/-- A character trivial on `Y` as a character of `G / Y`. -/
noncomputable def quotChar (ψ : AddChar G ℂ) (h : ∀ y ∈ Y, ψ y = 1) :
    AddChar (G ⧸ Y) ℂ :=
  AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift Y ψ.toAddMonoidHom (by
      intro y hy
      rw [AddMonoidHom.mem_ker, AddChar.toAddMonoidHom_apply, h y hy]
      rfl))

@[simp] theorem quotChar_mk (ψ : AddChar G ℂ) (h : ∀ y ∈ Y, ψ y = 1) (g : G) :
    quotChar Y ψ h (g : G ⧸ Y) = ψ g := rfl

end Quotient

/-! ## Theorem 6.1 -/

namespace InnerProduct
variable {G : Type*} [AddCommGroup G] [Fintype G] (B : InnerProduct G)

omit [Fintype G] in
/-- The inner product is a character in its first argument as well. -/
theorem pair_add_left (a b c : G) : B.pair (a + b) c = B.pair a c * B.pair b c := by
  rw [B.symm, AddChar.map_add_eq_mul, B.symm c a, B.symm c b]

/-- The inner product as a homomorphism `x ↦ ⟨x, ·⟩` into the character group. -/
def pairHom : G →+ AddChar G ℂ where
  toFun := B.pair
  map_zero' := by ext c; rw [B.symm]; simp
  map_add' a b := by ext c; simp [B.pair_add_left]

/-- The inner product identifies `G` with its character group. -/
theorem pairHom_bijective : Function.Bijective B.pairHom := by
  classical
  rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
  refine ⟨?_, rfl⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra h
  obtain ⟨b, hb⟩ := B.nondegenerate a h
  exact hb (by rw [show B.pair a = 0 from ha]; rfl)

/-- The dual `Y^⊥ = {x' | ⟨y, x'⟩ = 1 for all y ∈ Y}` of a subgroup. -/
def dual (Y : AddSubgroup G) : AddSubgroup G where
  carrier := {x' | ∀ y ∈ Y, B.pair y x' = 1}
  zero_mem' := fun y _ => AddChar.map_zero_eq_one _
  add_mem' := by
    intro a b ha hb y hy
    rw [Set.mem_ofPred_eq] at ha hb
    rw [AddChar.map_add_eq_mul, ha y hy, hb y hy, one_mul]
  neg_mem' := by
    intro a ha y hy
    rw [Set.mem_ofPred_eq] at ha
    rw [AddChar.map_neg_eq_inv, ha y hy, inv_one]

omit [Fintype G] in
theorem mem_dual (Y : AddSubgroup G) (x' : G) : x' ∈ B.dual Y ↔ ∀ y ∈ Y, B.pair y x' = 1 :=
  Iff.rfl

/-- **Original Theorem 6.1, first half, for every finite Abelian group.** `Y^⊥⊥ = Y`. -/
theorem dual_dual (Y : AddSubgroup G) : B.dual (B.dual Y) = Y := by
  classical
  ext x
  constructor
  · intro hx
    by_contra hY
    have hq : (x : G ⧸ Y) ≠ 0 := by
      rwa [Ne, QuotientAddGroup.eq_zero_iff]
    obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero.mpr hq
    obtain ⟨x', hx'⟩ := B.pairHom_bijective.2 (χ.compAddMonoidHom (QuotientAddGroup.mk' Y))
    have hmem : x' ∈ B.dual Y := by
      intro y hy
      rw [B.symm]
      change B.pairHom x' y = 1
      rw [hx']
      simp [(QuotientAddGroup.eq_zero_iff y).mpr hy]
    apply hχ
    have h := hx (x') hmem
    change B.pairHom x' x = 1 at h
    rw [hx'] at h
    simpa using h
  · intro hx x' hx'
    rw [B.symm]
    exact hx' x hx

/-- The character of `G / Y` attached to a point of `Y^⊥`. -/
noncomputable def dualToQuotChar (Y : AddSubgroup G) : B.dual Y →+ AddChar (G ⧸ Y) ℂ where
  toFun x := quotChar Y (B.pair x) fun y hy => by rw [B.symm]; exact x.2 y hy
  map_zero' := by
    ext q
    induction q using QuotientAddGroup.induction_on with
    | H g =>
      change B.pair ((0 : B.dual Y) : G) g = 1
      rw [AddSubgroup.coe_zero, B.symm]
      exact AddChar.map_zero_eq_one _
  map_add' a b := by
    ext q
    induction q using QuotientAddGroup.induction_on with
    | H g =>
      change B.pair ((a + b : B.dual Y) : G) g = B.pair a g * B.pair b g
      rw [AddSubgroup.coe_add, B.pair_add_left]

theorem dualToQuotChar_bijective (Y : AddSubgroup G) :
    Function.Bijective (B.dualToQuotChar Y) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h : B.pairHom x = 0 := by
      ext g
      have := congrArg (fun χ : AddChar (G ⧸ Y) ℂ => χ (g : G ⧸ Y)) hx
      exact this
    exact Subtype.ext (by simpa using B.pairHom_bijective.1 (h.trans B.pairHom.map_zero.symm))
  · intro χ
    obtain ⟨x, hx⟩ := B.pairHom_bijective.2 (χ.compAddMonoidHom (QuotientAddGroup.mk' Y))
    have hmem : x ∈ B.dual Y := by
      intro y hy
      rw [B.symm]
      change B.pairHom x y = 1
      rw [hx]
      simp [(QuotientAddGroup.eq_zero_iff y).mpr hy]
    refine ⟨⟨x, hmem⟩, ?_⟩
    ext q
    induction q using QuotientAddGroup.induction_on with
    | H g =>
      change B.pairHom x g = _
      rw [hx]
      rfl

/-- **Original Theorem 6.1, second half, for every finite Abelian group.**
`Y^⊥` is isomorphic to the factor group `X / Y`. -/
theorem nonempty_dual_addEquiv_quotient (Y : AddSubgroup G) :
    Nonempty (B.dual Y ≃+ G ⧸ Y) := by
  obtain ⟨e⟩ := nonempty_addEquiv_addChar (G ⧸ Y)
  exact ⟨(AddEquiv.ofBijective _ (B.dualToQuotChar_bijective Y)).trans e.symm⟩


/-! ## The natural product on `F^n` -/

section Natural
variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] (B : InnerProduct F)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The natural product `⟨x, y⟩ = ∏_t ⟨x_t, y_t⟩` is an inner product on `F^n`. -/
noncomputable def naturalInner : InnerProduct (ι → F) where
  pair := B.naturalChar
  symm a b := B.natural_comm a b
  nondegenerate a ha := by
    by_contra h
    push Not at h
    have hs := B.sum_natural a
    simp only [ha, ↓reduceIte] at hs
    have h1 : ∑ x' : ι → F, B.natural a x' = ∑ _x' : ι → F, (1 : ℂ) :=
      Finset.sum_congr rfl fun x' _ => h x'
    rw [h1] at hs
    simp at hs

/-- The dual for the natural product is the dual code. -/
theorem mem_naturalInner_dual (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)] (x' : ι → F) :
    x' ∈ B.naturalInner.dual Y ↔ x' ∈ B.dualCode (univ.filter (· ∈ Y)) := by
  simp [mem_dual, dualCode, naturalInner, naturalChar]

/-- **Original Theorem 6.1 for additive codes.** The dual `Y^⊥` of an additive code
`Y ⊆ F^n` is isomorphic to `F^n / Y`. -/
theorem nonempty_naturalDual_addEquiv (Y : AddSubgroup (ι → F)) :
    Nonempty (B.naturalInner.dual Y ≃+ (ι → F) ⧸ Y) :=
  B.naturalInner.nonempty_dual_addEquiv_quotient Y

end Natural

end InnerProduct
end Delsarte.Hamming
