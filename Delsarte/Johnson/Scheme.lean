module
public import Delsarte.AssociationScheme.Homogeneous
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# The Johnson scheme `J(n, v)` (original Section 4.2)

The points are the `n`-subsets of a `v`-set `α`, and two subsets `x, y` are
`i`th associates when `|x ∩ y| = n - i`. For `2n ≤ v` all `n + 1` relations occur.

As for the Hamming scheme, the axioms are proved by two-point homogeneity: two
pairs of `n`-subsets with intersections of the same size are related by a
permutation of `α`. Such a permutation exists because the "Venn diagram" maps
`a ↦ (a ∈ x, a ∈ y)` have fibres of equal sizes.
-/

namespace Delsarte

open Finset

/-- If two maps `f g : α → β` have fibres of the same sizes, then `g ∘ σ = f` for
some permutation `σ` of `α`. -/
theorem exists_perm_comp_eq_of_card_fiber {α β : Type*} [Fintype α] [DecidableEq β]
    (f g : α → β)
    (h : ∀ b, (univ.filter fun a => f a = b).card = (univ.filter fun a => g a = b).card) :
    ∃ σ : Equiv.Perm α, ∀ a, g (σ a) = f a := by
  classical
  have e : ∀ b, {a // f a = b} ≃ {a // g a = b} := fun b =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h b])
  let σ : α ≃ α := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨σ, fun a => (e (f a) ⟨a, rfl⟩).property⟩

namespace Johnson

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- The `n`-subsets of `α`. -/
abbrev Point (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :=
  {s : Finset α // s.card = n}

/-- The relation index `n - |x ∩ y|` of two `n`-subsets. -/
def relIndex (x y : Point α n) : Fin (n + 1) :=
  ⟨n - (x.1 ∩ y.1).card, by omega⟩

/-- `|x ∩ y| ≤ n`. -/
theorem card_inter_le (x y : Point α n) : (x.1 ∩ y.1).card ≤ n :=
  calc (x.1 ∩ y.1).card ≤ x.1.card := Finset.card_le_card Finset.inter_subset_left
    _ = n := x.2

/-- Index zero is the diagonal: `|x ∩ y| = n` only for `x = y`. -/
theorem relIndex_eq_zero_iff (x y : Point α n) : relIndex x y = 0 ↔ x = y := by
  constructor
  · intro h
    have h' : n - (x.1 ∩ y.1).card = 0 := congrArg Fin.val h
    have hc : (x.1 ∩ y.1).card = n := le_antisymm (card_inter_le x y) (by omega)
    have hx : x.1 ∩ y.1 = x.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc, x.2])
    have hy : x.1 ∩ y.1 = y.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hc, y.2])
    exact Subtype.ext (hx.symm.trans hy)
  · rintro rfl
    exact Fin.ext (by simp [relIndex, x.2])

/-- The Johnson relations are symmetric. -/
theorem relIndex_symm (x y : Point α n) : relIndex x y = relIndex y x := by
  simp [relIndex, Finset.inter_comm]

/-- Every relation index occurs once `2n ≤ v`. -/
theorem exists_relIndex_eq (hn : 2 * n ≤ Fintype.card α) (i : Fin (n + 1)) :
    ∃ x y : Point α n, relIndex x y = i := by
  have hi := i.isLt
  obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq (s := (univ : Finset α))
    (n := n + i) (by rw [Finset.card_univ]; omega)
  obtain ⟨x, hxU, hx⟩ := Finset.exists_subset_card_eq (s := U) (n := n) (by omega)
  obtain ⟨V, hVx, hV⟩ := Finset.exists_subset_card_eq (s := x) (n := n - i) (by omega)
  have hW : (U \ x).card = i := by
    rw [Finset.card_sdiff_of_subset hxU]
    omega
  have hdisj : Disjoint V (U \ x) :=
    Finset.disjoint_of_subset_left hVx Finset.disjoint_sdiff
  have hy : (V ∪ (U \ x)).card = n := by
    rw [Finset.card_union_of_disjoint hdisj, hV, hW]
    omega
  refine ⟨⟨x, hx⟩, ⟨V ∪ (U \ x), hy⟩, Fin.ext ?_⟩
  have hinter : x ∩ (V ∪ (U \ x)) = V := by
    rw [Finset.inter_union_distrib_left, Finset.inter_sdiff_self, Finset.union_empty,
      Finset.inter_eq_right.mpr hVx]
  simp only [relIndex, hinter, hV]
  omega

/-- The Venn-diagram map of a pair of subsets. -/
def venn (x y : Finset α) (a : α) : Bool × Bool := (decide (a ∈ x), decide (a ∈ y))

/-- The fibre sizes of the Venn-diagram map depend only on `|x|`, `|y|` and `|x ∩ y|`. -/
theorem card_venn_fiber (x y : Finset α) (b : Bool × Bool) :
    (univ.filter fun a => venn x y a = b).card =
      match b with
      | (true, true) => (x ∩ y).card
      | (true, false) => x.card - (x ∩ y).card
      | (false, true) => y.card - (x ∩ y).card
      | (false, false) => Fintype.card α + (x ∩ y).card - x.card - y.card := by
  have h1 := Finset.card_sdiff_add_card_inter x y
  have h2 := Finset.card_sdiff_add_card_inter y x
  have h3 := Finset.card_union_add_card_inter x y
  have h4 : (x ∪ y)ᶜ.card = Fintype.card α - (x ∪ y).card := Finset.card_compl _
  have h5 : (x ∪ y).card ≤ Fintype.card α := Finset.card_le_univ _
  rw [Finset.inter_comm] at h2
  obtain ⟨b₁, b₂⟩ := b
  cases b₁ <;> cases b₂
  · have : (univ.filter fun a => venn x y a = (false, false)) = (x ∪ y)ᶜ := by
      ext a
      simp [venn]
    rw [this]
    dsimp only
    omega
  · have : (univ.filter fun a => venn x y a = (false, true)) = y \ x := by
      ext a
      simp [venn, and_comm]
    rw [this]
    dsimp only
    omega
  · have : (univ.filter fun a => venn x y a = (true, false)) = x \ y := by
      ext a
      simp [venn]
    rw [this]
    dsimp only
    omega
  · have : (univ.filter fun a => venn x y a = (true, true)) = x ∩ y := by
      ext a
      simp [venn]
    rw [this]

/-- A permutation of `α` acts on `n`-subsets. -/
def permPoint (σ : Equiv.Perm α) : Point α n ≃ Point α n where
  toFun x := ⟨x.1.map σ.toEmbedding, by rw [Finset.card_map, x.2]⟩
  invFun x := ⟨x.1.map σ.symm.toEmbedding, by rw [Finset.card_map, x.2]⟩
  left_inv x := Subtype.ext (by simp [Finset.map_map])
  right_inv x := Subtype.ext (by simp [Finset.map_map])

/-- Permutations of the ground set preserve the relation index. -/
theorem relIndex_permPoint (σ : Equiv.Perm α) (x y : Point α n) :
    relIndex (permPoint σ x) (permPoint σ y) = relIndex x y := by
  simp [relIndex, permPoint, ← Finset.map_inter]

/-- **Two-point homogeneity of `J(n, v)`.** -/
theorem exists_perm (x y x' y' : Point α n) (h : relIndex x y = relIndex x' y') :
    ∃ σ : Equiv.Perm α, permPoint σ x = x' ∧ permPoint σ y = y' := by
  have hc : (x.1 ∩ y.1).card = (x'.1 ∩ y'.1).card := by
    have h' : n - (x.1 ∩ y.1).card = n - (x'.1 ∩ y'.1).card := congrArg Fin.val h
    have := card_inter_le x y
    have := card_inter_le x' y'
    omega
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_card_fiber (venn x.1 y.1) (venn x'.1 y'.1)
    (fun b => by
      rw [card_venn_fiber, card_venn_fiber, x.2, y.2, x'.2, y'.2, hc])
  have hmem : ∀ a, (σ a ∈ x'.1 ↔ a ∈ x.1) ∧ (σ a ∈ y'.1 ↔ a ∈ y.1) := by
    intro a
    have := hσ a
    simp only [venn, Prod.mk.injEq, decide_eq_decide] at this
    exact this
  refine ⟨σ, Subtype.ext ?_, Subtype.ext ?_⟩
  · ext b
    simp only [permPoint, Equiv.coe_fn_mk, Finset.mem_map_equiv]
    rw [← (hmem (σ.symm b)).1, Equiv.apply_symm_apply]
  · ext b
    simp only [permPoint, Equiv.coe_fn_mk, Finset.mem_map_equiv]
    rw [← (hmem (σ.symm b)).2, Equiv.apply_symm_apply]

variable (α n) in
/-- The Johnson relation-index function as a homogeneous relation. -/
def homogeneousRelation (hn : 2 * n ≤ Fintype.card α) :
    AssociationScheme.HomogeneousRelation (Point α n) (Fin (n + 1)) where
  relation := relIndex
  nonempty_relation i := exists_relIndex_eq hn i
  diagonal := relIndex_eq_zero_iff
  symm := relIndex_symm
  homogeneous x y x' y' h := by
    obtain ⟨σ, hx, hy⟩ := exists_perm x y x' y' h
    exact ⟨permPoint σ, relIndex_permPoint σ, hx, hy⟩

variable (α n) in
/-- **The Johnson scheme `J(n, v)`** on the `n`-subsets of `α`, for `2n ≤ |α|`. -/
noncomputable def scheme (hn : 2 * n ≤ Fintype.card α) :
    AssociationScheme (Point α n) (Fin (n + 1)) :=
  AssociationScheme.ofHomogeneous (homogeneousRelation α n hn)

@[simp] theorem scheme_relation (hn : 2 * n ≤ Fintype.card α) (x y : Point α n) :
    (scheme α n hn).relation x y = relIndex x y := rfl

/-- The Johnson scheme is symmetric. -/
theorem scheme_isSymmetric (hn : 2 * n ≤ Fintype.card α) : (scheme α n hn).IsSymmetric :=
  AssociationScheme.ofHomogeneous_isSymmetric _

/-- **The valencies of `J(n, v)`**: `v_i = (n choose i)(v - n choose i)`. A neighbour
`y` of `x` at index `i` is determined by `x ∩ y` (an `(n - i)`-subset of `x`) and
`y \ x` (an `i`-subset of the complement). -/
theorem valency_eq (hn : 2 * n ≤ Fintype.card α) (i : Fin (n + 1)) :
    (scheme α n hn).valency i = n.choose i * (Fintype.card α - n).choose i := by
  obtain ⟨x, -, -⟩ := exists_relIndex_eq hn 0
  rw [← (scheme α n hn).valency_count i x]
  have hi := i.isLt
  have hprod : n.choose i * (Fintype.card α - n).choose i =
      ((x.1.powersetCard (n - i)) ×ˢ (x.1ᶜ.powersetCard i)).card := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, x.2,
      Finset.card_compl, x.2, Nat.choose_symm (by omega)]
  rw [hprod]
  have hmem : ∀ p ∈ (x.1.powersetCard (n - i)) ×ˢ (x.1ᶜ.powersetCard i),
      (∀ a ∈ p.1, a ∈ x.1) ∧ p.1.card = n - i ∧ (∀ a ∈ p.2, a ∉ x.1) ∧ p.2.card = i := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
    exact ⟨fun a ha => hp.1.1 ha, hp.1.2, fun a ha => Finset.mem_compl.mp (hp.2.1 ha),
      hp.2.2⟩
  have hunion : ∀ p ∈ (x.1.powersetCard (n - i)) ×ˢ (x.1ᶜ.powersetCard i),
      (p.1 ∪ p.2).card = n := by
    intro p hp
    obtain ⟨hA, hAc, hB, hBc⟩ := hmem p hp
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun a ha hb => hB a hb (hA a ha)),
      hAc, hBc]
    omega
  have hinter : ∀ p ∈ (x.1.powersetCard (n - i)) ×ˢ (x.1ᶜ.powersetCard i),
      x.1 ∩ (p.1 ∪ p.2) = p.1 ∧ (p.1 ∪ p.2) \ x.1 = p.2 := by
    intro p hp
    obtain ⟨hA, -, hB, -⟩ := hmem p hp
    constructor
    · ext a
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx, ha | hb⟩
        · exact ha
        · exact absurd hx (hB a hb)
      · intro ha
        exact ⟨hA a ha, Or.inl ha⟩
    · ext a
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨ha | hb, hx⟩
        · exact absurd (hA a ha) hx
        · exact hb
      · intro hb
        exact ⟨Or.inr hb, hB a hb⟩
  have hrel : ∀ y : Point α n, relIndex x y = i ↔ (x.1 ∩ y.1).card = n - i := by
    intro y
    have := card_inter_le x y
    constructor
    · intro h
      have h' : n - (x.1 ∩ y.1).card = i := congrArg Fin.val h
      omega
    · intro h
      exact Fin.ext (by simp only [relIndex]; omega)
  refine Finset.card_bij' (fun y _ => (x.1 ∩ y.1, y.1 \ x.1))
    (fun p hp => ⟨p.1 ∪ p.2, hunion p hp⟩) ?_ ?_ ?_ ?_
  · intro y hy
    have hc := (hrel y).mp (Finset.mem_filter.mp hy).2
    have h1 := Finset.card_sdiff_add_card_inter y.1 x.1
    rw [Finset.inter_comm, hc, y.2] at h1
    simp only [Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_left, hc⟩, ⟨fun a ha => ?_, by omega⟩⟩
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp ha).2
  · intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change relIndex x _ = i
    rw [hrel]
    simp only
    rw [(hinter p hp).1, (hmem p hp).2.1]
  · intro y _
    apply Subtype.ext
    ext a
    by_cases ha : a ∈ x.1 <;> simp [ha]
  · intro p hp
    simp only
    rw [(hinter p hp).1, (hinter p hp).2]

end Johnson

end Delsarte
