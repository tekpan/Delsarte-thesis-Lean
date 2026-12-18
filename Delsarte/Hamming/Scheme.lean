module
public import Delsarte.AssociationScheme.Homogeneous
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# The Hamming scheme `H(n, q)` (original Section 4.1)

The points are the words `x : ι → F` over a finite alphabet `F` with at least two
letters, and two words are `i`th associates when their Hamming distance is `i`.
The relation classes are indexed by `Fin (n + 1)` where `n = |ι|`.

The scheme axioms are proved by two-point homogeneity: a permutation of the
coordinates followed by a permutation of the alphabet in each coordinate maps
any pair of words at distance `i` to any other such pair.
-/

namespace Delsarte.Hamming
open Finset

variable {ι F : Type*} [Fintype ι] [DecidableEq F]

/-- The Hamming distance as a relation index in `Fin (n + 1)`. -/
def distIndex (x y : ι → F) : Fin (Fintype.card ι + 1) :=
  ⟨hammingDist x y, Nat.lt_succ_of_le hammingDist_le_card_fintype⟩

@[simp] theorem distIndex_val (x y : ι → F) : (distIndex x y).val = hammingDist x y := rfl

/-- Any two pairs of letters that are both equal or both distinct are related by a
permutation of the alphabet. -/
theorem exists_perm_pair (a b a' b' : F) (h : a = b ↔ a' = b') :
    ∃ π : Equiv.Perm F, π a = a' ∧ π b = b' := by
  by_cases hab : a = b
  · subst hab
    have : a' = b' := h.mp rfl
    subst this
    exact ⟨Equiv.swap a a', by simp, by simp⟩
  · have hab' : a' ≠ b' := fun h' => hab (h.mpr h')
    set c := Equiv.swap a a' b with hc
    have hca : c ≠ a' := by
      intro h'
      apply hab
      have := congrArg (Equiv.swap a a') h'
      simp only [hc, Equiv.swap_apply_self] at this
      rw [this, Equiv.swap_apply_right]
    refine ⟨(Equiv.swap a a').trans (Equiv.swap c b'), ?_, ?_⟩
    · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
      rw [Equiv.swap_apply_of_ne_of_ne hca.symm hab']
    · simp only [Equiv.trans_apply, ← hc, Equiv.swap_apply_left]

/-- Permuting the coordinates does not change Hamming distances. -/
theorem hammingDist_comp_perm (σ : Equiv.Perm ι) (u v : ι → F) :
    hammingDist (fun s => u (σ.symm s)) (fun s => v (σ.symm s)) = hammingDist u v := by
  unfold hammingDist
  apply Finset.card_equiv σ.symm
  intro s
  simp

/-- **Two-point homogeneity of Hamming space.** Two pairs of words at the same
distance are related by a distance-preserving bijection of the words. -/
theorem exists_isometry (x y x' y' : ι → F) (h : hammingDist x y = hammingDist x' y') :
    ∃ g : (ι → F) ≃ (ι → F),
      (∀ u v, hammingDist (g u) (g v) = hammingDist u v) ∧ g x = x' ∧ g y = y' := by
  classical
  let p : ι → Prop := fun t => x t ≠ y t
  let q : ι → Prop := fun t => x' t ≠ y' t
  have hcard : Fintype.card {t // p t} = Fintype.card {t // q t} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h
  let e : {t // p t} ≃ {t // q t} := Fintype.equivOfCardEq hcard
  let σ : Equiv.Perm ι := e.extendSubtype
  have hσ (t : ι) : p t ↔ q (σ t) := by
    by_cases ht : p t
    · exact ⟨fun _ => e.extendSubtype_mem t ht, fun _ => ht⟩
    · exact ⟨fun h' => absurd h' ht, fun h' => absurd h' (e.extendSubtype_not_mem t ht)⟩
  have hpair (s : ι) : x (σ.symm s) = y (σ.symm s) ↔ x' s = y' s := by
    have := hσ (σ.symm s)
    simp only [Equiv.apply_symm_apply, p, q] at this
    exact not_iff_not.mp this
  let π : ι → Equiv.Perm F := fun s =>
    (exists_perm_pair (x (σ.symm s)) (y (σ.symm s)) (x' s) (y' s) (hpair s)).choose
  have hπ (s : ι) : π s (x (σ.symm s)) = x' s ∧ π s (y (σ.symm s)) = y' s :=
    (exists_perm_pair (x (σ.symm s)) (y (σ.symm s)) (x' s) (y' s) (hpair s)).choose_spec
  let g : (ι → F) ≃ (ι → F) :=
    (Equiv.arrowCongr σ (Equiv.refl F)).trans (Equiv.piCongrRight fun s => π s)
  have hg (u : ι → F) (s : ι) : g u s = π s (u (σ.symm s)) := rfl
  refine ⟨g, fun u v => ?_, funext fun s => (hπ s).1, funext fun s => (hπ s).2⟩
  have h1 : hammingDist (g u) (g v) =
      hammingDist (fun s => u (σ.symm s)) (fun s => v (σ.symm s)) := by
    have := hammingDist_comp (fun s => (π s : F → F)) (x := fun s => u (σ.symm s))
      (y := fun s => v (σ.symm s)) (fun s => (π s).injective)
    exact this
  rw [h1, hammingDist_comp_perm]

variable [DecidableEq ι] [Fintype F] [Nontrivial F]

/-- The Hamming distance, as a two-point homogeneous relation. -/
noncomputable def homogeneousRelation :
    AssociationScheme.HomogeneousRelation (ι → F) (Fin (Fintype.card ι + 1)) where
  relation := distIndex
  nonempty_relation i := by
    classical
    obtain ⟨a, b, hab⟩ := exists_pair_ne F
    obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι))
      (n := i.val) (by simpa using Nat.lt_succ_iff.mp i.isLt)
    refine ⟨fun _ => a, fun t => if t ∈ T then b else a, Fin.ext ?_⟩
    simp only [distIndex_val, hammingDist]
    rw [← hT]
    congr 1
    ext t
    by_cases ht : t ∈ T <;> simp [ht, hab]
  diagonal x y := by simp [Fin.ext_iff, distIndex]
  symm x y := Fin.ext (hammingDist_comm x y)
  homogeneous x y x' y' h := by
    obtain ⟨g, hg, hx, hy⟩ := exists_isometry x y x' y' (congrArg Fin.val h)
    exact ⟨g, fun a b => Fin.ext (hg a b), hx, hy⟩

/-- The Hamming scheme `H(n, q)` on the words `ι → F`. -/
noncomputable def scheme : AssociationScheme (ι → F) (Fin (Fintype.card ι + 1)) :=
  AssociationScheme.ofHomogeneous homogeneousRelation

@[simp] theorem scheme_relation (x y : ι → F) :
    (scheme (ι := ι) (F := F)).relation x y = distIndex x y := rfl

/-- The Hamming scheme is symmetric. -/
theorem scheme_isSymmetric : (scheme (ι := ι) (F := F)).IsSymmetric :=
  AssociationScheme.ofHomogeneous_isSymmetric _

/-- The adjacency matrices of the Hamming scheme are the distance matrices. -/
theorem scheme_adjacency_apply (R : Type*) [Semiring R] (i : Fin (Fintype.card ι + 1))
    (x y : ι → F) :
    (scheme (ι := ι) (F := F)).adjacency R i x y = if hammingDist x y = i.val then 1 else 0 := by
  simp [AssociationScheme.adjacency, Fin.ext_iff]

end Delsarte.Hamming
