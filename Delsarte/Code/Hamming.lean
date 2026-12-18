module
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Tactic

@[expose] public section

/-! # Finite codes and the geometric sphere-packing argument -/
namespace Delsarte.Code
open Finset
variable {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}

/-- A radius-`e` Hamming ball, including its center. -/
def ball (e : ℕ) (x : Fin n → F) : Finset (Fin n → F) :=
  univ.filter fun y => hammingDist x y ≤ e

/-- The minimum-distance condition is stated for every actual distinct pair of codewords. -/
def Separated (Y : Finset (Fin n → F)) (d : ℕ) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → d ≤ hammingDist x y

/-- The characteristic property of membership in a Hamming ball. -/
@[simp] theorem mem_ball (e : ℕ) (x y : Fin n → F) :
    y ∈ ball e x ↔ hammingDist x y ≤ e := by simp [ball]

/-- The center lies in its ball. -/
theorem center_mem_ball (e : ℕ) (x : Fin n → F) : x ∈ ball e x := by simp

/-- Balls of radius `e` are disjoint when the center distance exceeds `2e`. -/
theorem balls_disjoint (e : ℕ) (x y : Fin n → F)
    (hxy : 2 * e < hammingDist x y) : Disjoint (ball e x) (ball e y) := by
  rw [Finset.disjoint_left]
  intro z hx hy
  have hx' : hammingDist x z ≤ e := mem_ball _ _ _ |>.mp hx
  have hy' : hammingDist z y ≤ e := by
    simpa [hammingDist_comm] using (mem_ball _ _ _ |>.mp hy)
  have ht := hammingDist_triangle x z y
  omega

/-- The spheres used in original Theorem 5.7 are pairwise disjoint. -/
theorem packing_disjoint (Y : Finset (Fin n → F)) (d e : ℕ)
    (hY : Separated Y d) (he : 2 * e < d) :
    ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → Disjoint (ball e x) (ball e y) := by
  intro x hx y hy hxy
  exact balls_disjoint e x y (he.trans_le (hY x hx y hy hxy))

/-- Original sphere-packing inequality in its geometric counting form. -/
theorem packing_bound (Y : Finset (Fin n → F)) (d e : ℕ)
    (hY : Separated Y d) (he : 2 * e < d) :
    (∑ y ∈ Y, (ball e y).card) ≤ Fintype.card F ^ n := by
  have hd : (↑Y : Set (Fin n → F)).PairwiseDisjoint (ball e) :=
    packing_disjoint Y d e hY he
  calc
    _ = (Y.biUnion (ball e)).card := (Finset.card_biUnion hd).symm
    _ ≤ Fintype.card (Fin n → F) := Finset.card_le_univ _
    _ = _ := by simp

/-- An injective coordinate projection gives the counting form of Singleton's bound.
This theorem isolates the counting step; deriving injectivity from an arbitrary
minimum-distance hypothesis and a chosen puncturing set remains separate. -/
theorem projection_card_bound {k : ℕ} (Y : Finset (Fin n → F))
    (p : (Fin n → F) → (Fin k → F))
    (hp : Set.InjOn p (↑Y : Set (Fin n → F))) :
    Y.card ≤ Fintype.card F ^ k := by
  calc
    Y.card = (Y.image p).card := (Finset.card_image_iff.mpr hp).symm
    _ ≤ Fintype.card (Fin k → F) := Finset.card_le_univ _
    _ = _ := by simp

/-- Singleton's bound for an arbitrary retained coordinate set. Agreement on
those coordinates confines all differences to its complement, contradicting
minimum distance if the complement has fewer than `d` coordinates. -/
theorem singleton_bound (Y : Finset (Fin n → F)) (d : ℕ)
    (hY : Separated Y d) (L : Finset (Fin n)) (hL : n - L.card < d) :
    Y.card ≤ Fintype.card F ^ L.card := by
  let p : (Fin n → F) → (L → F) := fun x i => x i
  have hp : Set.InjOn p (↑Y : Set (Fin n → F)) := by
    intro x hx y hy hxy
    by_contra hne
    have hmin := hY x hx y hy hne
    have hs : (univ.filter fun i => x i ≠ y i) ⊆ univ \ L := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      simp only [mem_sdiff, mem_univ, true_and]
      intro hiL
      exact hi (congrFun hxy (⟨i, hiL⟩ : L))
    have hdist : hammingDist x y ≤ n - L.card := by
      calc
        _ ≤ (univ \ L).card := Finset.card_le_card hs
        _ = _ := by rw [Finset.card_sdiff]; simp
    omega
  calc
    Y.card = (Y.image p).card := (Finset.card_image_iff.mpr hp).symm
    _ ≤ Fintype.card (L → F) := Finset.card_le_univ _
    _ = _ := by simp

end Delsarte.Code
