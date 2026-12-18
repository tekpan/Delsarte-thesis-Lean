module
public import Mathlib.InformationTheory.Hamming
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.Factors

@[expose] public section

/-!
# Perfect codes and Lenstra's theorem on perfect group codes

A code `C ⊆ F^n` is *perfect of order `e`* if distinct codewords are at distance at
least `2e + 1` and every word lies within distance `e` of a codeword.

**Lenstra's theorem** (Theorem 2 of *Two theorems on perfect codes*, 1972), in the
Abelian case used by the thesis: if an additive code `Y ⊆ F^n` over a finite Abelian
group `F` is perfect of order `e` with `1 ≤ e < n`, then every nonzero element of `F`
has the same prime order `p`, so `|F|` is a power of `p`.

The proof follows Lenstra. If `g` has weight `e + 1`, the codeword `c` within distance
`e` of `g` agrees with `g` on the support of `g` and has exactly `e` further nonzero
coordinates (since `c ≠ 0` has weight at least `2e + 1`). Put an element `a₂` of prime
order `p` and an arbitrary `a ≠ 0` into the support of `g`. Then `p c` is a codeword
that vanishes at the coordinate of `a₂`, so its weight is at most `2e`; hence `p c = 0`
and `p a = 0`.
-/

open Finset

namespace Delsarte.Perfect

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- A code is perfect of order `e`: distinct codewords are at distance greater than
`2e`, and every word is within distance `e` of a codeword. -/
structure IsPerfect (C : Set (ι → F)) (e : ℕ) : Prop where
  /-- Distinct codewords are at distance at least `2e + 1`. -/
  dist : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → 2 * e < hammingDist c c'
  /-- Every word is within distance `e` of a codeword. -/
  cover : ∀ x, ∃ c ∈ C, hammingDist x c ≤ e

variable [AddCommGroup F]

/-- The support of a word. -/
def supp (v : ι → F) : Finset ι := univ.filter fun t => v t ≠ 0

omit [DecidableEq ι] in
theorem card_supp (v : ι → F) : (supp v).card = hammingNorm v := rfl

omit [DecidableEq ι] in
/-- In a perfect additive code, a nonzero codeword has weight greater than `2e`. -/
theorem lt_hammingNorm {Y : AddSubgroup (ι → F)} {e : ℕ} (hP : IsPerfect (Y : Set (ι → F)) e)
    {c : ι → F} (hc : c ∈ Y) (h0 : c ≠ 0) : 2 * e < hammingNorm c := by
  have := hP.dist c hc 0 Y.zero_mem h0
  rwa [hammingDist_zero_right] at this

/-- **Lenstra's remark.** If `w(g) = e + 1` and the codeword `c` is within distance `e` of
`g`, then `c` agrees with `g` on the support of `g`, and has at most `e` nonzero
coordinates outside it. -/
theorem agree_of_weight {Y : AddSubgroup (ι → F)} {e : ℕ} (hP : IsPerfect (Y : Set (ι → F)) e)
    {g c : ι → F} (hg : hammingNorm g = e + 1) (hc : c ∈ Y) (hd : hammingDist g c ≤ e) :
    (∀ t, g t ≠ 0 → c t = g t) ∧ ((supp c).filter fun t => g t = 0).card ≤ e := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [hammingDist_zero_right] at hd
    omega
  have hwc := lt_hammingNorm hP hc hc0
  set O := (supp c).filter fun t => g t = 0
  set B := (supp g).filter fun t => c t ≠ g t
  have hOB : O.card + B.card ≤ e := by
    have hdisj : Disjoint O B := by
      rw [Finset.disjoint_left]
      intro t ht htB
      simp only [O, B, supp, Finset.mem_filter, Finset.mem_univ, true_and] at ht htB
      exact htB.1 ht.2
    have hsub : O ∪ B ⊆ univ.filter fun t => g t ≠ c t := by
      intro t ht
      simp only [O, B, supp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at ht ⊢
      rcases ht with ⟨h1, h2⟩ | ⟨_, h2⟩
      · rw [h2]; exact fun h => h1 h.symm
      · exact fun h => h2 h.symm
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at this
    exact this.trans hd
  have hcO : hammingNorm c ≤ O.card + (e + 1) := by
    rw [← card_supp, ← hg, ← card_supp]
    calc (supp c).card ≤ (O ∪ supp g).card := by
          apply Finset.card_le_card
          intro t ht
          by_cases hgt : g t = 0
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hgt⟩)
          · exact Finset.mem_union_right _ (by simp [supp, hgt])
      _ ≤ O.card + (supp g).card := Finset.card_union_le _ _
  have hB : B.card = 0 := by omega
  refine ⟨fun t ht => ?_, by omega⟩
  by_contra hne
  have : t ∈ B := by simp [B, supp, ht, hne]
  rw [Finset.card_eq_zero] at hB
  simp [hB] at this

/-- **Lenstra's theorem, step (i), Abelian case.** If an additive code is perfect of
order `e` with `1 ≤ e < n`, and `a₂ ∈ F` has prime order `p`, then `p a = 0` for every
`a ∈ F`. -/
theorem nsmul_eq_zero {Y : AddSubgroup (ι → F)} {e : ℕ} (hP : IsPerfect (Y : Set (ι → F)) e)
    (he : 1 ≤ e) (hn : e < Fintype.card ι) {p : ℕ} {a₂ : F} (ha₂ : addOrderOf a₂ = p)
    (hp : p.Prime) (a : F) : p • a = 0 := by
  classical
  by_cases ha : a = 0
  · rw [ha, smul_zero]
  have ha₂0 : a₂ ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at ha₂
    exact hp.one_lt.ne' ha₂.symm
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι)) (n := e + 1)
    (by simpa using hn)
  obtain ⟨t₁, ht₁, t₂, ht₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  let g : ι → F := fun t => if t = t₁ then a else if t ∈ A then a₂ else 0
  have hsupp : supp g = A := by
    ext t
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, g]
    by_cases h1 : t = t₁
    · subst h1; simp [ha, ht₁]
    · by_cases hA' : t ∈ A <;> simp [h1, hA', ha₂0]
  have hg : hammingNorm g = e + 1 := by rw [← card_supp, hsupp, hA]
  obtain ⟨c, hc, hd⟩ := hP.cover g
  rw [hammingDist_comm] at hd
  obtain ⟨hagree, hout⟩ := agree_of_weight hP hg hc (by rwa [hammingDist_comm] at hd)
  have hpc : p • c ∈ Y := Y.nsmul_mem hc p
  have hsmall : hammingNorm (p • c) ≤ 2 * e := by
    rw [← card_supp]
    have hsub : supp (p • c) ⊆ ((supp c).filter fun t => g t = 0) ∪ A.erase t₂ := by
      intro t ht
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply] at ht
      by_cases hgt : g t = 0
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, hgt⟩)
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h; rw [h, smul_zero] at ht; exact ht rfl
      · have htA : t ∈ A := by rw [← hsupp]; simp [supp, hgt]
        refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, htA⟩)
        rintro rfl
        apply ht
        rw [hagree t hgt]
        simp only [g, Ne.symm h12, ↓reduceIte, ht₂]
        rw [← ha₂]
        exact addOrderOf_nsmul_eq_zero a₂
    calc (supp (p • c)).card ≤ (((supp c).filter fun t => g t = 0) ∪ A.erase t₂).card :=
          Finset.card_le_card hsub
      _ ≤ ((supp c).filter fun t => g t = 0).card + (A.erase t₂).card :=
          Finset.card_union_le _ _
      _ ≤ e + e := by
          rw [Finset.card_erase_of_mem ht₂, hA]
          omega
      _ = 2 * e := by ring
  have hpc0 : p • c = 0 := by
    by_contra h
    have := lt_hammingNorm hP hpc h
    omega
  have h1 := congrFun hpc0 t₁
  have hct : c t₁ = a := by
    rw [hagree t₁ (by simp [g, ha])]
    simp [g]
  simpa [hct] using h1

/-- **Lenstra's theorem (Abelian case).** If an additive code over a finite Abelian
group `F` with `|F| ≥ 2` is perfect of order `e`, with `1 ≤ e < n`, then there is a
prime `p` with `p a = 0` for all `a ∈ F`, and `|F|` is a power of `p`. -/
theorem prime_power_of_perfect [Fintype F] [Nontrivial F] {Y : AddSubgroup (ι → F)} {e : ℕ}
    (hP : IsPerfect (Y : Set (ι → F)) e) (he : 1 ≤ e) (hn : e < Fintype.card ι) :
    ∃ p, p.Prime ∧ (∀ a : F, p • a = 0) ∧ ∃ m, Fintype.card F = p ^ m := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := Fintype.card F)
    (by have := Fintype.one_lt_card (α := F); omega)
  have := Fact.mk hp
  obtain ⟨a₂, ha₂⟩ := exists_prime_addOrderOf_dvd_card p hpd
  have hall := nsmul_eq_zero hP he hn ha₂ hp
  refine ⟨p, hp, hall, _, Nat.eq_prime_pow_of_unique_prime_dvd Fintype.card_ne_zero ?_⟩
  intro r hr hrd
  have := Fact.mk hr
  obtain ⟨b, hb⟩ := exists_prime_addOrderOf_dvd_card r hrd
  have hdvd : addOrderOf b ∣ p := addOrderOf_dvd_of_nsmul_eq_zero (hall b)
  rw [hb] at hdvd
  exact (Nat.prime_dvd_prime_iff_eq hr hp).mp hdvd

end Delsarte.Perfect
