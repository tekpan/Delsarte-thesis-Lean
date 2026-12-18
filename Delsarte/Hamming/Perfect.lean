module
public import Delsarte.Hamming.DualDistance
public import Delsarte.PolynomialSchemes.Codes

@[expose] public section

/-!
# Perfect additive codes and generalized Hadamard codes (original Theorem 6.5)

The Hamming scheme is metric (`scheme_isMetric`). An additive code of strength `2e`
and degree `e` (an additive tight design, or generalized Hadamard code of order `e`)
has a perfect dual code of order `e` (`dual_isPerfect_of_tight`): by Corollary 6.4
the dual has minimum distance at least `2e + 1` and external distance `e`, and by
Theorem 5.10 every word lies within the external distance of the dual code.
-/

namespace Delsarte.Hamming
open Finset

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] [Nontrivial F]

/-- The Hamming scheme is metric. -/
theorem scheme_isMetric : (scheme (ι := ι) (F := F)).IsMetric where
  symm := scheme_isSymmetric
  triangle x y z := by
    simp only [scheme_relation, distIndex_val]
    exact hammingDist_triangle x y z
  nondegenerate x y h := by
    classical
    simp only [scheme_relation, distIndex_val] at h ⊢
    obtain ⟨t, ht⟩ := Function.ne_iff.mp (hammingDist_pos.mp h)
    refine ⟨Function.update x t (y t), ?_, ?_⟩
    · unfold hammingDist
      rw [Finset.card_eq_one]
      refine ⟨t, ?_⟩
      ext s
      by_cases hs : s = t
      · subst hs
        simp [ht]
      · simp [hs]
    · unfold hammingDist
      have hfilter : (univ.filter fun s => Function.update x t (y t) s ≠ y s) =
          (univ.filter fun s => x s ≠ y s).erase t := by
        ext s
        by_cases hs : s = t
        · subst hs
          simp
        · simp [hs]
      rw [hfilter, Finset.card_erase_of_mem (by simp [ht])]
      have : 0 < (univ.filter fun s => x s ≠ y s).card :=
        Finset.card_pos.mpr ⟨t, by simp [ht]⟩
      omega

variable [AddCommGroup F]

/-- **Original Theorem 6.5.** Let `Y` be an additive code of strength `2e` and degree
`e`, a generalized Hadamard code of order `e`. Then its dual code `Y^⊥` is a perfect
code of order `e`: distinct dual codewords are at distance greater than `2e`, and
every word lies within distance `e` of a dual codeword. -/
theorem dual_isPerfect_of_tight (B : InnerProduct F) (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] (e : ℕ)
    (hdes : (scheme (ι := ι) (F := F)).IsDesign (spectralData ι F).toSpectralData
      (univ.filter (· ∈ Y)) (strengthSet (2 * e)))
    (hdeg : (scheme (ι := ι) (F := F)).degree (univ.filter (· ∈ Y)) = e) :
    (∀ c ∈ B.dualCode (univ.filter (· ∈ Y)), ∀ c' ∈ B.dualCode (univ.filter (· ∈ Y)),
        c ≠ c' → 2 * e < hammingDist c c') ∧
      ∀ x, ∃ c ∈ B.dualCode (univ.filter (· ∈ Y)), hammingDist x c ≤ e := by
  classical
  set Yf := univ.filter (· ∈ Y) with hYf
  set Y' := B.dualSubgroup Yf
  have hD : univ.filter (· ∈ Y') = B.dualCode Yf := by
    ext x'
    simp [Y', InnerProduct.mem_dualSubgroup]
  refine ⟨fun c hc c' hc' hne => ?_, fun x => ?_⟩
  · have hw := (isDesign_iff_dual_weight B Y (2 * e)).mp hdes
    have hmem : c - c' ∈ B.dualCode Yf := by
      rw [← InnerProduct.mem_dualSubgroup] at hc hc' ⊢
      exact Y'.sub_mem hc hc'
    have h1 : hammingDist c c' = hammingNorm (c - c') := by
      unfold hammingDist hammingNorm
      congr 1
      ext t
      simp [sub_eq_zero]
    rw [h1]
    exact hw _ hmem (sub_ne_zero.mpr hne)
  · have hext := externalDistance_eq_degree_dual B Y'
    rw [hD, B.dualCode_dualCode Y] at hext
    have hne : (B.dualCode Yf).Nonempty :=
      ⟨0, by rw [← InnerProduct.mem_dualSubgroup]; exact Y'.zero_mem⟩
    obtain ⟨c, hc, hxc⟩ := (scheme_isMetric (ι := ι) (F := F)).exists_mem_le_external
      (spectralData ι F) _ hne x
    refine ⟨c, hc, ?_⟩
    have hr : #(AssociationScheme.externalSet (spectralData ι F)
        ((scheme (ι := ι) (F := F)).innerDistribution (B.dualCode Yf))) =
        (scheme (ι := ι) (F := F)).externalDistance (spectralData ι F).toSpectralData
          (B.dualCode Yf) := rfl
    rw [hr, hext, hdeg] at hxc
    simpa using hxc

end Delsarte.Hamming
