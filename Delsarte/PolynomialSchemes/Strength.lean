module
public import Delsarte.PolynomialSchemes.Designs
public import Delsarte.PolynomialSchemes.QPolynomial
public import Delsarte.AssociationScheme.CharacteristicMatrices

@[expose] public section

/-!
# The strength of a design and its characteristic matrices

Original Theorem 5.18. In a Q-polynomial scheme, let `H_k` be the characteristic
matrices of a nonempty subset `Y` (original Section 3.5) and
`G_e = [H_0, H_1, …, H_e]`. Then:

* `Y` is a `2e`-design if and only if `G_eᵀ G_e = |Y| I`
  (`isDesign_two_mul_iff`);
* a `2e`-design is a `(2e+1)`-design if and only if `G_eᵀ H_{e+1} = 0`
  (`isDesign_two_mul_add_one_iff`).

Hence, if `e` is the largest integer with `G_eᵀ G_e = |Y| I`, the maximum strength
of `Y` is `2e + 1` or `2e` according as `G_eᵀ H_{e+1}` vanishes or not
(`maxStrength`).

The proof combines original Theorem 3.15 (`charMat_mul_eq_zero_iff`,
`charMat_mul_self_eq_iff`) with the Krein conditions of Theorem 5.16:
`q_{i,j}^{(k)} = 0` for `k > i + j`, and `q_{i,j}^{(i+j)} ≠ 0`.
-/

namespace Delsarte.AssociationScheme
open Finset Polynomial Matrix Delsarte.PolynomialTheory
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
variable {S : AssociationScheme X (Fin (n + 1))}

namespace CanonicalSpectralData
variable {D : S.CanonicalSpectralData}
variable {C : Fin (n + 1) → Type*} [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
variable (F : D.SpectralFrame C)

namespace SpectralFrame

/-- `G_eᵀ G_e = |Y| I` for `G_e = [H_0, …, H_e]`: the characteristic matrices
`H_i`, `i ≤ e`, are pairwise orthogonal with `H_iᵀ H_i = |Y| I`. -/
def GramOrth (Y : Finset X) (e : ℕ) : Prop :=
  (∀ i j : Fin (n + 1), i.val ≤ e → j.val ≤ e → i ≠ j →
      (F.charMat Y i)ᵀ * F.charMat Y j = 0) ∧
    ∀ i : Fin (n + 1), i.val ≤ e →
      (F.charMat Y i)ᵀ * F.charMat Y i = (Y.card : ℝ) • (1 : Matrix (C i) (C i) ℝ)

omit [∀ k, DecidableEq (C k)] in
/-- In a design of strength `m`, the products `q_{i,j}^{(k)} (aQ)_k`, `k ≠ 0`,
vanish whenever `i + j ≤ m` (Krein conditions, upper range). -/
theorem krein_mul_transform_eq_zero (hK : D.KreinConditions) (Y : Finset X) {m : ℕ}
    (hY : S.IsDesign D.toSpectralData Y (strengthSet m)) (i j : Fin (n + 1))
    (hij : i.val + j.val ≤ m) (k : Fin (n + 1)) (hk : k ≠ 0) :
    D.krein i j k * ∑ u, S.innerDistribution Y u * D.Q u k = 0 := by
  by_cases hkm : k.val ≤ m
  · have hk1 : 1 ≤ k.val := by
      rcases Nat.eq_zero_or_pos k.val with h | h
      · exact absurd (Fin.ext h) hk
      · exact h
    rw [hY k (by simp [strengthSet, hk1, hkm]), mul_zero]
  · have : D.krein i j k = 0 := by
      by_contra h
      have := (hK.range i j k h).2.2
      omega
    rw [this, zero_mul]

omit [∀ k, DecidableEq (C k)] in
/-- If `q_{i,j}^{(k)} (aQ)_k = 0` for all `k ≠ 0`, then `(aQ)_{i+j} = 0`
(Krein conditions, top term). -/
theorem transform_top_eq_zero (hK : D.KreinConditions) (Y : Finset X) (i j k : Fin (n + 1))
    (hk : k.val = i.val + j.val) (hk0 : k ≠ 0)
    (h : ∀ l, l ≠ 0 → D.krein i j l * ∑ u, S.innerDistribution Y u * D.Q u l = 0) :
    ∑ u, S.innerDistribution Y u * D.Q u k = 0 :=
  (mul_eq_zero.mp (h k hk0)).resolve_left (hK.top i j k hk)

/-- **Original Theorem 5.18, first part.** In a Q-polynomial scheme, a nonempty
subset `Y` is a `2e`-design if and only if `G_eᵀ G_e = |Y| I`. -/
theorem isDesign_two_mul_iff (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (e : ℕ) :
    S.IsDesign D.toSpectralData Y (strengthSet (2 * e)) ↔ F.GramOrth Y e := by
  have hK := QPolynomial.kreinConditions D pres
  constructor
  · intro hY
    refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩
    · exact (F.charMat_mul_eq_zero_iff Y hne hij).mp
        (krein_mul_transform_eq_zero hK Y hY i j (by omega))
    · exact (F.charMat_mul_self_eq_iff Y hne i).mp
        (krein_mul_transform_eq_zero hK Y hY i i (by omega))
  · rintro ⟨hoff, hdiag⟩ k hk
    simp only [strengthSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hk0 : k ≠ 0 := fun h => by simp [h] at hk
    -- write `k = i + j` with `i, j ≤ e`
    set a := min k.val e with ha
    have hae : a ≤ e := min_le_right _ _
    have hak : a ≤ k.val := min_le_left _ _
    have hb : k.val - a ≤ e := by omega
    let i : Fin (n + 1) := ⟨a, by omega⟩
    let j : Fin (n + 1) := ⟨k.val - a, by omega⟩
    have hsum : k.val = i.val + j.val := by simp only [i, j]; omega
    by_cases hij : i = j
    · have hii := hdiag i hae
      have h := (F.charMat_mul_self_eq_iff Y hne i).mpr hii
      refine transform_top_eq_zero hK Y i i k ?_ hk0 h
      rw [hsum, ← hij]
    · exact transform_top_eq_zero hK Y i j k hsum hk0
        ((F.charMat_mul_eq_zero_iff Y hne hij).mpr (hoff i j hae hb hij))

/-- **Original Theorem 5.18, second part.** In a Q-polynomial scheme, a `2e`-design
`Y` (with `e + 1 ≤ n`) is a `(2e+1)`-design if and only if `G_eᵀ H_{e+1} = 0`. -/
theorem isDesign_two_mul_add_one_iff (pres : D.QPolynomial) (Y : Finset X)
    (hne : Y.Nonempty) (e : ℕ) (he : e + 1 ≤ n)
    (hY : S.IsDesign D.toSpectralData Y (strengthSet (2 * e))) :
    S.IsDesign D.toSpectralData Y (strengthSet (2 * e + 1)) ↔
      ∀ i : Fin (n + 1), i.val ≤ e →
        (F.charMat Y i)ᵀ * F.charMat Y ⟨e + 1, by omega⟩ = 0 := by
  have hK := QPolynomial.kreinConditions D pres
  constructor
  · intro hY' i hi
    have hij : i ≠ ⟨e + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    exact (F.charMat_mul_eq_zero_iff Y hne hij).mp
      (krein_mul_transform_eq_zero hK Y hY' _ _ (by simp; omega))
  · intro h k hk
    simp only [strengthSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    by_cases hk2 : k.val ≤ 2 * e
    · exact hY k (by simp [strengthSet, hk.1, hk2])
    · have hk0 : k ≠ 0 := fun h => by simp [h] at hk
      let i : Fin (n + 1) := ⟨e, by omega⟩
      have hij : i ≠ ⟨e + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp [i] at this
      exact transform_top_eq_zero hK Y i ⟨e + 1, by omega⟩ k (by simp [i]; omega) hk0
        ((F.charMat_mul_eq_zero_iff Y hne hij).mpr (h i le_rfl))

/-- **Original Theorem 5.18.** Let `e < n` be the largest integer with
`G_eᵀ G_e = |Y| I`. Then `Y` is a `2e`-design but not a `(2e+2)`-design, and it is a
`(2e+1)`-design exactly when `G_eᵀ H_{e+1} = 0`: the maximum strength is `2e + 1`
or `2e` accordingly. -/
theorem maxStrength (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty) (e : ℕ)
    (he : e + 1 ≤ n) (hG : F.GramOrth Y e) (hG' : ¬ F.GramOrth Y (e + 1)) :
    S.IsDesign D.toSpectralData Y (strengthSet (2 * e)) ∧
      ¬ S.IsDesign D.toSpectralData Y (strengthSet (2 * e + 2)) ∧
      (S.IsDesign D.toSpectralData Y (strengthSet (2 * e + 1)) ↔
        ∀ i : Fin (n + 1), i.val ≤ e →
          (F.charMat Y i)ᵀ * F.charMat Y ⟨e + 1, by omega⟩ = 0) := by
  have h2e := (F.isDesign_two_mul_iff pres Y hne e).mpr hG
  refine ⟨h2e, fun h => hG' ?_, F.isDesign_two_mul_add_one_iff pres Y hne e he h2e⟩
  exact (F.isDesign_two_mul_iff pres Y hne (e + 1)).mp (by simpa [mul_add] using h)

end SpectralFrame
end CanonicalSpectralData
end
end Delsarte.AssociationScheme
