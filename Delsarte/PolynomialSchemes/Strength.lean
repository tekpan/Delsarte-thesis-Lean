module
public import Delsarte.PolynomialSchemes.Designs
public import Delsarte.PolynomialSchemes.QPolynomial
public import Delsarte.PolynomialSchemes.SumPolynomials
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

The same matrices give the second half of original Theorem 5.21: if `Y` has degree
`s` and attains the absolute bound `|Y| = μ_0 + ⋯ + μ_s`, then `G_sᵀ G_s = |Y| I`,
so `Y` is a tight `2s`-design (`isDesign_of_absolute_eq`).

Two more results of Section 5.3 follow from the same tools: the leading components of
the annihilator polynomial of a `t`-design of degree `s` are `α_0 = ⋯ = α_{t-s} = 1`
(original Theorem 5.23(i), `annihilator_coeff_eq_one`), and a design with `t ≥ s - 1`
is regular (original Theorem 5.24, `design_regular`).

Finally, the zeros of the Wilson polynomial and their Christoffel numbers
(`Delsarte.PolynomialSchemes.SumPolynomials`) determine the inner distribution of a
tight design (original Theorem 5.22, `tight_distribution`).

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

/-- **Original Theorem 5.20, identity (5.44).** For a nonempty subset `Y` of degree
`s`, the expansion `α(z) = Σ_k α_k Φ_k(z)` of its annihilator polynomial, normalized
by `α(0) = |Y|`, satisfies `G_s Γ G_sᵀ = Σ_{k ≤ s} α_k H_k H_kᵀ = |Y| I`. -/
theorem sum_charMat_mul_transpose (pres : D.QPolynomial) (Y : Finset X)
    (hne : Y.Nonempty) :
    ∃ α : Fin (n + 1) → ℝ, ∑ k ∈ ball (n := n) (S.degree Y),
      α k • (F.charMat Y k * (F.charMat Y k)ᵀ) = (Y.card : ℝ) • (1 : Matrix Y Y ℝ) := by
  obtain ⟨c, g, hg0, hsum⟩ := D.exists_idempotent_comb pres Y
  refine ⟨fun k => c k * (Y.card / g), ?_⟩
  have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  calc ∑ k ∈ ball (n := n) (S.degree Y),
        (c k * (Y.card / g)) • (F.charMat Y k * (F.charMat Y k)ᵀ)
      = (Y.card / g) • ∑ k ∈ ball (n := n) (S.degree Y),
          (c k * Fintype.card X) • (D.projection k).submatrix (Subtype.val : Y → X)
            Subtype.val := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [F.charMat_mul_transpose_eq]
        ext y y'
        simp only [Matrix.smul_apply, restrict, Matrix.submatrix_apply, smul_eq_mul]
        ring
    _ = (Y.card : ℝ) • (1 : Matrix Y Y ℝ) := by
        rw [hsum, smul_smul, div_mul_cancel₀ _ hg0]

/-- **Original Theorem 5.21, second half.** If a subset `Y` of degree `s` attains the
absolute bound `|Y| = μ_0 + ⋯ + μ_s`, then `G_sᵀ G_s = |Y| I`.

By (5.44), `G_s Γ G_sᵀ = |Y| I` (`sum_charMat_mul_transpose`). Since `G_s` is square,
also `Γ G_sᵀ G_s = |Y| I`; taking traces of the diagonal blocks forces `Γ = I`. -/
theorem gramOrth_of_absolute_eq (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (heq : (Y.card : ℝ) = ∑ k ∈ ball (n := n) (S.degree Y), D.multiplicity k) :
    F.GramOrth Y (S.degree Y) := by
  classical
  obtain ⟨c, hsum⟩ := F.sum_charMat_mul_transpose pres Y hne
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = Y.card := ⟨_, rfl⟩
  rw [← hgdef] at hsum
  have hg0 : g ≠ 0 := by rw [hgdef]; exact_mod_cast hne.card_ne_zero
  set s := S.degree Y
  let K := {k // k ∈ ball (n := n) s}
  let G : Matrix Y (Σ k : K, C k.1) ℝ := fun y p => F.charMat Y p.1.1 y p.2
  let B : Matrix (Σ k : K, C k.1) Y ℝ := fun p y => c p.1.1 * F.charMat Y p.1.1 y p.2
  have hGB : G * B = g • (1 : Matrix Y Y ℝ) := by
    rw [← hsum]
    ext y y'
    rw [Matrix.mul_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul, G, B]
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (ball (n := n) s)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hcard : Fintype.card Y = Fintype.card (Σ k : K, C k.1) := by
    rw [Fintype.card_sigma]
    have : ((Fintype.card Y : ℕ) : ℝ) = ((∑ k : K, Fintype.card (C k.1) : ℕ) : ℝ) := by
      push_cast
      rw [Fintype.card_coe, heq, ← Finset.sum_coe_sort (ball (n := n) s)]
      exact Finset.sum_congr rfl fun k _ => (F.card_col k.1).symm
    exact_mod_cast this
  have hBG : B * G = g • (1 : Matrix (Σ k : K, C k.1) (Σ k : K, C k.1) ℝ) := by
    have h1 : G * (g⁻¹ • B) = 1 := by
      rw [Matrix.mul_smul, hGB, smul_smul, inv_mul_cancel₀ hg0, one_smul]
    have h2 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard).mp h1
    rw [Matrix.smul_mul] at h2
    calc B * G = g • (g⁻¹ • (B * G)) := by rw [smul_smul, mul_inv_cancel₀ hg0, one_smul]
      _ = g • 1 := by rw [h2]
  have hentry : ∀ (k l : K) (a : C k.1) (b : C l.1),
      c k.1 * ((F.charMat Y k.1)ᵀ * F.charMat Y l.1) a b =
        (g • (1 : Matrix (Σ k : K, C k.1) (Σ k : K, C k.1) ℝ)) ⟨k, a⟩ ⟨l, b⟩ := by
    intro k l a b
    rw [← hBG, Matrix.mul_apply, Matrix.mul_apply]
    simp only [B, G, Matrix.transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hck : ∀ k : K, c k.1 * Y.card = g := by
    intro k
    have htr := F.trace_charMat Y k.1
    have hs : c k.1 * ((F.charMat Y k.1)ᵀ * F.charMat Y k.1).trace =
        g * D.multiplicity k.1 := by
      rw [Matrix.trace, Finset.mul_sum]
      simp only [Matrix.diag]
      rw [Finset.sum_congr rfl fun a _ => hentry k k a a, ← F.card_col k.1]
      simp [mul_comm]
    rw [htr] at hs
    apply mul_right_cancel₀ (D.multiplicity_pos k.1).ne'
    linear_combination hs
  have hc : ∀ k : K, c k.1 ≠ 0 := fun k h0 => by
    have := hck k
    rw [h0, zero_mul] at this
    exact hg0 this.symm
  have hmem : ∀ i : Fin (n + 1), i.val ≤ s → i ∈ ball (n := n) s := fun i hi => by
    simp [hi]
  refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩
  · ext a b
    have h := hentry ⟨i, hmem i hi⟩ ⟨j, hmem j hj⟩ a b
    have hne : (⟨⟨i, hmem i hi⟩, a⟩ : Σ k : K, C k.1) ≠ ⟨⟨j, hmem j hj⟩, b⟩ :=
      fun h => hij (congrArg (fun p : Σ k : K, C k.1 => p.1.1) h)
    rw [Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (hc ⟨i, hmem i hi⟩)
  · ext a b
    have h := hentry ⟨i, hmem i hi⟩ ⟨i, hmem i hi⟩ a b
    have hk := hck ⟨i, hmem i hi⟩
    apply mul_left_cancel₀ (hc ⟨i, hmem i hi⟩)
    rw [h]
    by_cases hab : a = b
    · subst hab
      simp [← hk]
    · have hne : (⟨⟨i, hmem i hi⟩, a⟩ : Σ k : K, C k.1) ≠ ⟨⟨i, hmem i hi⟩, b⟩ := by
        simpa using hab
      simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne hab]

/-- **Original Theorem 5.23(i).** Let `Y` be a `t`-design of degree `s` in a
Q-polynomial scheme, and let `α` be the components of its annihilator polynomial, in
the form `Σ_{j ≤ s} α_j H_j H_jᵀ = |Y| I` of (5.44). Then `α_k = 1` for every
`k ≤ t - s`.

For `k + s ≤ t` the Krein conditions give `H_kᵀ H_j = δ_{kj} |Y| I` for all `j ≤ s`
(this is (5.49)); multiplying (5.44) by `H_kᵀ` on the left and `H_k` on the right
leaves `|Y|² I = α_k |Y|² I`. -/
theorem annihilator_coeff_eq_one (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (t : ℕ) (hY : S.IsDesign D.toSpectralData Y (strengthSet t)) (α : Fin (n + 1) → ℝ)
    (hα : ∑ j ∈ ball (n := n) (S.degree Y), α j • (F.charMat Y j * (F.charMat Y j)ᵀ) =
      (Y.card : ℝ) • (1 : Matrix Y Y ℝ))
    (k : Fin (n + 1)) (hk : k.val + S.degree Y ≤ t) : α k = 1 := by
  classical
  have hK := QPolynomial.kreinConditions D pres
  have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  have hμ := D.multiplicity_pos k
  have hoff : ∀ j : Fin (n + 1), j ∈ ball (n := n) (S.degree Y) → j ≠ k →
      (F.charMat Y k)ᵀ * F.charMat Y j = 0 := by
    intro j hj hjk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact (F.charMat_mul_eq_zero_iff Y hne (Ne.symm hjk)).mp
      (krein_mul_transform_eq_zero hK Y hY k j (by omega))
  have hkey : (F.charMat Y k)ᵀ * (∑ j ∈ ball (n := n) (S.degree Y),
      α j • (F.charMat Y j * (F.charMat Y j)ᵀ)) * F.charMat Y k =
      ∑ j ∈ ball (n := n) (S.degree Y), α j • (((F.charMat Y k)ᵀ * F.charMat Y j) *
        ((F.charMat Y j)ᵀ * F.charMat Y k)) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  rw [hα, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at hkey
  have hterm : ∀ j ∈ ball (n := n) (S.degree Y), j ≠ k →
      α j • (((F.charMat Y k)ᵀ * F.charMat Y j) * ((F.charMat Y j)ᵀ * F.charMat Y k)) = 0 := by
    intro j hj hjk
    rw [hoff j hj hjk, Matrix.zero_mul, smul_zero]
  by_cases hkb : k ∈ ball (n := n) (S.degree Y)
  · rw [Finset.sum_eq_single k hterm (fun h => absurd hkb h)] at hkey
    have hkb' := hkb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkb'
    have hdiag : (F.charMat Y k)ᵀ * F.charMat Y k = (Y.card : ℝ) • 1 :=
      (F.charMat_mul_self_eq_iff Y hne k).mp
        (krein_mul_transform_eq_zero hK Y hY k k (by omega))
    rw [hdiag] at hkey
    have hcard : 0 < Fintype.card (C k) := by
      have := F.card_col k
      have : (0 : ℝ) < Fintype.card (C k) := by rw [this]; exact hμ
      exact_mod_cast this
    obtain ⟨c⟩ := Fintype.card_pos_iff.mp hcard
    have h := congrFun (congrFun hkey c) c
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.mul_smul] at h
    have hY2 : (Y.card : ℝ) * Y.card ≠ 0 := mul_ne_zero hYc hYc
    apply mul_right_cancel₀ hY2
    linear_combination -h
  · rw [Finset.sum_eq_zero fun j hj => hterm j hj fun h => hkb (h ▸ hj)] at hkey
    have h := congrArg Matrix.trace hkey
    rw [Matrix.trace_smul, F.trace_charMat, Matrix.trace_zero, smul_eq_mul] at h
    exact absurd h (mul_ne_zero hYc (mul_ne_zero hYc hμ.ne'))

end SpectralFrame

/-- **Original Theorem 5.21 (tight designs), second half.** In a Q-polynomial scheme,
a nonempty subset of degree `s` with `|Y| = μ_0 + ⋯ + μ_s` is a `2s`-design: it attains
the Rao–Wilson bound with `e = s`, so it is a tight design. -/
theorem isDesign_of_absolute_eq (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (heq : (Y.card : ℝ) = ∑ k ∈ ball (n := n) (S.degree Y), D.multiplicity k) :
    S.IsDesign D.toSpectralData Y (strengthSet (2 * S.degree Y)) := by
  obtain ⟨C, _, _, ⟨F⟩⟩ := D.exists_spectralFrame
  exact (F.isDesign_two_mul_iff pres Y hne _).mpr (F.gramOrth_of_absolute_eq pres Y hne heq)
/-- **Original Theorem 5.24.** In a Q-polynomial scheme, a design `Y` of degree `s`
and maximum strength at least `s - 1` is regular: the rows `B(x)`, `x ∈ Y`, of its
distribution matrix all coincide.

The row of `x ∈ Y` is supported on `{0} ∪ M`, where `M` is the set of the `s`
classes occurring in `Y`, and satisfies `Σ_i B(x, i) Φ_k(z_i) = |Y| δ_{0k}` for
`k ≤ s - 1`. The difference `d` of two rows is then orthogonal to every polynomial of
degree at most `s - 1`; testing against `∏_{w ∈ M, w ≠ v} (z - z_w)` gives `d_v = 0`. -/
theorem design_regular (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (hY : S.IsDesign D.toSpectralData Y (strengthSet (S.degree Y - 1)))
    (x x' : X) (hx : x ∈ Y) (hx' : x' ∈ Y) (i : Fin (n + 1)) :
    S.outerDistribution Y x i = S.outerDistribution Y x' i := by
  classical
  set M := degreeSet (S := S) Y with hMdef
  have hs : S.degree Y = #M := rfl
  have hsn : S.degree Y - 1 ≤ n := by
    have := Finset.card_le_univ M
    rw [Fintype.card_fin] at this
    omega
  let d : Fin (n + 1) → ℝ := fun i =>
    S.outerDistribution Y x i - S.outerDistribution Y x' i
  suffices h : ∀ i, d i = 0 from sub_eq_zero.mp (h i)
  -- the support of `d` lies in `M`
  have hsupp : ∀ i, i ∉ M → d i = 0 := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : ∀ z ∈ Y, S.outerDistribution Y z 0 = 1 := by
        intro z hz
        rw [outerDistribution_eq_card]
        have : ({y ∈ Y | S.relation z y = 0} : Finset X) = {z} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h⟩
            exact ((S.diagonal z y).mp h).symm
          · rintro rfl
            exact ⟨hz, S.relation_self _⟩
        simp [this]
      simp [d, h1 x hx, h1 x' hx']
    · have h0 : ∀ z ∈ Y, S.outerDistribution Y z i = 0 := by
        intro z hz
        rw [outerDistribution_eq_card]
        have : ({y ∈ Y | S.relation z y = i} : Finset X) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro y hy hyi
          apply hi
          simp only [M, degreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hi0, innerDistribution_ne_zero_of_mem Y z y hz hy hyi⟩
        simp [this]
      simp [d, h0 x hx, h0 x' hx']
  -- `d` is orthogonal to the columns `Q_k`, `k ≤ s - 1`
  have hQ : ∀ k : Fin (n + 1), k.val ≤ S.degree Y - 1 → ∑ i, d i * D.Q i k = 0 := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp only [d, Finset.sum_sub_distrib, D.Q_zero, mul_one,
        sum_outerDistribution, sub_self]
    · have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr fun h => hk0 (Fin.ext h)
      have hz := (S.transform_zero_iff_outer D.toSpectralData Y hne k).mp
        (hY k (by simp [strengthSet, hk1, hk]))
      have hx0 := hz x
      have hx0' := hz x'
      rw [Matrix.mul_apply] at hx0 hx0'
      simp only [d, sub_mul, Finset.sum_sub_distrib]
      rw [hx0, hx0', sub_self]
  -- hence to every polynomial of degree at most `s - 1`
  have hpoly : ∀ f : ℝ[X], f.natDegree ≤ S.degree Y - 1 →
      ∑ i, d i * f.eval (pres.node i) = 0 := by
    intro f hf
    obtain ⟨b, hb0, rfl⟩ := pres.exists_coeffs _ hsn f hf
    simp only [eval_finsetSum, eval_mul, eval_C, pres.values, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.val ≤ S.degree Y - 1
    · calc ∑ i, d i * (b k * D.Q i k) = b k * ∑ i, d i * D.Q i k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hQ k hk, mul_zero]
    · simp [hb0 k (by omega)]
  intro v
  by_cases hv : v ∈ M
  · set f : ℝ[X] := ∏ w ∈ M.erase v, (Polynomial.X - C (pres.node w)) with hf
    have hfdeg : f.natDegree ≤ S.degree Y - 1 := by
      rw [hf, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.card_erase_of_mem hv, hs]
    have h := hpoly f hfdeg
    rw [Finset.sum_eq_single v] at h
    · have hfv : f.eval (pres.node v) ≠ 0 := by
        simp only [f, eval_prod, eval_sub, eval_X, eval_C]
        rw [Finset.prod_ne_zero_iff]
        intro w hw
        exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (pres.node_injective h).symm
      exact (mul_eq_zero.mp h).resolve_right hfv
    · intro i _ hiv
      by_cases hi : i ∈ M
      · have : f.eval (pres.node i) = 0 := by
          simp only [f, eval_prod, eval_sub, eval_X, eval_C]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hiv, hi⟩) (sub_self _)
        rw [this, mul_zero]
      · rw [hsupp i hi, zero_mul]
    · simp
  · exact hsupp v hv

theorem wilson_eq_sumPoly (pres : D.QPolynomial) (e : ℕ) :
    D.wilson pres e = pres.sumPoly e :=
  rfl

/-- The orthogonality relation of the second eigenmatrix in the form used by the
abstract theory: `Σ_i v_i Q_m(i) Q_l(i) = |X| Q_m(0) δ_{ml}`. -/
theorem orthogonal_Q (m l : Fin (n + 1)) :
    ∑ i, (S.valency i : ℝ) * D.Q i m * D.Q i l =
      if m = l then (Fintype.card X : ℝ) * D.Q 0 m else 0 := by
  rw [D.sum_valency_mul_Q_mul_Q m l, D.Q_principal]

/-- **Original Theorem 5.3** for a Q-polynomial scheme: the Wilson polynomial `Ψ_e`,
`e < n`, has `e` distinct zeros, strictly inside the range of `z_1, …, z_n`. -/
theorem wilson_roots (pres : D.QPolynomial) (e : ℕ) (he : e < n) :
    Multiset.card (D.wilson pres e).roots = e ∧ (D.wilson pres e).roots.Nodup ∧
      ∀ r ∈ (D.wilson pres e).roots,
        (∃ i, i ≠ 0 ∧ pres.node i < r) ∧ ∃ j, j ≠ 0 ∧ r < pres.node j :=
  pres.sumPoly_roots _ _ D.orthogonal_Q (fun i _ => by exact_mod_cast S.valency_pos i) e he

/-- **Original Theorem 5.4** for a Q-polynomial scheme: Gaussian quadrature on the
zeros of the Wilson polynomial, for the weight `z_i v_i`. -/
theorem wilson_quadrature (pres : D.QPolynomial) (e : ℕ) (he : e < n)
    (f : ℝ[X]) (hf : f.natDegree < 2 * e) :
    ∑ x ∈ (D.wilson pres e).roots.toFinset,
      christoffel (fun i : Fin n => pres.node i.succ)
        (fun i => pres.node i.succ * (S.valency i.succ : ℝ))
        (D.wilson pres e).roots.toFinset x * f.eval x =
      ∑ i : Fin n, pres.node i.succ * (S.valency i.succ : ℝ) * f.eval (pres.node i.succ) :=
  (pres.sumPoly_quadrature _ _ D.orthogonal_Q
    (fun i _ => by exact_mod_cast S.valency_pos i) e he).1 f hf

/-- **Original Theorem 5.22 (inner distribution of a tight design).** Let `Y` be a
tight design of order `e` (a `2e`-design with `|Y| = μ_0 + ⋯ + μ_e`, `2e < n`) in a
Q-polynomial scheme. Let `w_x` be the Christoffel numbers of the zeros of the Wilson
polynomial `Ψ_e` for the weight `z_i v_i`. Then every zero of `Ψ_e` is a node `z_i`
with `a_i ≠ 0`, and for `i ≠ 0`, `a_i = |X|⁻¹ Ψ_e(0) z_i⁻¹ w_{z_i}` when `Ψ_e(z_i) = 0`,
and `a_i = 0` otherwise. -/
theorem tight_distribution (pres : D.QPolynomial) (Y : Finset X) (hne : Y.Nonempty)
    (e : ℕ) (he : 2 * e < n) (hY : S.IsDesign D.toSpectralData Y (strengthSet (2 * e)))
    (htight : ∑ k ∈ ball (n := n) e, D.multiplicity k = Y.card) :
    (∀ r ∈ (D.wilson pres e).roots,
      ∃ i, i ≠ 0 ∧ S.innerDistribution Y i ≠ 0 ∧ pres.node i = r) ∧
    ∀ i : Fin (n + 1), i ≠ 0 →
      S.innerDistribution Y i =
        if (D.wilson pres e).eval (pres.node i) = 0 then
          (Fintype.card X : ℝ)⁻¹ * (D.wilson pres e).eval 0 * (pres.node i)⁻¹ *
            christoffel (fun i : Fin n => pres.node i.succ)
              (fun i => pres.node i.succ * (S.valency i.succ : ℝ))
              (D.wilson pres e).roots.toFinset (pres.node i)
        else 0 := by
  classical
  set a := S.innerDistribution Y with ha_def
  have hXc : (Fintype.card X : ℝ) ≠ 0 := S.card_ne_zero_real
  have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  obtain ⟨hroot, hdeg, -⟩ := D.tight_of_rao_wilson_eq pres Y hne e he.le hY htight
  have hval : ∀ i, i ≠ 0 → (pres.sumPoly e).eval (pres.node i) = 0 ∨ a i = 0 := by
    intro i hi
    by_cases h : a i = 0
    · exact Or.inr h
    · exact Or.inl (hroot i hi h)
  -- the design conditions in polynomial form
  have hv : ∀ l, ∑ i, (S.valency i : ℝ) * D.Q i l =
      if l = 0 then (Fintype.card X : ℝ) else 0 := by
    intro l
    have h := D.orthogonal_Q 0 l
    simp only [D.Q_zero, mul_one] at h
    rw [h]
    by_cases hl : l = 0 <;> simp [hl, eq_comm]
  have ha : ∀ l, l ≠ 0 → l.val ≤ 2 * e → ∑ i, a i * D.Q i l = 0 := by
    intro l hl0 hl
    exact hY l (by simp [strengthSet, Nat.one_le_iff_ne_zero.mpr fun h => hl0 (Fin.ext h), hl])
  have hd : ∀ l : Fin (n + 1), l.val ≤ 2 * e →
      ∑ i, (a i - Y.card / Fintype.card X * S.valency i) * D.Q i l = 0 := by
    intro l hl
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hv]
    by_cases hl0 : l = 0
    · subst hl0
      simp only [D.Q_zero, mul_one, ite_true]
      rw [ha_def, S.sum_innerDistribution Y hne]
      field_simp
      ring
    · simp only [hl0, ite_false, mul_zero, sub_zero]
      exact ha l hl0 hl
  have hq0 : ∀ f : ℝ[X], f.natDegree < 2 * e →
      ∑ i : Fin n, a i.succ * pres.node i.succ * f.eval (pres.node i.succ) =
        Y.card / Fintype.card X *
          ∑ i : Fin n, pres.node i.succ * (S.valency i.succ : ℝ) * f.eval (pres.node i.succ) := by
    intro f hf
    have h := pres.sum_mul_node_mul_eq_zero _ (2 * e) he.le hd f hf
    rw [← sub_eq_zero, ← h, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  set β : Fin n → ℝ := fun i => Fintype.card X / Y.card * (a i.succ * pres.node i.succ)
    with hβdef
  have hβ : ∀ i, β i ≠ 0 → (pres.sumPoly e).eval (pres.node i.succ) = 0 := by
    intro i hi
    rcases hval i.succ (Fin.succ_ne_zero i) with h | h
    · exact h
    · simp [hβdef, h] at hi
  have hq : ∀ f : ℝ[X], f.natDegree < 2 * e →
      ∑ i, β i * f.eval (pres.node i.succ) =
        ∑ i : Fin n, pres.node i.succ * (S.valency i.succ : ℝ) * f.eval (pres.node i.succ) := by
    intro f hf
    have h := hq0 f hf
    calc ∑ i, β i * f.eval (pres.node i.succ)
        = Fintype.card X / Y.card *
            ∑ i : Fin n, a i.succ * pres.node i.succ * f.eval (pres.node i.succ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [hβdef]; ring
      _ = _ := by rw [h]; field_simp
  have hω : ∀ i : Fin (n + 1), i ≠ 0 → 0 < (S.valency i : ℝ) :=
    fun i _ => by exact_mod_cast S.valency_pos i
  have hΨ0 : (D.wilson pres e).eval 0 = Y.card := by
    rw [← pres.node_zero, D.wilson_eval, ← htight]
    exact Finset.sum_congr rfl fun k _ => D.Q_principal k
  refine ⟨fun r hr => ?_, fun i hi => ?_⟩
  · -- the `e` nodes of the classes in `Y` are all the zeros of `Ψ_e`
    obtain ⟨h1, h2, -⟩ := pres.sumPoly_roots _ _ D.orthogonal_Q hω e (by omega)
    set M := degreeSet (S := S) Y
    have hM : #M = e := hdeg
    have hsub : M.image pres.node ⊆ (pres.sumPoly e).roots.toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      simp only [M, degreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Multiset.mem_toFinset, mem_roots (pres.sumPoly_ne_zero e (by omega))]
      exact hroot i hi.1 hi.2
    have hcard : #((pres.sumPoly e).roots.toFinset) ≤ #(M.image pres.node) := by
      rw [Finset.card_image_of_injective _ pres.node_injective, hM,
        Multiset.toFinset_card_of_nodup h2, h1]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have hr' : r ∈ M.image pres.node := by
      rw [heq, Multiset.mem_toFinset]
      exact hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr'
    simp only [M, degreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i, hi.1, hi.2, rfl⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    have h := pres.eq_christoffel _ _ D.orthogonal_Q hω e (by omega) β hβ hq j
    have hz := (pres.node_pos _ (Fin.succ_ne_zero j)).ne'
    rw [hΨ0, wilson_eq_sumPoly]
    split_ifs at h ⊢ with hr
    · rw [← h, hβdef]
      field_simp
    · rw [hβdef] at h
      simp only at h
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' (div_ne_zero hXc hYc)
      · exact (mul_eq_zero.mp h').resolve_right hz

end CanonicalSpectralData
end
end Delsarte.AssociationScheme
