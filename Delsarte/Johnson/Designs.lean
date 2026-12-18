module
public import Delsarte.Johnson.Multiplicities

@[expose] public section

/-!
# Designs in the Johnson scheme (original Theorem 4.7)

A set `Y` of `n`-subsets of a `v`-set is a classical `τ`-design `S_λ(τ, n, v)` when
every `τ`-subset lies in the same number `λ` of members of `Y`. Theorem 4.7 says that
these are exactly the `{1, …, τ}`-designs of `J(n, v)`, with the idempotents numbered
as in Theorem 4.6.

The count `#{y ∈ Y : ξ ⊆ y}` is the `ξ` entry of `A_τᵀ φ_Y`. If `Y` is a design, the
expansion `C_τ = Σ_i ρ_{τ,i} E_i` leaves only the principal term, so
`A_τ A_τᵀ φ_Y = C_τ φ_Y` is constant; Kantor's theorem (`A_τ` is injective) then makes
`A_τᵀ φ_Y` constant. Conversely, if `A_τᵀ φ_Y` is constant then so is `C_τ φ_Y`, which
every non-principal idempotent kills; since `ρ_{τ,k} ≠ 0` for `k ≤ τ`, this forces
`E_k φ_Y = 0` for `1 ≤ k ≤ τ`.
-/

namespace Delsarte.Johnson

open Finset Matrix

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- The `ξ` entry of `A_τᵀ φ_Y` counts the members of `Y` containing `ξ`. -/
theorem inclusion_transpose_mulVec (τ : ℕ) (Y : Finset (Point α n)) (ξ : Point α τ) :
    ((inclusion α n τ).transpose *ᵥ characteristic Y) ξ =
      (#(Y.filter fun y => ξ.1 ⊆ y.1) : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, inclusion, Matrix.of_apply,
    characteristic, ite_zero_mul_ite_zero, mul_one]
  rw [sum_boole]
  congr 2
  ext y
  simp [and_comm]

/-- `A_τ` maps a constant vector `c` to the constant `c (n choose τ)`. -/
theorem inclusion_mulVec_const (τ : ℕ) (c : ℝ) :
    (inclusion α n τ) *ᵥ (fun _ => c) = fun _ => c * (n.choose τ : ℝ) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, inclusion, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]
  rw [sum_point τ (fun ξ => if ξ ⊆ x.1 then c else 0), ← sum_filter, sum_const, nsmul_eq_mul,
    mul_comm]
  have h : #((powersetCard τ (univ : Finset α)).filter (· ⊆ x.1)) = #(powersetCard τ x.1) := by
    congr 1
    ext ξ
    simp [mem_powersetCard, and_comm]
  rw [h, card_powersetCard, x.2]

variable (hn : 2 * n ≤ Fintype.card α) (D : (scheme α n hn).CanonicalSpectralData)

/-- The principal idempotent maps `φ_Y` to the constant `|Y| / |X|`. -/
theorem projection_zero_mulVec (Y : Finset (Point α n)) :
    D.projection 0 *ᵥ characteristic Y =
      fun _ => (Y.card : ℝ) / (Fintype.card (Point α n) : ℝ) := by
  have hX := AssociationScheme.card_ne_zero_real (scheme α n hn)
  have h := D.principal
  funext x
  have hx := congrFun (congrArg (fun M => M *ᵥ characteristic Y) h) x
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hx
  rw [eq_div_iff hX, mul_comm, hx]
  simp [Matrix.mulVec, dotProduct, characteristic]

/-- A non-principal idempotent kills constant vectors. -/
theorem projection_mulVec_const (j : Fin (n + 1)) (hj : j ≠ 0) (c : ℝ) :
    D.projection j *ᵥ (fun _ => c) = 0 := by
  have hX := AssociationScheme.card_ne_zero_real (scheme α n hn)
  have hJ : (fun _ : Point α n => c) =
      c • (D.projection 0 *ᵥ characteristic univ) := by
    rw [projection_zero_mulVec hn D]
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, card_univ]
    field_simp
  rw [hJ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, D.orthogonal j 0 hj, Matrix.zero_mulVec,
    smul_zero]

/-- `E_{σ k} C_τ = ρ_{τ,k} E_{σ k}` in the numbering of Theorem 4.6. -/
theorem projection_mul_incl (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : ∀ i : Fin (n + 1), ∀ r ≤ n,
      inclEigenvalue hn D r (σ i) = rho n (Fintype.card α) r i)
    (τ : ℕ) (hτ : τ ≤ n) (k : Fin (n + 1)) :
    D.projection (σ k) * incl α n τ = rho n (Fintype.card α) τ k • D.projection (σ k) := by
  rw [incl_expansion hn D, Finset.mul_sum, Finset.sum_eq_single (σ k)]
  · rw [Matrix.mul_smul, D.idempotent, hσ k τ hτ]
  · intro j _ hj
    rw [Matrix.mul_smul, D.orthogonal _ _ (Ne.symm hj), smul_zero]
  · simp

/-- **Original Theorem 4.7.** In the numbering of Theorem 4.6, a nonempty `Y` is a
`{1, …, τ}`-design of `J(n, v)` exactly when it is a classical `τ`-design: every
`τ`-subset lies in the same number of members of `Y`. -/
theorem isDesign_iff (σ : Equiv.Perm (Fin (n + 1))) (h0 : σ 0 = 0)
    (hσ : ∀ i : Fin (n + 1), ∀ r ≤ n,
      inclEigenvalue hn D r (σ i) = rho n (Fintype.card α) r i)
    (Y : Finset (Point α n)) (hY : Y.Nonempty) (τ : ℕ) (hτ : τ ≤ n) :
    (scheme α n hn).IsDesign D.toSpectralData Y
        ((univ.filter fun k : Fin (n + 1) => 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ τ).image σ) ↔
      ∃ c : ℝ, ∀ ξ : Point α τ, (#(Y.filter fun y => ξ.1 ⊆ y.1) : ℝ) = c := by
  rw [AssociationScheme.isDesign_iff_projection _ _ _ hY]
  set φ := characteristic Y
  set A := inclusion α n τ
  have hchoose : (n.choose τ : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hτ).ne'
  have hσk : ∀ k : Fin (n + 1), k ≠ 0 → σ k ≠ 0 := fun k hk h =>
    hk (σ.injective (h.trans h0.symm))
  constructor
  · intro hdes
    -- `C_τ φ_Y` is the principal component only
    have hC : incl α n τ *ᵥ φ = fun _ => rho n (Fintype.card α) τ 0 *
        ((Y.card : ℝ) / (Fintype.card (Point α n) : ℝ)) := by
      rw [incl_expansion hn D, Matrix.sum_mulVec, ← Equiv.sum_comp σ, sum_eq_single 0]
      · rw [Matrix.smul_mulVec, hσ 0 τ hτ, h0, projection_zero_mulVec hn D]
        funext x
        simp
      · intro i _ hi
        rw [Matrix.smul_mulVec, hσ i τ hτ]
        by_cases hiτ : (i : ℕ) ≤ τ
        · rw [hdes (σ i) (mem_image_of_mem σ (mem_filter.mpr ⟨mem_univ _, by
            have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
            omega, hiτ⟩)), smul_zero]
        · simp [rho, hiτ]
      · simp
    set c₀ := rho n (Fintype.card α) τ 0 * ((Y.card : ℝ) / (Fintype.card (Point α n) : ℝ))
    refine ⟨c₀ / n.choose τ, fun ξ => ?_⟩
    have hinj := inclusion_mulVec_injective (α := α) (n := n) τ hτ (by omega)
    have heq : A *ᵥ (A.transpose *ᵥ φ) = A *ᵥ (fun _ => c₀ / n.choose τ) := by
      rw [inclusion_mulVec_const, Matrix.mulVec_mulVec, inclusion_mul_transpose, hC]
      funext x
      field_simp
    have := congrFun (hinj heq) ξ
    rw [inclusion_transpose_mulVec] at this
    exact this
  · rintro ⟨c, hc⟩ j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    obtain ⟨hk1, hkτ⟩ := (mem_filter.mp hk).2
    have hconst : A.transpose *ᵥ φ = fun _ => c := by
      funext ξ
      rw [inclusion_transpose_mulVec, hc]
    have hC : incl α n τ *ᵥ φ = fun _ => c * (n.choose τ : ℝ) := by
      rw [← inclusion_mul_transpose, ← Matrix.mulVec_mulVec, hconst, inclusion_mulVec_const]
    have h1 := congrArg (fun w => D.projection (σ k) *ᵥ w) hC
    rw [Matrix.mulVec_mulVec, projection_mul_incl hn D σ hσ τ hτ k, Matrix.smul_mulVec,
      projection_mulVec_const hn D _ (hσk k fun h => by simp [h] at hk1)] at h1
    have hρ := rho_ne_zero hn τ k hkτ hτ
    exact (smul_eq_zero.mp h1).resolve_left hρ

/-- **Original Theorem 4.7**, with the numbering of Theorem 4.6 built in. -/
theorem exists_numbering_isDesign_iff :
    ∃ σ : Equiv.Perm (Fin (n + 1)), σ 0 = 0 ∧
      (∀ i k : Fin (n + 1), D.P (σ i) k = eberlein n (Fintype.card α) k i) ∧
      ∀ (Y : Finset (Point α n)), Y.Nonempty → ∀ τ ≤ n,
        ((scheme α n hn).IsDesign D.toSpectralData Y
            ((univ.filter fun k : Fin (n + 1) => 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ τ).image σ) ↔
          ∃ c : ℝ, ∀ ξ : Point α τ, (#(Y.filter fun y => ξ.1 ⊆ y.1) : ℝ) = c) := by
  obtain ⟨σ, h0, hσ, hP⟩ := exists_numbering hn D
  exact ⟨σ, h0, hP, fun Y hY τ hτ => isDesign_iff hn D σ h0 hσ Y hY τ hτ⟩

end Delsarte.Johnson
