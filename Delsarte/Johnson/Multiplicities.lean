module
public import Delsarte.Johnson.Eberlein
public import Delsarte.Code.Certificates

@[expose] public section

/-!
# Kantor's rank theorem and the multiplicities of `J(n, v)`

Original (4.30)–(4.32) and the rest of Theorem 4.6.
-/

namespace Delsarte.Johnson

open Finset

section Kantor

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Summing `f(ξ) f(η) (|ξ ∩ η| choose t)` over `r`-sets is a sum of squares. -/
theorem sum_mul_choose_inter_eq (f : Finset α → ℝ) (r t : ℕ) :
    ∑ ξ ∈ powersetCard r (univ : Finset α), ∑ η ∈ powersetCard r (univ : Finset α),
      f ξ * f η * ((#(ξ ∩ η)).choose t : ℝ) =
      ∑ τ ∈ powersetCard t (univ : Finset α),
        (∑ ξ ∈ powersetCard r (univ : Finset α), if τ ⊆ ξ then f ξ else 0) ^ 2 := by
  have h1 : ∀ ξ η : Finset α, ((#(ξ ∩ η)).choose t : ℝ) =
      ∑ τ ∈ powersetCard t (univ : Finset α), (if τ ⊆ ξ then 1 else 0) *
        (if τ ⊆ η then 1 else 0) := by
    intro ξ η
    rw [← card_powersetCard]
    rw [sum_congr rfl (fun τ _ => by rw [ite_zero_mul_ite_zero, mul_one]), sum_boole]
    congr 2
    ext τ
    simp [mem_powersetCard, subset_inter_iff, and_comm]
  set P := powersetCard r (univ : Finset α)
  set T := powersetCard t (univ : Finset α)
  calc ∑ ξ ∈ P, ∑ η ∈ P, f ξ * f η * ((#(ξ ∩ η)).choose t : ℝ)
      = ∑ ξ ∈ P, ∑ η ∈ P, ∑ τ ∈ T,
          (if τ ⊆ ξ then f ξ else 0) * (if τ ⊆ η then f η else 0) :=
        sum_congr rfl fun ξ _ => sum_congr rfl fun η _ => by
          rw [h1, mul_sum]
          exact sum_congr rfl fun τ _ => by split_ifs <;> simp
    _ = ∑ ξ ∈ P, ∑ τ ∈ T, ∑ η ∈ P,
          (if τ ⊆ ξ then f ξ else 0) * (if τ ⊆ η then f η else 0) :=
        sum_congr rfl fun ξ _ => sum_comm
    _ = ∑ τ ∈ T, ∑ ξ ∈ P, ∑ η ∈ P,
          (if τ ⊆ ξ then f ξ else 0) * (if τ ⊆ η then f η else 0) := sum_comm
    _ = _ := sum_congr rfl fun τ _ => by rw [sq, sum_mul_sum]

/-- **Kantor's inequality.** For `r ≤ n` and `n + r ≤ v`,
`Σ_{|x| = n} (Σ_{ξ ⊆ x, |ξ| = r} f(ξ))² ≥ (v-2r choose n-r) Σ_{|ξ| = r} f(ξ)²`. -/
theorem sum_sq_inclusion_ge (f : Finset α → ℝ) (n r : ℕ) (hr : r ≤ n)
    (hv : n + r ≤ Fintype.card α) :
    ((Fintype.card α - 2 * r).choose (n - r) : ℝ) *
        ∑ ξ ∈ powersetCard r (univ : Finset α), f ξ ^ 2 ≤
      ∑ x ∈ powersetCard n (univ : Finset α),
        (∑ ξ ∈ powersetCard r (univ : Finset α), if ξ ⊆ x then f ξ else 0) ^ 2 := by
  set v := Fintype.card α
  set P := powersetCard r (univ : Finset α)
  set N := powersetCard n (univ : Finset α)
  have hexp : ∑ x ∈ N, (∑ ξ ∈ P, if ξ ⊆ x then f ξ else 0) ^ 2 =
      ∑ ξ ∈ P, ∑ η ∈ P, f ξ * f η * (#(N.filter (ξ ∪ η ⊆ ·)) : ℝ) := by
    calc ∑ x ∈ N, (∑ ξ ∈ P, if ξ ⊆ x then f ξ else 0) ^ 2
        = ∑ x ∈ N, ∑ ξ ∈ P, ∑ η ∈ P,
            (if ξ ⊆ x then f ξ else 0) * (if η ⊆ x then f η else 0) :=
          sum_congr rfl fun x _ => by rw [sq, sum_mul_sum]
      _ = ∑ ξ ∈ P, ∑ x ∈ N, ∑ η ∈ P,
            (if ξ ⊆ x then f ξ else 0) * (if η ⊆ x then f η else 0) := sum_comm
      _ = ∑ ξ ∈ P, ∑ η ∈ P, ∑ x ∈ N,
            (if ξ ⊆ x then f ξ else 0) * (if η ⊆ x then f η else 0) :=
          sum_congr rfl fun ξ _ => sum_comm
      _ = _ := sum_congr rfl fun ξ _ => sum_congr rfl fun η _ => by
          rw [card_filter, Nat.cast_sum, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          by_cases h1 : ξ ⊆ x <;> by_cases h2 : η ⊆ x <;> simp [h1, h2, union_subset_iff]
  have hcount : ∀ ξ ∈ P, ∀ η ∈ P, (#(N.filter (ξ ∪ η ⊆ ·)) : ℝ) =
        ∑ t ∈ range (v - n + 1), ((v - 2 * r).choose (v - n - t) : ℝ) *
          ((#(ξ ∩ η)).choose t : ℝ) := by
    intro ξ hξ η hη
    rw [mem_powersetCard] at hξ hη
    rw [card_superset_filter _ n (by omega)]
    have := card_union_add_card_inter ξ η
    rw [show v - #(ξ ∪ η) = (v - 2 * r) + #(ξ ∩ η) by omega, add_choose_eq_sum_range]
    push_cast
    rfl
  set F : ℕ → ℝ := fun t => ∑ τ ∈ powersetCard t (univ : Finset α),
    (∑ ξ ∈ P, if τ ⊆ ξ then f ξ else 0) ^ 2 with hF
  have hsum : ∑ x ∈ N, (∑ ξ ∈ P, if ξ ⊆ x then f ξ else 0) ^ 2 =
      ∑ t ∈ range (v - n + 1), ((v - 2 * r).choose (v - n - t) : ℝ) * F t := by
    rw [hexp]
    calc ∑ ξ ∈ P, ∑ η ∈ P, f ξ * f η * (#(N.filter (ξ ∪ η ⊆ ·)) : ℝ)
        = ∑ ξ ∈ P, ∑ η ∈ P, ∑ t ∈ range (v - n + 1),
            ((v - 2 * r).choose (v - n - t) : ℝ) * (f ξ * f η * ((#(ξ ∩ η)).choose t : ℝ)) :=
          sum_congr rfl fun ξ hξ => sum_congr rfl fun η hη => by
            rw [hcount ξ hξ η hη, mul_sum]
            exact sum_congr rfl fun t _ => by ring
      _ = ∑ ξ ∈ P, ∑ t ∈ range (v - n + 1), ∑ η ∈ P,
            ((v - 2 * r).choose (v - n - t) : ℝ) * (f ξ * f η * ((#(ξ ∩ η)).choose t : ℝ)) :=
          sum_congr rfl fun ξ _ => sum_comm
      _ = ∑ t ∈ range (v - n + 1), ∑ ξ ∈ P, ∑ η ∈ P,
            ((v - 2 * r).choose (v - n - t) : ℝ) * (f ξ * f η * ((#(ξ ∩ η)).choose t : ℝ)) :=
          sum_comm
      _ = _ := sum_congr rfl fun t _ => by
          have h := sum_mul_choose_inter_eq f r t
          rw [show powersetCard r (univ : Finset α) = P from rfl] at h
          simp only [hF]
          rw [← h, mul_sum]
          exact sum_congr rfl fun ξ _ => by rw [mul_sum]
  rw [hsum]
  have hr' : r ∈ range (v - n + 1) := mem_range.mpr (by omega)
  refine le_trans ?_ (single_le_sum (f := fun t => ((v - 2 * r).choose (v - n - t) : ℝ) * F t)
    (fun t _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun τ _ => sq_nonneg _)) hr')
  rw [show v - n - r = (v - 2 * r) - (n - r) by omega, Nat.choose_symm (by omega)]
  refine le_of_eq (congrArg _ (sum_congr rfl fun τ hτ => ?_))
  rw [sum_eq_single τ]
  · simp
  · intro ξ hξ hne
    rw [mem_powersetCard] at hξ hτ
    rw [ite_eq_right_iff.mpr]
    intro hsub
    exact absurd (eq_of_subset_of_card_le hsub (by rw [hξ.2, hτ.2])).symm hne
  · intro h; exact absurd hτ h

end Kantor

section Matrices

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- The number of `r`-subsets: `|V_r| = (v choose r)`. -/
theorem card_point (r : ℕ) : Fintype.card (Point α r) = (Fintype.card α).choose r := by
  rw [Fintype.card_subtype, ← card_univ (α := α), ← card_powersetCard]
  congr 1
  ext s
  simp [mem_powersetCard]

/-- Sums over `Point α r` are sums over `powersetCard r univ`. -/
theorem sum_point {M : Type*} [AddCommMonoid M] (r : ℕ) (g : Finset α → M) :
    ∑ ξ : Point α r, g ξ.1 = ∑ ξ ∈ powersetCard r (univ : Finset α), g ξ :=
  (Finset.sum_subtype (powersetCard r (univ : Finset α)) (p := fun z : Finset α => #z = r)
    (F := (inferInstance : Fintype (Point α r))) (fun z => by simp [mem_powersetCard]) g).symm

variable (α n) in
/-- The inclusion matrix `A_r` (4.31): `A_r(x, ξ) = 1` when the `r`-set `ξ` lies in the
`n`-set `x`. -/
noncomputable def inclusion (r : ℕ) : Matrix (Point α n) (Point α r) ℝ :=
  Matrix.of fun x ξ => if ξ.1 ⊆ x.1 then 1 else 0

/-- `C_r = A_r A_rᵀ`. -/
theorem inclusion_mul_transpose (r : ℕ) :
    inclusion α n r * (inclusion α n r).transpose = incl α n r := by
  ext x y
  simp only [inclusion, incl, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    ite_zero_mul_ite_zero, mul_one]
  rw [sum_point r (fun ξ => if ξ ⊆ x.1 ∧ ξ ⊆ y.1 then (1 : ℝ) else 0), sum_boole,
    ← card_powersetCard]
  congr 2
  ext ξ
  simp [mem_powersetCard, subset_inter_iff, and_comm]

/-- **Kantor's theorem.** For `r ≤ n` and `n + r ≤ v`, the inclusion matrix `A_r` has
trivial kernel: its columns are linearly independent. -/
theorem inclusion_mulVec_injective (r : ℕ) (hr : r ≤ n) (hv : n + r ≤ Fintype.card α) :
    Function.Injective (inclusion α n r).mulVec := by
  have hker : ∀ f : Point α r → ℝ, (inclusion α n r).mulVec f = 0 → f = 0 := by
    intro f hf
    set g : Finset α → ℝ := fun s => if h : #s = r then f ⟨s, h⟩ else 0 with hg
    have hgf : ∀ ξ : Point α r, g ξ.1 = f ξ := fun ξ => by simp [hg, ξ.2]
    have hrow : ∀ x : Point α n, (inclusion α n r).mulVec f x =
        ∑ ξ ∈ powersetCard r (univ : Finset α), if ξ ⊆ x.1 then g ξ else 0 := by
      intro x
      rw [← sum_point r (fun ξ => if ξ ⊆ x.1 then g ξ else 0)]
      simp only [Matrix.mulVec, dotProduct, inclusion, Matrix.of_apply, hgf]
      exact sum_congr rfl fun ξ _ => by split_ifs <;> simp
    have hineq := sum_sq_inclusion_ge g n r hr hv
    have hzero : ∑ x ∈ powersetCard n (univ : Finset α),
        (∑ ξ ∈ powersetCard r (univ : Finset α), if ξ ⊆ x then g ξ else 0) ^ 2 = 0 := by
      refine sum_eq_zero fun x hx => ?_
      have hx' : #x = n := (mem_powersetCard.mp hx).2
      have := hrow ⟨x, hx'⟩
      rw [hf] at this
      rw [← this]
      simp
    rw [hzero] at hineq
    have hc : (0 : ℝ) < ((Fintype.card α - 2 * r).choose (n - r) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hsq : ∑ ξ ∈ powersetCard r (univ : Finset α), g ξ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hineq hc) (sum_nonneg fun _ _ => sq_nonneg _)
    rw [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at hsq
    funext ξ
    rw [← hgf]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (hsq ξ.1 (mem_powersetCard.mpr ⟨subset_univ _, ξ.2⟩))
  intro f g hfg
  have h := hker (f - g) (by rw [Matrix.mulVec_sub, hfg, sub_self])
  exact sub_eq_zero.mp h

/-- `rank A_r = (v choose r)` for `r ≤ n` and `n + r ≤ v`. -/
theorem rank_inclusion (r : ℕ) (hr : r ≤ n) (hv : n + r ≤ Fintype.card α) :
    (inclusion α n r).rank = (Fintype.card α).choose r := by
  rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj
    (inclusion_mulVec_injective r hr hv), Module.finrank_fintype_fun_eq_card, card_point]

/-- `rank C_r = (v choose r)` for `r ≤ n` and `n + r ≤ v`. -/
theorem rank_incl (r : ℕ) (hr : r ≤ n) (hv : n + r ≤ Fintype.card α) :
    (incl α n r).rank = (Fintype.card α).choose r := by
  rw [← inclusion_mul_transpose, Matrix.rank_self_mul_transpose, rank_inclusion r hr hv]

/-- The trace of an idempotent real matrix is its rank. -/
theorem trace_eq_rank_of_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M * M = M) : M.trace = M.rank := by
  let f := M.mulVecLin
  have hf : IsIdempotentElem f := by
    change f * f = f
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hM]
  have ht := (LinearMap.IsIdempotentElem.isProj_range f hf).trace
  rw [Matrix.trace_mulVecLin_eq] at ht
  rw [ht, ← Matrix.finrank_range_mulVecLin]

end Matrices

section Spectrum

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
omit [DecidableEq α] in
/-- The eigenvalue `ρ_{r,i}` is nonzero for `i ≤ r ≤ n`. -/
theorem rho_ne_zero (hv : 2 * n ≤ Fintype.card α) (r i : ℕ) (hir : i ≤ r) (hr : r ≤ n) :
    rho n (Fintype.card α) r i ≠ 0 := by
  simp only [rho, hir, ↓reduceIte]
  have h1 := Nat.choose_pos (n := n - i) (k := r - i) (by omega)
  have h2 := Nat.choose_pos (n := Fintype.card α - r - i) (k := n - r) (by omega)
  positivity

variable (hn : 2 * n ≤ Fintype.card α) (D : (scheme α n hn).CanonicalSpectralData)

/-- **Original (4.30)–(4.32).** In the numbering of `exists_numbering`, the multiplicities
satisfy `μ_0 + ⋯ + μ_r = (v choose r)` for every `r ≤ n`. -/
theorem sum_multiplicity_eq (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : ∀ i : Fin (n + 1), ∀ r ≤ n,
      inclEigenvalue hn D r (σ i) = rho n (Fintype.card α) r i)
    (r : ℕ) (hr : r ≤ n) :
    ∑ i : Fin (n + 1), (if (i : ℕ) ≤ r then D.multiplicity (σ i) else 0) =
      ((Fintype.card α).choose r : ℝ) := by
  classical
  set c : Fin (n + 1) → ℝ := fun j => rho n (Fintype.card α) r (σ.symm j) with hc
  set e : Fin (n + 1) → ℝ := fun j => if ((σ.symm j : Fin (n + 1)) : ℕ) ≤ r then 1 else 0
    with he
  set d : Fin (n + 1) → ℝ := fun j =>
    if ((σ.symm j : Fin (n + 1)) : ℕ) ≤ r then (c j)⁻¹ else 0 with hd
  set G : Matrix (Point α n) (Point α n) ℝ := ∑ j, e j • D.projection j with hG
  set M : Matrix (Point α n) (Point α n) ℝ := ∑ j, d j • D.projection j with hM
  have hC : incl α n r = ∑ j, c j • D.projection j := by
    rw [incl_expansion hn D]
    refine sum_congr rfl fun j _ => ?_
    rw [hc]
    simp only
    rw [← hσ (σ.symm j) r hr, Equiv.apply_symm_apply]
  have hGG : G * G = G := by
    rw [hG, sum_smul_projection_mul' hn D]
    refine sum_congr rfl fun j _ => ?_
    rw [he]; simp only; split_ifs <;> simp
  have hGC : G * incl α n r = incl α n r := by
    rw [hG, hC, sum_smul_projection_mul' hn D]
    refine sum_congr rfl fun j _ => ?_
    rw [he, hc]; simp only
    split_ifs with h
    · rw [one_mul]
    · simp [rho, h]
  have hCM : incl α n r * M = G := by
    rw [hM, hC, sum_smul_projection_mul' hn D]
    refine sum_congr rfl fun j _ => ?_
    rw [hd, he, hc]; simp only
    split_ifs with h
    · rw [mul_inv_cancel₀ (rho_ne_zero hn _ _ h hr)]
    · rw [mul_zero]
  have hrank : G.rank = (incl α n r).rank := by
    refine le_antisymm ?_ ?_
    · calc G.rank = (incl α n r * M).rank := by rw [hCM]
        _ ≤ (incl α n r).rank := Matrix.rank_mul_le_left _ _
    · calc (incl α n r).rank = (G * incl α n r).rank := by rw [hGC]
        _ ≤ G.rank := Matrix.rank_mul_le_left _ _
  have htrace := trace_eq_rank_of_idempotent G hGG
  rw [hrank, rank_incl r hr (by omega), hG, Matrix.trace_sum] at htrace
  rw [← htrace, ← Equiv.sum_comp σ (fun j => (e j • D.projection j).trace)]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_smul, he]
  simp only [Equiv.symm_apply_apply, smul_eq_mul]
  split_ifs <;> simp [AssociationScheme.CanonicalSpectralData.multiplicity]

/-- **Original Theorem 4.6.** For `2n ≤ v`, the primitive idempotents of `J(n, v)` can be
numbered, with the principal one first, so that `P_k(i) = E_k(i)`,
`μ_i = (v choose i) - (v choose i-1)` for `i ≥ 1` (4.32), and
`Q_i(k) = μ_i v_k⁻¹ E_k(i)` with `v_k = (n choose k)(v-n choose k)` (4.34). -/
theorem eigenmatrices :
    ∃ σ : Equiv.Perm (Fin (n + 1)), σ 0 = 0 ∧
      (∀ i k : Fin (n + 1), D.P (σ i) k = eberlein n (Fintype.card α) k i) ∧
      (∀ i : Fin (n + 1), 0 < (i : ℕ) →
        D.multiplicity (σ i) =
          ((Fintype.card α).choose i : ℝ) - ((Fintype.card α).choose (i - 1) : ℝ)) ∧
      ∀ i k : Fin (n + 1), D.Q k (σ i) = D.multiplicity (σ i) *
        eberlein n (Fintype.card α) k i /
          ((n.choose k : ℝ) * ((Fintype.card α - n).choose k : ℝ)) := by
  classical
  obtain ⟨σ, h0, hlam, hP⟩ := exists_numbering hn D
  refine ⟨σ, h0, hP, fun i hi => ?_, fun i k => ?_⟩
  · have h1 := sum_multiplicity_eq hn D σ hlam i (by omega)
    have h2 := sum_multiplicity_eq hn D σ hlam (i - 1) (by omega)
    rw [← h1, ← h2, ← sum_sub_distrib, sum_eq_single i]
    · simp only [le_refl, ↓reduceIte, show ¬ (i : ℕ) ≤ i - 1 by omega, sub_zero]
    · intro j _ hj
      have hj' : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      by_cases hji : (j : ℕ) ≤ i - 1
      · simp [hji, show (j : ℕ) ≤ i by omega]
      · simp [hji, show ¬ (j : ℕ) ≤ i by omega]
    · simp
  · have h := D.multiplicity_mul_P k (σ i)
    rw [valency_eq, hP] at h
    have hv : ((n.choose k : ℝ) * ((Fintype.card α - n).choose k : ℝ)) ≠ 0 := by
      have := (scheme α n hn).valency_pos k
      rw [valency_eq] at this
      exact_mod_cast this.ne'
    rw [eq_div_iff hv, h]
    push_cast
    ring

/-- The rational Eberlein expression of the certificate module is the real one. -/
theorem cast_certificates_eberlein (n v k j : ℕ) :
    ((Certificates.eberlein n v k j : ℚ) : ℝ) = eberlein n v k j := by
  simp [Certificates.eberlein, eberlein]

/-- The explicit matrix `johnsonQ` used by the rational certificate for `J(5, 12)` is the
second eigenmatrix of the constructed Johnson scheme, in the numbering of Theorem 4.6. -/
theorem Q_eq_johnsonQ (hα : Fintype.card α = 12) (hn : 2 * 5 ≤ Fintype.card α)
    (D : (scheme α 5 hn).CanonicalSpectralData) :
    ∃ σ : Equiv.Perm (Fin 6), σ 0 = 0 ∧
      ∀ i j : Fin 6, D.Q i (σ j) = (Certificates.johnsonQ i j : ℝ) := by
  obtain ⟨σ, h0, -, hμ, hQ⟩ := eigenmatrices hn D
  refine ⟨σ, h0, fun i j => ?_⟩
  rw [hQ, Certificates.johnsonQ, Certificates.multiplicity]
  push_cast
  rw [cast_certificates_eberlein, hα]
  congr 2
  split_ifs with hj
  · have : j = 0 := Fin.ext hj
    rw [this, h0, D.multiplicity_zero, Rat.cast_one]
  · rw [hμ j (by omega), hα]
    push_cast
    rfl

end Spectrum

end Delsarte.Johnson
