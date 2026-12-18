module
public import Delsarte.Farkas
public import Delsarte.AssociationScheme.Subsets

@[expose] public section

/-!
# Strong duality for Delsarte's linear programs (original Theorem 3.4(i))

For a matrix `A` with `A_u(0) = 1` for every `u` and `A_0(k) ≥ 0`, and a set `M ∋ 0`,
the problem `(A, M)` maximizes `g = Σ b_u` over programs `b`. Its dual `(A, M)'`
minimizes `γ = Σ_k β_k A_0(k)` over `β ≥ 0` with `β_0 = 1` and `Σ_k β_k A_u(k) ≤ 0` for
`u ∈ M`, `u ≠ 0`. When the programs are bounded, both problems have extremal
programs and the extremal values agree.

A maximal program exists by compactness. For the dual, Farkas' lemma reduces the
existence of a dual program of value at most `g*` to an inequality for every `y ≥ 0`
on the rows `M \ {0}` and the objective. If the objective coordinate of `y` is
positive, `y` rescales to a primal program. If it vanishes, `y` is a recession
direction, which cannot increase `g` beyond its maximum.
-/

namespace Delsarte.LinearProgramming
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] [Zero I]

/-- A program of the dual problem `(A, M)'`. -/
structure IsDualProgram (A : Matrix I I ℝ) (M : Finset I) (β : I → ℝ) : Prop where
  /-- The normalized zeroth coefficient. -/
  atZero : β 0 = 1
  /-- Every coefficient is nonnegative. -/
  nonnegative : ∀ k, 0 ≤ β k
  /-- The inequalities (3.12) on `M \ {0}`. -/
  inequality : ∀ u ∈ M, u ≠ 0 → dualValue A β u ≤ 0

/-- Weak duality for programs of `(A, M)` and `(A, M)'`: `g ≤ γ`. -/
theorem IsProgram.sum_le_dualValue {A : Matrix I I ℝ} {M : Finset I} {b β : I → ℝ}
    (hA0 : ∀ u, A u 0 = 1) (hb : IsProgram A M b) (hβ : IsDualProgram A M β) :
    ∑ u, b u ≤ dualValue A β 0 := by
  refine weak_duality A b β hA0 hb.atZero hβ.atZero hβ.nonnegative hb.transformed
    fun u hu => ?_
  by_cases huM : u ∈ M
  · exact mul_nonpos_of_nonneg_of_nonpos (hb.nonnegative u) (hβ.inequality u huM hu)
  · rw [hb.supported u huM, zero_mul]

/-- The programs of `(A, M)` form a closed set. -/
theorem isClosed_programs (A : Matrix I I ℝ) (M : Finset I) :
    IsClosed {b : I → ℝ | IsProgram A M b} := by
  have h : {b : I → ℝ | IsProgram A M b} = {b | b 0 = 1} ∩ (⋂ i, {b | 0 ≤ b i}) ∩
      (⋂ i, {b | i ∉ M → b i = 0}) ∩ ⋂ k, {b | 0 ≤ transform A b k} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨⟨h.atZero, h.nonnegative⟩, h.supported⟩, h.transformed⟩,
      fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  have htc : ∀ k, Continuous fun b : I → ℝ => transform A b k := fun k => by
    unfold transform
    fun_prop
  rw [h]
  refine ((IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const)
    (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))).inter
    (isClosed_iInter fun i => ?_)).inter
    (isClosed_iInter fun k => isClosed_le continuous_const (htc k))
  by_cases hi : i ∈ M
  · simp [hi]
  · simpa [hi] using isClosed_eq (continuous_apply i) continuous_const

/-- **Original Theorem 3.4(i), primal part.** If `(1, 0, …, 0)` is a program and the
programs are bounded, `(A, M)` has a maximal program. -/
theorem exists_maximal_program (A : Matrix I I ℝ) (M : Finset I) (h0M : (0 : I) ∈ M)
    (hA0k : ∀ k, 0 ≤ A 0 k)
    (hbdd : ∃ C, ∀ b, IsProgram A M b → ∀ u, b u ≤ C) :
    ∃ b, IsProgram A M b ∧ ∀ b', IsProgram A M b' → ∑ u, b' u ≤ ∑ u, b u := by
  obtain ⟨C, hC⟩ := hbdd
  have he : IsProgram A M (Pi.single 0 1) := by
    refine ⟨by simp, fun i => ?_, fun i hi => ?_, fun k => ?_⟩
    · by_cases h : i = 0
      · subst h; simp
      · simp [h]
    · have : i ≠ 0 := fun h => hi (h ▸ h0M)
      simp [this]
    · simp only [transform, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
        mem_univ, ↓reduceIte]
      exact hA0k k
  have hcomp : IsCompact {b : I → ℝ | IsProgram A M b} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_programs A M) ?_
    refine (Metric.isBounded_Icc (0 : I → ℝ) (fun _ => C)).subset fun b hb => ?_
    exact ⟨fun i => hb.nonnegative i, fun i => hC b hb i⟩
  obtain ⟨b, hb, hmax⟩ := hcomp.exists_isMaxOn ⟨_, he⟩
    (by fun_prop : Continuous fun b : I → ℝ => ∑ u, b u).continuousOn
  exact ⟨b, hb, fun b' hb' => by simpa using hmax hb'⟩

/-- **Original Theorem 3.4(i).** If `A_u(0) = 1`, `A_0(k) ≥ 0`, `0 ∈ M`, and the
programs of `(A, M)` are bounded, then `(A, M)` has a maximal program, `(A, M)'` has a
minimal program, and the extremal values are equal. -/
theorem strong_duality (A : Matrix I I ℝ) (M : Finset I) (h0M : (0 : I) ∈ M)
    (hA0 : ∀ u, A u 0 = 1) (hA0k : ∀ k, 0 ≤ A 0 k)
    (hbdd : ∃ C, ∀ b, IsProgram A M b → ∀ u, b u ≤ C) :
    ∃ b β, IsProgram A M b ∧ IsDualProgram A M β ∧ ∑ u, b u = dualValue A β 0 ∧
      (∀ b', IsProgram A M b' → ∑ u, b' u ≤ ∑ u, b u) ∧
      (∀ β', IsDualProgram A M β' → dualValue A β 0 ≤ dualValue A β' 0) := by
  classical
  obtain ⟨b, hb, hmax⟩ := exists_maximal_program A M h0M hA0k hbdd
  set g := ∑ u, b u with hg
  -- rows: `M \ {0}` and the objective
  let R := {u : I // u ∈ M ∧ u ≠ 0}
  let J := Option R
  let K := {k : I // k ≠ 0} ⊕ J
  let row : J → I := fun j => match j with
    | none => 0
    | some u => u.1
  let v : K → J → ℝ := fun c => match c with
    | Sum.inl k => fun j => A (row j) k.1
    | Sum.inr j' => fun j => if j = j' then 1 else 0
  let t : J → ℝ := fun j => match j with
    | none => g - 1
    | some _ => -1
  have hfar := Farkas.farkas v t (by
    intro y hy
    have hy0 : ∀ j, 0 ≤ y j := fun j => by
      have := hy (Sum.inr j)
      simpa [v] using this
    have hyk : ∀ k : I, k ≠ 0 → 0 ≤ ∑ j, y j * A (row j) k := fun k hk => by
      simpa [v] using hy (Sum.inl ⟨k, hk⟩)
    -- the candidate direction on `I`
    let d : I → ℝ := fun u => if h : u ∈ M ∧ u ≠ 0 then y (some ⟨u, h⟩) else 0
    have hd0 : ∀ u, 0 ≤ d u := fun u => by
      simp only [d]; split_ifs <;> simp [hy0]
    have hdsum : ∑ u, d u = ∑ r : R, y (some r) := by
      rw [← Finset.sum_subset (subset_univ (univ.filter fun u => u ∈ M ∧ u ≠ 0))
        (fun u _ hu => by simp only [mem_filter, mem_univ, true_and] at hu; simp [d, hu])]
      rw [Finset.sum_subtype (univ.filter fun u => u ∈ M ∧ u ≠ 0) (p := fun u => u ∈ M ∧ u ≠ 0)
        (by simp)]
      refine Fintype.sum_congr _ _ fun r => ?_
      simp [d, r.2]
    have hdA : ∀ k, ∑ u, d u * A u k = ∑ r : R, y (some r) * A r.1 k := by
      intro k
      rw [← Finset.sum_subset (subset_univ (univ.filter fun u => u ∈ M ∧ u ≠ 0))
        (fun u _ hu => by simp only [mem_filter, mem_univ, true_and] at hu; simp [d, hu])]
      rw [Finset.sum_subtype (univ.filter fun u => u ∈ M ∧ u ≠ 0) (p := fun u => u ∈ M ∧ u ≠ 0)
        (by simp)]
      refine Fintype.sum_congr _ _ fun r => ?_
      simp [d, r.2]
    have hsplit : ∀ f : J → ℝ, ∑ j, f j = f none + ∑ r : R, f (some r) :=
      fun f => Fintype.sum_option f
    have hgoal : ∑ j, y j * t j = y none * (g - 1) - ∑ r : R, y (some r) := by
      rw [hsplit]
      simp [t, sum_neg_distrib]
      ring
    rw [hgoal]
    rcases (hy0 none).lt_or_eq with hpos | hzero
    · -- rescale `y` to a primal program
      have hd00 : d 0 = 0 := by simp [d]
      let b' : I → ℝ := fun u => (if u = 0 then 1 else 0) + d u / y none
      have htr : ∀ k, transform A b' k = A 0 k + (∑ u, d u * A u k) / y none := by
        intro k
        simp only [transform, b', add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
          sum_ite_eq', mem_univ, ↓reduceIte, sum_div]
        congr 1
        exact sum_congr rfl fun u _ => by ring
      have hb' : IsProgram A M b' := by
        refine ⟨by simp [b', hd00], fun u => ?_, fun u hu => ?_, fun k => ?_⟩
        · have := div_nonneg (hd0 u) hpos.le
          simp only [b']; split_ifs <;> linarith
        · have hu0 : u ≠ 0 := fun h => hu (h ▸ h0M)
          simp [b', hu0, d, hu]
        · rw [htr]
          by_cases hk : k = 0
          · subst hk
            simp only [hA0, mul_one]
            exact add_nonneg zero_le_one (div_nonneg (sum_nonneg fun u _ => hd0 u) hpos.le)
          · have h1 := hyk k hk
            rw [hsplit] at h1
            simp only [row] at h1
            rw [hdA]
            have : A 0 k + (∑ r : R, y (some r) * A r.1 k) / y none =
                (y none * A 0 k + ∑ r : R, y (some r) * A r.1 k) / y none := by
              field_simp
            rw [this]
            exact div_nonneg h1 hpos.le
      have hle := hmax b' hb'
      have hsum : ∑ u, b' u = 1 + (∑ u, d u) / y none := by
        simp only [b', sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, sum_div]
      rw [hsum, hdsum] at hle
      have : (∑ r : R, y (some r)) / y none ≤ g - 1 := by linarith
      rw [div_le_iff₀ hpos] at this
      linarith
    · -- `y` is a recession direction
      have hb2 : IsProgram A M (fun u => b u + d u) := by
        refine ⟨by simp [hb.atZero, d], fun u => add_nonneg (hb.nonnegative u) (hd0 u),
          fun u hu => by simp [hb.supported u hu, d, hu], fun k => ?_⟩
        have htr : transform A (fun u => b u + d u) k =
            transform A b k + ∑ u, d u * A u k := by
          simp only [transform, add_mul, sum_add_distrib]
        rw [htr]
        by_cases hk : k = 0
        · subst hk
          simp only [hA0, mul_one]
          exact add_nonneg (hb.transformed 0) (sum_nonneg fun u _ => hd0 u)
        · have h1 := hyk k hk
          rw [hsplit, ← hzero, zero_mul, zero_add] at h1
          rw [hdA]
          exact add_nonneg (hb.transformed k) h1
      have hle := hmax _ hb2
      rw [sum_add_distrib, hdsum] at hle
      rw [← hzero]
      linarith)
  obtain ⟨c, hc0, hcsum⟩ := hfar
  -- read off the dual program
  let β : I → ℝ := fun k => if h : k = 0 then 1 else c (Sum.inl ⟨k, h⟩)
  have hvj : ∀ j, ∑ c' : K, c c' * v c' j =
      ∑ k : {k : I // k ≠ 0}, c (Sum.inl k) * A (row j) k.1 + c (Sum.inr j) := by
    intro j
    rw [Fintype.sum_sum_type]
    simp [v]
  have hdual : ∀ j, dualValue A β (row j) = 1 + (t j - c (Sum.inr j)) := by
    intro j
    have h := congrFun hcsum j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [hvj] at h
    have hβ0 : β 0 = 1 := by simp [β]
    simp only [dualValue]
    rw [← Finset.add_sum_erase _ _ (mem_univ 0), hβ0, one_mul, hA0]
    have : ∑ x ∈ univ.erase (0 : I), β x * A (row j) x =
        ∑ k : {k : I // k ≠ 0}, c (Sum.inl k) * A (row j) k.1 := by
      rw [Finset.sum_subtype (univ.erase (0 : I)) (p := fun k => k ≠ 0) (by simp)]
      refine Fintype.sum_congr _ _ fun x => ?_
      simp [β, x.2]
    rw [this]
    linarith
  have hβ : IsDualProgram A M β := by
    refine ⟨by simp [β], fun k => ?_, fun u hu hu0 => ?_⟩
    · simp only [β]; split_ifs
      · exact zero_le_one
      · exact hc0 _
    · have := hdual (some ⟨u, hu, hu0⟩)
      simp only [row, t] at this
      rw [this]
      linarith [hc0 (Sum.inr (some ⟨u, hu, hu0⟩))]
  have hval : dualValue A β 0 ≤ g := by
    have := hdual none
    simp only [row, t] at this
    rw [this]
    linarith [hc0 (Sum.inr none)]
  have hweak := hb.sum_le_dualValue hA0 hβ
  refine ⟨b, β, hb, hβ, le_antisymm hweak hval, hmax, fun β' hβ' => ?_⟩
  exact hval.trans (hb.sum_le_dualValue hA0 hβ')

/-- Original Theorem 3.4(ii)-(iii) in value form: a maximal program and a minimal
dual program of a bounded problem have the same value. -/
theorem maximal_eq_minimal (A : Matrix I I ℝ) (M : Finset I) (h0M : (0 : I) ∈ M)
    (hA0 : ∀ u, A u 0 = 1) (hA0k : ∀ k, 0 ≤ A 0 k)
    (hbdd : ∃ C, ∀ b, IsProgram A M b → ∀ u, b u ≤ C)
    {b β : I → ℝ} (hb : IsProgram A M b) (hβ : IsDualProgram A M β)
    (hbmax : ∀ b', IsProgram A M b' → ∑ u, b' u ≤ ∑ u, b u)
    (hβmin : ∀ β', IsDualProgram A M β' → dualValue A β 0 ≤ dualValue A β' 0) :
    ∑ u, b u = dualValue A β 0 := by
  obtain ⟨b₀, β₀, hb₀, hβ₀, heq, -, -⟩ := strong_duality A M h0M hA0 hA0k hbdd
  refine le_antisymm (hb.sum_le_dualValue hA0 hβ) ?_
  calc dualValue A β 0 ≤ dualValue A β₀ 0 := hβmin β₀ hβ₀
    _ = ∑ u, b₀ u := heq.symm
    _ ≤ ∑ u, b u := hbmax b₀ hb₀

end Delsarte.LinearProgramming

namespace Delsarte.AssociationScheme.CanonicalSpectralData
open Finset Delsarte.LinearProgramming

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] [Zero I]
variable {S : AssociationScheme X I} (D : S.CanonicalSpectralData)

/-- Every program of `(Q, M)` is bounded by the valencies (Lemma 3.5). -/
theorem programs_Q_bounded (M : Finset I) :
    ∃ C, ∀ b, IsProgram D.Q M b → ∀ u, b u ≤ C :=
  ⟨∑ i, (S.valency i : ℝ), fun b hb u => (D.program_Q_le_valency b hb.atZero
    hb.transformed u).trans
      (single_le_sum (f := fun i => (S.valency i : ℝ)) (fun i _ => by positivity)
        (mem_univ u))⟩

/-- Every program of `(P, M)` is bounded by the multiplicities (Lemma 3.5). -/
theorem programs_P_bounded (M : Finset I) :
    ∃ C, ∀ b, IsProgram D.P M b → ∀ u, b u ≤ C :=
  ⟨∑ i, D.multiplicity i, fun b hb u => (D.program_P_le_multiplicity b hb.atZero
    hb.transformed u).trans
      (single_le_sum (f := D.multiplicity) (fun i _ => (D.multiplicity_pos i).le)
        (mem_univ u))⟩

/-- Original Theorem 3.4 for `(Q, M)`: both problems have extremal programs with
equal values. -/
theorem strong_duality_Q (M : Finset I) (h0M : (0 : I) ∈ M) :
    ∃ b β, IsProgram D.Q M b ∧ IsDualProgram D.Q M β ∧ ∑ u, b u = dualValue D.Q β 0 ∧
      (∀ b', IsProgram D.Q M b' → ∑ u, b' u ≤ ∑ u, b u) ∧
      (∀ β', IsDualProgram D.Q M β' → dualValue D.Q β 0 ≤ dualValue D.Q β' 0) :=
  strong_duality D.Q M h0M D.Q_zero
    (fun k => by rw [D.Q_principal]; exact (D.multiplicity_pos k).le)
    (D.programs_Q_bounded M)

/-- Original Theorem 3.4 for `(P, M)`: both problems have extremal programs with
equal values. -/
theorem strong_duality_P (M : Finset I) (h0M : (0 : I) ∈ M) :
    ∃ b β, IsProgram D.P M b ∧ IsDualProgram D.P M β ∧ ∑ u, b u = dualValue D.P β 0 ∧
      (∀ b', IsProgram D.P M b' → ∑ u, b' u ≤ ∑ u, b u) ∧
      (∀ β', IsDualProgram D.P M β' → dualValue D.P β 0 ≤ dualValue D.P β' 0) :=
  strong_duality D.P M h0M D.P_zero
    (fun k => by rw [D.P_principal]; exact_mod_cast (S.valency_pos k).le)
    (D.programs_P_bounded M)

end Delsarte.AssociationScheme.CanonicalSpectralData

namespace Delsarte.AssociationScheme
open Finset Delsarte.LinearProgramming

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] [Zero I]
variable (S : AssociationScheme X I)

/-- Original Theorem 3.8 with the optimal bound: an `M`-clique `Y` of a symmetric
scheme has at most `g(Q, M)` points, where `g(Q, M)` is the common extremal value of
the problem and its dual. -/
theorem card_le_optimal (hS : S.IsSymmetric) (Y : Finset X) (M : Finset I)
    (h0M : (0 : I) ∈ M) (hne : Y.Nonempty) (hY : S.IsClique Y M) :
    ∃ b β, IsProgram (S.secondEigenmatrix hS) M b ∧
      IsDualProgram (S.secondEigenmatrix hS) M β ∧
      ∑ u, b u = dualValue (S.secondEigenmatrix hS) β 0 ∧
      (∀ b', IsProgram (S.secondEigenmatrix hS) M b' → ∑ u, b' u ≤ ∑ u, b u) ∧
      (Y.card : ℝ) ≤ ∑ u, b u := by
  obtain ⟨b, β, hb, hβ, heq, hmax, -⟩ :=
    (S.canonicalSpectralData hS).strong_duality_Q M h0M
  obtain ⟨hY1, hY2⟩ := S.innerDistribution_isProgram hS Y M hne hY
  exact ⟨b, β, hb, hβ, heq, hmax, hY2 ▸ hmax _ hY1⟩

end Delsarte.AssociationScheme
