module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

/-!
# Zeros of orthogonal polynomials on a finite set

Let `z_1, …, z_N` be distinct real nodes with positive weights `w_i`, and let `p`
be a polynomial of degree `e < N` orthogonal to every polynomial of lower degree:
`Σ_i w_i p(z_i) q(z_i) = 0` whenever `deg q < e`. Then `p` has `e` distinct real
zeros, all strictly between the smallest and the largest node
(`roots_of_orthogonal`). This is the general fact behind original Theorem 5.3.

The proof avoids local analysis at the roots. Let `R` be the set of zeros of odd
multiplicity in the open interval `(a, b)` spanned by the nodes, and
`q = ∏_{r ∈ R} (z - r)`. Every zero of `F = p q` in `(a, b)` then has even
multiplicity, so `F` has constant sign on `[a, b]` (`eval_mul_eval_nonneg`, by the
intermediate value theorem applied to the root-free factor of `F`). If `|R| < e`,
orthogonality gives `Σ_i w_i F(z_i) = 0`, so `F` vanishes at every node. The
`N - 2` interior nodes are then zeros of even multiplicity, hence of multiplicity at
least `2`, and together with the two end nodes they account for `2N - 2` zeros,
more than `deg F = e + |R| ≤ 2N - 3`.

The zeros `p_1, …, p_e` carry *Christoffel numbers* `w'_k = Σ_i w_i L_k(z_i)`, where
`L_k` is the Lagrange basis polynomial of the zeros (`christoffel`). They give the
Gaussian quadrature `Σ_k w'_k f(p_k) = Σ_i w_i f(z_i)` for `deg f < 2e`
(`quadrature`, original Theorem 5.4); they are the only numbers with this property
(`quadrature_unique`), and they are positive (`christoffel_pos`).
-/

namespace Delsarte.PolynomialTheory
open Polynomial Finset

/-- If every zero of `F` in `(a, b)` has even multiplicity, then `F` has constant
sign on `[a, b]`: `F(x) F(y) ≥ 0` for `x, y ∈ [a, b]`. -/
theorem eval_mul_eval_nonneg (F : ℝ[X]) (a b : ℝ)
    (heven : ∀ r, a < r → r < b → Even (rootMultiplicity r F)) (x y : ℝ)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    0 ≤ F.eval x * F.eval y := by
  classical
  obtain ⟨u, hu, -, hu0⟩ := exists_prod_multiset_X_sub_C_mul F
  by_cases hF : F = 0
  · simp [hF]
  have hu' : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu
    exact hF hu.symm
  have hne : ∀ t, u.eval t ≠ 0 := by
    intro t ht
    have : t ∈ u.roots := (mem_roots hu').mpr ht
    rw [hu0] at this
    simp at this
  -- the root-free factor has constant sign
  have hupos : 0 < u.eval x * u.eval y := by
    by_contra hneg
    push Not at hneg
    have hlt : u.eval x * u.eval y < 0 := lt_of_le_of_ne hneg (mul_ne_zero (hne x) (hne y))
    have h0 : (0 : ℝ) ∈ Set.uIcc (u.eval x) (u.eval y) := by
      rw [Set.mem_uIcc]
      rcases mul_neg_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2.le, h1.le⟩
      · exact Or.inl ⟨h1.le, h2.le⟩
    obtain ⟨c, -, hc⟩ := intermediate_value_uIcc (u.continuousOn) h0
    exact hne c hc
  have hval : ∀ t, F.eval t =
      (∏ r ∈ F.roots.toFinset, (t - r) ^ F.roots.count r) * u.eval t := by
    intro t
    conv_lhs => rw [← hu]
    rw [eval_mul, eval_multiset_prod, Multiset.map_map, Finset.prod_multiset_map_count]
    simp
  have hprod : 0 ≤ (∏ r ∈ F.roots.toFinset, (x - r) ^ F.roots.count r) *
      ∏ r ∈ F.roots.toFinset, (y - r) ^ F.roots.count r := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_nonneg
    intro r _
    rw [← mul_pow]
    by_cases hr : a < r ∧ r < b
    · rw [count_roots]
      exact (heven r hr.1 hr.2).pow_nonneg _
    · apply pow_nonneg
      rcases not_and_or.mp hr with h | h <;> push Not at h
      · exact mul_nonneg (by linarith [hx.1]) (by linarith [hy.1])
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2]) (by linarith [hy.2])
  rw [hval x, hval y]
  calc (0 : ℝ) ≤ ((∏ r ∈ F.roots.toFinset, (x - r) ^ F.roots.count r) *
        ∏ r ∈ F.roots.toFinset, (y - r) ^ F.roots.count r) * (u.eval x * u.eval y) :=
        mul_nonneg hprod hupos.le
    _ = _ := by ring

/-- The multiplicities of a polynomial at finitely many distinct points add up to at
most the number of its roots. -/
theorem sum_rootMultiplicity_le {ι : Type*} [Fintype ι] (z : ι → ℝ)
    (hz : Function.Injective z) (F : ℝ[X]) :
    ∑ i, rootMultiplicity (z i) F ≤ Multiset.card F.roots := by
  classical
  have h1 : ∑ i, rootMultiplicity (z i) F = ∑ x ∈ univ.image z, F.roots.count x := by
    rw [Finset.sum_image fun i _ j _ h => hz h]
    simp [count_roots]
  rw [h1, ← Multiset.toFinset_sum_count_eq]
  calc ∑ x ∈ univ.image z, F.roots.count x
      ≤ ∑ x ∈ univ.image z ∪ F.roots.toFinset, F.roots.count x :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ x ∈ F.roots.toFinset, F.roots.count x := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro x _ hx
        exact Multiset.count_eq_zero.mpr fun h => hx (Multiset.mem_toFinset.mpr h)

/-- **Zeros of orthogonal polynomials.** A polynomial `p` of degree `e < N`,
orthogonal for positive weights on `N` distinct nodes to all polynomials of lower
degree, has `e` distinct real zeros, each strictly between two nodes. -/
theorem roots_of_orthogonal {ι : Type*} [Fintype ι] (z : ι → ℝ)
    (hz : Function.Injective z) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (p : ℝ[X]) (hp : p ≠ 0)
    (e : ℕ) (hdeg : p.natDegree = e) (he : e < Fintype.card ι)
    (horth : ∀ q : ℝ[X], q.natDegree < e → ∑ i, w i * p.eval (z i) * q.eval (z i) = 0) :
    Multiset.card p.roots = e ∧ p.roots.Nodup ∧
      ∀ r ∈ p.roots, (∃ i, z i < r) ∧ ∃ j, r < z j := by
  classical
  -- the extreme nodes
  have hne : (univ.image z).Nonempty := by
    have : 0 < Fintype.card ι := by omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp this
    exact ⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩
  set a := (univ.image z).min' hne with ha
  set b := (univ.image z).max' hne with hb
  have hab : ∀ i, z i ∈ Set.Icc a b := fun i =>
    ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem z (Finset.mem_univ i)),
      Finset.le_max' _ _ (Finset.mem_image_of_mem z (Finset.mem_univ i))⟩
  obtain ⟨ia, -, hia⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  obtain ⟨ib, -, hib⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
  rw [← ha] at hia
  rw [← hb] at hib
  -- zeros of odd multiplicity inside `(a, b)`
  set R := p.roots.toFinset.filter (fun r => a < r ∧ r < b ∧ Odd (rootMultiplicity r p))
    with hR
  have hRsub : R ⊆ p.roots.toFinset := Finset.filter_subset _ _
  have hRle : #R ≤ Multiset.card p.roots :=
    (Finset.card_le_card hRsub).trans (Multiset.toFinset_card_le _)
  have hroots_le : Multiset.card p.roots ≤ e := hdeg ▸ card_roots' p
  have hRe : e ≤ #R := by
    by_contra hlt
    push Not at hlt
    set q : ℝ[X] := ∏ r ∈ R, (X - C r) with hq
    have hqm : q.Monic := monic_prod_of_monic _ _ fun r _ => monic_X_sub_C r
    have hq0 : q ≠ 0 := hqm.ne_zero
    have hqdeg : q.natDegree = #R := by
      rw [hq, natDegree_prod_of_monic _ _ fun r _ => monic_X_sub_C r]
      simp
    set F := p * q with hFdef
    have hF0 : F ≠ 0 := mul_ne_zero hp hq0
    have hFdeg : F.natDegree = e + #R := by rw [hFdef, natDegree_mul hp hq0, hdeg, hqdeg]
    have hqroot : ∀ r, rootMultiplicity r q = if r ∈ R then 1 else 0 := by
      intro r
      rw [← count_roots, hq, roots_prod_X_sub_C]
      split_ifs with h
      · exact Multiset.count_eq_one_of_mem R.nodup h
      · exact Multiset.count_eq_zero.mpr h
    have heven : ∀ r, a < r → r < b → Even (rootMultiplicity r F) := by
      intro r har hrb
      rw [hFdef, rootMultiplicity_mul hF0, hqroot]
      split_ifs with h
      · have := (Finset.mem_filter.mp h).2.2.2
        exact this.add_one
      · rw [add_zero]
        by_cases hr : r ∈ p.roots.toFinset
        · have : ¬ Odd (rootMultiplicity r p) := fun hodd =>
            h (Finset.mem_filter.mpr ⟨hr, har, hrb, hodd⟩)
          exact Nat.not_odd_iff_even.mp this
        · have : rootMultiplicity r p = 0 := by
            rw [← count_roots]
            exact Multiset.count_eq_zero.mpr (by simpa using hr)
          rw [this]
          exact ⟨0, rfl⟩
    -- `F` vanishes at every node
    have hsum : ∑ i, w i * F.eval (z i) = 0 := by
      have := horth q (by rw [hqdeg]; exact hlt)
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by rw [hFdef, eval_mul]; ring
    have hzero : ∀ i, F.eval (z i) = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨j, hj⟩ := hcon
      have hs : ∑ i, w i * (F.eval (z i) * F.eval (z j)) = 0 := by
        have : ∑ i, w i * (F.eval (z i) * F.eval (z j)) =
            (∑ i, w i * F.eval (z i)) * F.eval (z j) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, hsum, zero_mul]
      have hnn : ∀ i ∈ univ, 0 ≤ w i * (F.eval (z i) * F.eval (z j)) := fun i _ =>
        mul_nonneg (hw i).le (eval_mul_eval_nonneg F a b heven _ _ (hab i) (hab j))
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs j (Finset.mem_univ j)
      rcases mul_eq_zero.mp this with h | h
      · exact (hw j).ne' h
      · exact hj (mul_self_eq_zero.mp h)
    have hpos : ∀ i, 1 ≤ rootMultiplicity (z i) F := fun i =>
      (rootMultiplicity_pos hF0).mpr (hzero i)
    have hinner : ∀ i, i ≠ ia → i ≠ ib → 2 ≤ rootMultiplicity (z i) F := by
      intro i hia' hib'
      have h1 : a < z i := lt_of_le_of_ne (hab i).1 fun h => hia' (hz (hia.trans h)).symm
      have h2 : z i < b := lt_of_le_of_ne (hab i).2 fun h => hib' (hz (h.trans hib.symm))
      obtain ⟨m, hm⟩ := heven (z i) h1 h2
      have := hpos i
      omega
    have hab' : ia ≠ ib := by
      intro h
      -- then all nodes coincide, contradicting `e < N` with `e ≥ 1`
      have hall : ∀ i, i = ia := fun i => by
        have h1 := (hab i).1
        have h2 := (hab i).2
        rw [← hia] at h1
        rw [← hib, ← h] at h2
        exact hz (le_antisymm h2 h1)
      have hcard : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun i j => by
        rw [hall i, hall j]
      have : e = 0 := by omega
      omega
    have hlow : 2 * Fintype.card ι ≤ ∑ i, rootMultiplicity (z i) F + 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ia),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab', Finset.mem_univ ib⟩)]
      have hrest : 2 * #((univ.erase ia).erase ib) ≤
          ∑ i ∈ (univ.erase ia).erase ib, rootMultiplicity (z i) F := by
        rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro i hi
        exact hinner i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))
          (Finset.ne_of_mem_erase hi)
      have hcard : #((univ.erase ia).erase ib) = Fintype.card ι - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab', Finset.mem_univ ib⟩),
          Finset.card_erase_of_mem (Finset.mem_univ ia), Finset.card_univ]
        omega
      have h1 := hpos ia
      have h2 := hpos ib
      have hN : 2 ≤ Fintype.card ι := by
        have := Finset.card_le_univ ({ia, ib} : Finset ι)
        rw [Finset.card_pair hab'] at this
        exact this
      omega
    have hup := (sum_rootMultiplicity_le z hz F).trans (card_roots' F)
    omega
  -- conclusion
  have hcard : Multiset.card p.roots = e := le_antisymm hroots_le (hRe.trans hRle)
  have hRall : R = p.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hRsub
      ((Multiset.toFinset_card_le _).trans (hcard ▸ hRe))
  have hnodup : p.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup]
    exact le_antisymm (Multiset.toFinset_card_le _)
      (by rw [hcard, ← hRall]; exact hRe)
  refine ⟨hcard, hnodup, fun r hr => ?_⟩
  have hrR : r ∈ R := by rw [hRall]; simpa using hr
  have h := (Finset.mem_filter.mp hrR).2
  exact ⟨⟨ia, hia ▸ h.1⟩, ⟨ib, hib ▸ h.2.1⟩⟩

/-- The Christoffel numbers of a finite set `P` of zeros, for the nodes `z_i` and
weights `w_i`: `w'_x = Σ_i w_i L_x(z_i)` with `L_x` the Lagrange basis of `P`. -/
noncomputable def christoffel {ι : Type*} [Fintype ι] (z w : ι → ℝ) (P : Finset ℝ) (x : ℝ) : ℝ :=
  ∑ i, w i * (Lagrange.basis P id x).eval (z i)

/-- **Gaussian quadrature** (original Theorem 5.4, existence). If `p` of degree `e` is
orthogonal to all polynomials of lower degree and vanishes on a set `P` of `e`
points, then `Σ_{x ∈ P} w'_x f(x) = Σ_i w_i f(z_i)` for every `f` of degree less than
`2e`. -/
theorem quadrature {ι : Type*} [Fintype ι] (z w : ι → ℝ) (p : ℝ[X]) (hp : p ≠ 0)
    (e : ℕ) (hdeg : p.natDegree = e)
    (horth : ∀ q : ℝ[X], q.natDegree < e → ∑ i, w i * p.eval (z i) * q.eval (z i) = 0)
    (P : Finset ℝ) (hP : #P = e) (hroot : ∀ x ∈ P, p.eval x = 0)
    (f : ℝ[X]) (hf : f.natDegree < 2 * e) :
    ∑ x ∈ P, christoffel z w P x * f.eval x = ∑ i, w i * f.eval (z i) := by
  classical
  have hinj : Set.InjOn (id : ℝ → ℝ) P := Function.injective_id.injOn
  have hlc : (p.leadingCoeff)⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hp)
  set m := p * C (p.leadingCoeff)⁻¹ with hm
  have hmon : m.Monic := monic_mul_leadingCoeff_inv hp
  have hmdeg : m.natDegree = e := by rw [hm, natDegree_mul_C hlc, hdeg]
  have hmorth : ∀ q : ℝ[X], q.natDegree < e → ∑ i, w i * m.eval (z i) * q.eval (z i) = 0 := by
    intro q hq
    have h := horth q hq
    simp only [hm, eval_mul, eval_C]
    calc ∑ i, w i * (p.eval (z i) * (p.leadingCoeff)⁻¹) * q.eval (z i)
        = (p.leadingCoeff)⁻¹ * ∑ i, w i * p.eval (z i) * q.eval (z i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h, mul_zero]
  have hmroot : ∀ x ∈ P, m.eval x = 0 := fun x hx => by simp [hm, hroot x hx]
  have hdiv := modByMonic_add_div f m
  set r := f %ₘ m with hr
  set g := f /ₘ m with hg
  have hrdeg : r.degree < #P := by
    have := degree_modByMonic_lt f hmon
    rwa [degree_eq_natDegree hmon.ne_zero, hmdeg, ← hP] at this
  have hgdeg : g.natDegree < e := by
    rw [hg, natDegree_divByMonic f hmon, hmdeg]
    omega
  have hR : ∑ i, w i * f.eval (z i) = ∑ i, w i * r.eval (z i) := by
    conv_lhs => rw [← hdiv]
    simp only [eval_add, eval_mul, mul_add, Finset.sum_add_distrib]
    have h := hmorth g hgdeg
    rw [show ∑ i, w i * (m.eval (z i) * g.eval (z i)) =
        ∑ i, w i * m.eval (z i) * g.eval (z i) from
      Finset.sum_congr rfl fun i _ => by ring, h, add_zero]
  have hL : ∑ x ∈ P, christoffel z w P x * f.eval x =
      ∑ x ∈ P, christoffel z w P x * r.eval x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    conv_lhs => rw [← hdiv]
    simp [eval_add, eval_mul, hmroot x hx]
  rw [hR, hL]
  have hint := Lagrange.eq_interpolate hinj hrdeg
  simp only [christoffel, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [hint]
  rw [Lagrange.interpolate_apply, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [eval_mul, eval_C, id]
  ring

/-- **Original Theorem 5.4, uniqueness.** Any numbers giving the quadrature formula
for all `f` of degree less than `2e` are the Christoffel numbers. -/
theorem quadrature_unique {ι : Type*} [Fintype ι] (z w : ι → ℝ) (e : ℕ)
    (P : Finset ℝ) (hP : #P = e) (c : ℝ → ℝ)
    (hc : ∀ f : ℝ[X], f.natDegree < 2 * e →
      ∑ x ∈ P, c x * f.eval x = ∑ i, w i * f.eval (z i))
    (y : ℝ) (hy : y ∈ P) : c y = christoffel z w P y := by
  classical
  have hinj : Set.InjOn (id : ℝ → ℝ) P := Function.injective_id.injOn
  have hdeg : (Lagrange.basis P id y).natDegree < 2 * e := by
    rw [Lagrange.natDegree_basis hinj hy, hP]
    have : 0 < e := hP ▸ Finset.card_pos.mpr ⟨y, hy⟩
    omega
  have h := hc _ hdeg
  rw [Finset.sum_eq_single y] at h
  · have h1 := Lagrange.eval_basis_self (v := id) hinj hy
    simp only [id] at h1
    rw [h1, mul_one] at h
    rw [h]
    rfl
  · intro x hx hxy
    have h0 := Lagrange.eval_basis_of_ne (v := id) (Ne.symm hxy) hx
    simp only [id] at h0
    rw [h0, mul_zero]
  · intro h
    exact absurd hy h

/-- **The Christoffel numbers are positive**, when the weights are positive and there
are more nodes than zeros. -/
theorem christoffel_pos {ι : Type*} [Fintype ι] (z : ι → ℝ) (hz : Function.Injective z)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (p : ℝ[X]) (hp : p ≠ 0) (e : ℕ)
    (hdeg : p.natDegree = e) (he : e < Fintype.card ι)
    (horth : ∀ q : ℝ[X], q.natDegree < e → ∑ i, w i * p.eval (z i) * q.eval (z i) = 0)
    (P : Finset ℝ) (hP : #P = e) (hroot : ∀ x ∈ P, p.eval x = 0)
    (y : ℝ) (hy : y ∈ P) : 0 < christoffel z w P y := by
  classical
  have hinj : Set.InjOn (id : ℝ → ℝ) P := Function.injective_id.injOn
  set L := Lagrange.basis P id y with hL
  have hLdeg : L.natDegree = e - 1 := by rw [hL, Lagrange.natDegree_basis hinj hy, hP]
  have he0 : 0 < e := hP ▸ Finset.card_pos.mpr ⟨y, hy⟩
  have hq := quadrature z w p hp e hdeg horth P hP hroot (L ^ 2) (by
    refine (natDegree_pow_le).trans_lt ?_
    rw [hLdeg]
    omega)
  rw [Finset.sum_eq_single y] at hq
  · have h1 := Lagrange.eval_basis_self (v := id) hinj hy
    simp only [id] at h1
    rw [eval_pow, h1, one_pow, mul_one] at hq
    rw [hq]
    have hL0 : L ≠ 0 := Lagrange.basis_ne_zero hinj hy
    have hex : ∃ i, L.eval (z i) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hL0 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero L hz hcon
        (by rw [hLdeg]; omega))
    obtain ⟨i, hi⟩ := hex
    apply Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (by rw [eval_pow]; positivity))
    exact ⟨i, Finset.mem_univ i, mul_pos (hw i) (by rw [eval_pow]; positivity)⟩
  · intro x hx hxy
    have h0 := Lagrange.eval_basis_of_ne (v := id) (Ne.symm hxy) hx
    simp only [id] at h0
    rw [eval_pow, h0]
    ring
  · intro h
    exact absurd hy h

/-- Regrouping a sum over nodes by the values of the nodes: if `β_i ≠ 0` only when
`z_i ∈ P`, then `Σ_{x ∈ P} (Σ_{z_i = x} β_i) g(x) = Σ_i β_i g(z_i)`. -/
theorem sum_regroup {ι : Type*} [Fintype ι] (z : ι → ℝ) (P : Finset ℝ) (β : ι → ℝ)
    (hβ : ∀ i, β i ≠ 0 → z i ∈ P) (g : ℝ → ℝ) :
    ∑ x ∈ P, (∑ i, if z i = x then β i else 0) * g x = ∑ i, β i * g (z i) := by
  classical
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · by_cases hb : β i = 0
    · rw [hb, zero_mul]
    · exact absurd (hβ i hb) h

/-- **The Christoffel formula** (original (5.9)). Let `p` be as in `quadrature`, and
let `ψ_0, …, ψ_{e-1}` be mutually orthogonal for the weights `w`, with
`deg ψ_j < e` and `σ_j = Σ_i w_i ψ_j(z_i)² ≠ 0`. Then for every zero `x` of `p`,
`w'_x⁻¹ = Σ_j ψ_j(x)² / σ_j`. -/
theorem christoffel_mul_sum {ι : Type*} [Fintype ι] (z w : ι → ℝ) (p : ℝ[X]) (hp : p ≠ 0)
    (e : ℕ) (hdeg : p.natDegree = e)
    (horth : ∀ q : ℝ[X], q.natDegree < e → ∑ i, w i * p.eval (z i) * q.eval (z i) = 0)
    (P : Finset ℝ) (hP : #P = e) (hroot : ∀ x ∈ P, p.eval x = 0)
    (ψ : Fin e → ℝ[X]) (hψdeg : ∀ j, (ψ j).natDegree < e)
    (hψorth : ∀ j l, j ≠ l → ∑ i, w i * (ψ j).eval (z i) * (ψ l).eval (z i) = 0)
    (hσ : ∀ j, ∑ i, w i * (ψ j).eval (z i) ^ 2 ≠ 0) (x : ℝ) (hx : x ∈ P) :
    christoffel z w P x * ∑ j, (ψ j).eval x ^ 2 / ∑ i, w i * (ψ j).eval (z i) ^ 2 = 1 := by
  classical
  set σ : Fin e → ℝ := fun j => ∑ i, w i * (ψ j).eval (z i) ^ 2 with hσdef
  have hpair : ∀ j l, ∑ i, w i * (ψ j).eval (z i) * (ψ l).eval (z i) =
      if j = l then σ j else 0 := by
    intro j l
    split_ifs with h
    · subst h
      exact Finset.sum_congr rfl fun i _ => by ring
    · exact hψorth j l h
  -- the `ψ_j` span the polynomials of degree less than `e`
  have hind : LinearIndependent ℝ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc l
    have h := congrArg (fun f : ℝ[X] => ∑ i, w i * f.eval (z i) * (ψ l).eval (z i)) hc
    simp only [eval_finsetSum, eval_smul, smul_eq_mul, eval_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, Finset.mul_sum, Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    have h' : ∀ j, ∑ i, w i * (c j * (ψ j).eval (z i)) * (ψ l).eval (z i) =
        c j * (if j = l then σ j else 0) := fun j => by
      rw [← hpair, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [h', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_right (hσ l)
  have : Module.Finite ℝ (degreeLT ℝ e) := Module.Finite.equiv (degreeLTEquiv ℝ e).symm
  have hspan : Submodule.span ℝ (Set.range ψ) = degreeLT ℝ e := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, mem_degreeLT]
      by_cases h0 : ψ j = 0
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
      · exact (natDegree_lt_iff_degree_lt h0).mp (hψdeg j)
    · rw [finrank_span_eq_card hind, Fintype.card_fin, (degreeLTEquiv ℝ e).finrank_eq,
        Module.finrank_fin_fun]
  -- the Lagrange basis polynomial at `x`
  have hinj : Set.InjOn (id : ℝ → ℝ) P := Function.injective_id.injOn
  set L := Lagrange.basis P id x with hL
  have he : 1 ≤ e := hP ▸ Finset.card_pos.mpr ⟨x, hx⟩
  have hLdeg : L.natDegree < e := by
    rw [hL, Lagrange.natDegree_basis hinj hx, hP]; omega
  have hLmem : L ∈ Submodule.span ℝ (Set.range ψ) := by
    rw [hspan, mem_degreeLT]
    by_cases h0 : L = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    · exact (natDegree_lt_iff_degree_lt h0).mp hLdeg
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hLmem
  -- the kernel polynomial `K(y) = Σ_j ψ_j(x) ψ_j(y) / σ_j`
  set K : ℝ[X] := ∑ j, C ((ψ j).eval x / σ j) * ψ j with hK
  have hKdeg : K.natDegree < e := by
    have := natDegree_sum_le_of_forall_le (s := univ)
      (f := fun j => C ((ψ j).eval x / σ j) * ψ j) (n := e - 1)
      (fun j _ => (natDegree_C_mul_le _ _).trans (by have := hψdeg j; omega))
    rw [hK]
    omega
  -- the reproducing property `Σ_i w_i K(z_i) L(z_i) = L(x) = 1`
  have hLx : L.eval x = 1 := by
    have := Lagrange.eval_basis_self (v := id) hinj hx
    simpa using this
  have hLz : ∀ y, L.eval y = ∑ l, c l * (ψ l).eval y := by
    intro y
    rw [← hc]
    simp [eval_finsetSum]
  have hKz : ∀ y, K.eval y = ∑ j, (ψ j).eval x / σ j * (ψ j).eval y := by
    intro y
    simp [hK, eval_finsetSum]
  have hexp : ∀ i, w i * (K * L).eval (z i) = ∑ j, ∑ l,
      ((ψ j).eval x / σ j * c l) * (w i * (ψ j).eval (z i) * (ψ l).eval (z i)) := by
    intro i
    rw [eval_mul, hKz, hLz, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hrep : ∑ i, w i * (K * L).eval (z i) = 1 := by
    calc ∑ i, w i * (K * L).eval (z i)
        = ∑ i, ∑ j, ∑ l, ((ψ j).eval x / σ j * c l) *
            (w i * (ψ j).eval (z i) * (ψ l).eval (z i)) :=
          Finset.sum_congr rfl fun i _ => hexp i
      _ = ∑ j, ∑ i, ∑ l, ((ψ j).eval x / σ j * c l) *
            (w i * (ψ j).eval (z i) * (ψ l).eval (z i)) := Finset.sum_comm
      _ = ∑ j, ∑ l, ∑ i, ((ψ j).eval x / σ j * c l) *
            (w i * (ψ j).eval (z i) * (ψ l).eval (z i)) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j, ∑ l, ((ψ j).eval x / σ j * c l) * (if j = l then σ j else 0) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
            rw [← Finset.mul_sum, hpair]
      _ = ∑ j, c j * (ψ j).eval x := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hσj : σ j ≠ 0 := hσ j
          field_simp
      _ = 1 := by rw [← hLz, hLx]
  have hquad := quadrature z w p hp e hdeg horth P hP hroot (K * L) (by
    refine natDegree_mul_le.trans_lt ?_
    omega)
  rw [hrep, Finset.sum_eq_single x] at hquad
  · rw [eval_mul, hLx, mul_one] at hquad
    rw [← hquad]
    congr 1
    simp only [hK, eval_finsetSum, eval_mul, eval_C]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro y hy hyx
    have : L.eval y = 0 := by
      have := Lagrange.eval_basis_of_ne (v := id) (Ne.symm hyx) hy
      simpa using this
    rw [eval_mul, this, mul_zero, mul_zero]
  · intro h; exact absurd hx h

end Delsarte.PolynomialTheory
