module
public import Delsarte.Hamming.Spectrum
public import Delsarte.Bounds
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Krawtchouk identities and the linear programming bound for codes

The constructed spectral data of `H(n, q)` turns the general theory of Chapters 2
and 3 into concrete statements about Krawtchouk numbers and codes:

* `P = Q = K` (original Theorem 4.2);
* the valencies and multiplicities `v_k = μ_k = (n choose k) (q - 1)^k`;
* the symmetry `v_i K_j(i) = v_j K_i(j)`, the inversion formula
  `∑_j K_i(j) K_j(k) = q^n δ_{ik}`, and the weighted orthogonality relations
  (consequences of original Theorem 2.3 quoted in Section 4.1);
* the Delsarte inequalities `∑_i a_i K_k(i) ≥ 0` for the distance distribution of
  any code, and the linear programming bound for codes with a given minimum
  distance (original (3.22) specialised to (4.12));
* the numerical example of Section 4.1: a binary code of length 13 and minimum
  distance 5 has at most 64 words.
-/

namespace Delsarte.Hamming
open Finset

section General

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] [Nontrivial F]

/-- The second eigenmatrix of the constructed spectral data is `Q_j(i) = K_j(i)`. -/
@[simp] theorem spectralData_Q (i j : Fin (Fintype.card ι + 1)) :
    (spectralData ι F).Q i j = (krawtchouk (Fintype.card ι) (Fintype.card F) j i : ℝ) := rfl

/-- The primitive idempotents of the constructed spectral data are the `E_j`. -/
@[simp] theorem spectralData_projection (j : Fin (Fintype.card ι + 1)) :
    (spectralData ι F).projection j = idempotent j := rfl

/-- **Original Theorem 4.2.** The first eigenmatrix of `H(n, q)` is also given by the
Krawtchouk numbers: `P_i(j) = K_i(j)`. -/
theorem spectralData_P (i j : Fin (Fintype.card ι + 1)) :
    (spectralData ι F).P j i = (krawtchouk (Fintype.card ι) (Fintype.card F) i j : ℝ) := by
  have h := (spectralData ι F).projection_coefficients_eq (fun j => (spectralData ι F).P j i)
    (fun j => (krawtchouk (Fintype.card ι) (Fintype.card F) i j : ℝ))
    (by rw [(spectralData ι F).P_expansion i, adjacency_eq_sum]; rfl)
  exact congrFun h j

/-- The valency of the distance-`i` relation is `(n choose i) (q - 1)^i`. -/
theorem valency_eq (i : Fin (Fintype.card ι + 1)) :
    (scheme (ι := ι) (F := F)).valency i =
      (Fintype.card ι).choose i * (Fintype.card F - 1) ^ (i : ℕ) := by
  have h := (spectralData ι F).P_principal i
  rw [spectralData_P, Fin.val_zero, krawtchouk_zero_right] at h
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have : (((scheme (ι := ι) (F := F)).valency i : ℕ) : ℝ) =
      (((Fintype.card ι).choose i * (Fintype.card F - 1) ^ (i : ℕ) : ℕ) : ℝ) := by
    rw [← h]
    push_cast [Nat.cast_sub hq]
    ring
  exact_mod_cast this

/-- The multiplicity of `E_j` is `(n choose j) (q - 1)^j`. -/
theorem multiplicity_eq (j : Fin (Fintype.card ι + 1)) :
    (spectralData ι F).multiplicity j =
      (((Fintype.card ι).choose j * (Fintype.card F - 1) ^ (j : ℕ) : ℕ) : ℝ) := by
  rw [← (spectralData ι F).Q_principal, spectralData_Q, Fin.val_zero, krawtchouk_zero_right]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  push_cast [Nat.cast_sub hq]
  ring

omit [DecidableEq F] [Nontrivial F] in
/-- `|H(n, q)| = q^n` as a real number. -/
theorem card_points_real :
    (Fintype.card (ι → F) : ℝ) = (Fintype.card F : ℝ) ^ Fintype.card ι := by
  rw [Fintype.card_fun]
  push_cast
  rfl

/-- The inversion formula `∑_j K_i(j) K_j(k) = q^n δ_{ik}` (from `PQ = |X| I`). -/
theorem sum_krawtchouk_mul_krawtchouk (i k : Fin (Fintype.card ι + 1)) :
    ∑ j : Fin (Fintype.card ι + 1),
        (krawtchouk (Fintype.card ι) (Fintype.card F) j i : ℝ) *
          (krawtchouk (Fintype.card ι) (Fintype.card F) k j : ℝ) =
      if i = k then (Fintype.card F : ℝ) ^ Fintype.card ι else 0 := by
  have h := congrFun (congrFun (spectralData ι F).P_mul_Q i) k
  simp only [Matrix.mul_apply, spectralData_P, spectralData_Q, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, card_points_real] at h
  exact h

/-- The symmetry `v_i K_j(i) = v_j K_i(j)` (from original (2.25)). -/
theorem valency_mul_krawtchouk (i j : Fin (Fintype.card ι + 1)) :
    (((Fintype.card ι).choose i * (Fintype.card F - 1) ^ (i : ℕ) : ℕ) : ℝ) *
        (krawtchouk (Fintype.card ι) (Fintype.card F) j i : ℝ) =
      (((Fintype.card ι).choose j * (Fintype.card F - 1) ^ (j : ℕ) : ℕ) : ℝ) *
        (krawtchouk (Fintype.card ι) (Fintype.card F) i j : ℝ) := by
  have h := (spectralData ι F).multiplicity_mul_P i j
  rw [multiplicity_eq, spectralData_P, spectralData_Q, valency_eq] at h
  exact h.symm

/-- The weighted orthogonality of the Krawtchouk numbers (original Theorem 2.3 for
`H(n, q)`): `∑_i v_i K_r(i) K_s(i) = q^n v_s δ_{rs}`. -/
theorem sum_valency_krawtchouk_mul (r s : Fin (Fintype.card ι + 1)) :
    ∑ i : Fin (Fintype.card ι + 1),
        (((Fintype.card ι).choose i * (Fintype.card F - 1) ^ (i : ℕ) : ℕ) : ℝ) *
          (krawtchouk (Fintype.card ι) (Fintype.card F) r i : ℝ) *
          (krawtchouk (Fintype.card ι) (Fintype.card F) s i : ℝ) =
      if r = s then (Fintype.card F : ℝ) ^ Fintype.card ι *
        (((Fintype.card ι).choose s * (Fintype.card F - 1) ^ (s : ℕ) : ℕ) : ℝ) else 0 := by
  have h := congrFun (congrFun (spectralData ι F).orthogonality_Q r) s
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, spectralData_Q,
    Matrix.smul_apply, smul_eq_mul, valency_eq, multiplicity_eq, card_points_real] at h
  calc _ = ∑ j : Fin (Fintype.card ι + 1),
        (krawtchouk (Fintype.card ι) (Fintype.card F) r j : ℝ) *
          (((Fintype.card ι).choose j * (Fintype.card F - 1) ^ (j : ℕ) : ℕ) : ℝ) *
          (krawtchouk (Fintype.card ι) (Fintype.card F) s j : ℝ) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [h]
      split_ifs with hrs
      · rw [hrs]
      · rfl

/-! ### Codes -/

/-- A code has minimum distance at least `d` when distinct codewords are at
distance at least `d`. -/
def MinDistGE (C : Finset (ι → F)) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

/-- The distance distribution `a_i = |{(x, y) ∈ C² : d(x, y) = i}| / |C|` is the
inner distribution of `C` in `H(n, q)`. -/
theorem innerDistribution_apply (C : Finset (ι → F)) (i : Fin (Fintype.card ι + 1)) :
    (scheme (ι := ι) (F := F)).innerDistribution C i =
      (∑ x ∈ C, ∑ y ∈ C, if hammingDist x y = i.val then (1 : ℝ) else 0) / C.card := by
  simp [AssociationScheme.innerDistribution, Delsarte.subsetForm_eq_sum,
    scheme_adjacency_apply]

/-- **The Delsarte inequalities.** The Krawtchouk transform of the distance
distribution of any code is nonnegative. -/
theorem innerDistribution_krawtchouk_nonneg (C : Finset (ι → F))
    (k : Fin (Fintype.card ι + 1)) :
    0 ≤ ∑ i, (scheme (ι := ι) (F := F)).innerDistribution C i *
      (krawtchouk (Fintype.card ι) (Fintype.card F) k i : ℝ) :=
  (scheme (ι := ι) (F := F)).innerDistribution_transform_nonneg
    (spectralData ι F).toSpectralData C k

/-- **The linear programming bound for codes** (original (3.22) with (4.12)), in
dual-certificate form: if `β_0 > 0`, `β_k ≥ 0`, and `∑_k β_k K_k(i) ≤ 0` for every
`i ≥ d`, then every code of minimum distance at least `d` satisfies
`β_0 |C| ≤ ∑_k β_k K_k(0)`. -/
theorem lp_bound (C : Finset (ι → F)) (d : ℕ) (hC : MinDistGE C d)
    (β : Fin (Fintype.card ι + 1) → ℝ) (hβ0 : 0 < β 0) (hβ : ∀ k, 0 ≤ β k)
    (hcert : ∀ i : Fin (Fintype.card ι + 1), 0 < i.val → d ≤ i.val →
      ∑ k, β k * (krawtchouk (Fintype.card ι) (Fintype.card F) k i : ℝ) ≤ 0) :
    β 0 * C.card ≤ ∑ k, β k * (krawtchouk (Fintype.card ι) (Fintype.card F) k 0 : ℝ) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    have h0 := hcert
    clear h0
    -- the objective is the value of the dual program at `0`, a sum of nonnegative terms
    refine Finset.sum_nonneg fun k _ => mul_nonneg (hβ k) ?_
    rw [krawtchouk_zero_right]
    have hq : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
    push_cast
    exact mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  let M : Finset (Fin (Fintype.card ι + 1)) := univ.filter fun i => i = 0 ∨ d ≤ i.val
  have hclique : (scheme (ι := ι) (F := F)).IsClique C M := by
    intro x hx y hy
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, scheme_relation]
    by_cases hxy : x = y
    · left
      subst hxy
      exact Fin.ext (by simp)
    · right
      exact hC x hx y hy hxy
  have h := (scheme (ι := ι) (F := F)).clique_bound (spectralData ι F).toSpectralData C M hne
    hclique (fun k => β k / β 0) (fun i => by simp) (by simp [hβ0.ne'])
    (fun k => div_nonneg (hβ k) hβ0.le) ?_
  · simp only [Delsarte.LinearProgramming.dualValue, spectralData_Q] at h
    have hsum : ∑ k, β k / β 0 * (krawtchouk (Fintype.card ι) (Fintype.card F) k
        ((0 : Fin (Fintype.card ι + 1)) : ℕ) : ℝ) =
        (∑ k, β k * (krawtchouk (Fintype.card ι) (Fintype.card F) k 0 : ℝ)) / β 0 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fin.val_zero]
      ring
    rw [hsum, le_div_iff₀ hβ0] at h
    linarith
  · intro i hi hi0
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
    have hd : d ≤ i.val := hi.resolve_left hi0
    simp only [Delsarte.LinearProgramming.dualValue, spectralData_Q]
    have := hcert i hpos hd
    have hs : ∑ k, β k / β 0 * (krawtchouk (Fintype.card ι) (Fintype.card F) k i : ℝ) =
        (∑ k, β k * (krawtchouk (Fintype.card ι) (Fintype.card F) k i : ℝ)) / β 0 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hs]
    exact div_nonpos_of_nonpos_of_nonneg this hβ0.le

end General

/-! ### The example of original Section 4.1: `n = 13`, `q = 2`, `δ = 5` -/

section Example

/-- Ten times the optimal dual certificate of the LP problem for binary codes of
length 13 and minimum distance 5. -/
def cert13 : List ℤ := [10, 6, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 2, 6]

theorem cert13_nonneg (k : ℕ) : 0 ≤ cert13.getD k 0 := by
  rcases lt_or_ge k 14 with hk | hk
  · interval_cases k <;> decide
  · rw [List.getD_eq_default _ _ (by simpa [cert13] using hk)]

/-- The certificate satisfies every inequality `∑_k β_k K_k(i) ≤ 0` with `5 ≤ i ≤ 13`. -/
theorem cert13_feasible : ∀ i < 14, 5 ≤ i →
    ∑ k ∈ range 14, cert13.getD k 0 * krawtchouk 13 2 k i ≤ 0 := by
  decide +kernel

/-- The value of the certificate is `10 · 64`. -/
theorem cert13_value : ∑ k ∈ range 14, cert13.getD k 0 * krawtchouk 13 2 k 0 = 640 := by
  decide +kernel

/-- **The example of original Section 4.1.** A binary code of length 13 and minimum
distance at least 5 has at most 64 codewords. (The bound is attained.) -/
theorem card_le_64 (C : Finset (Fin 13 → Fin 2)) (hC : MinDistGE C 5) : C.card ≤ 64 := by
  have hsum (i : ℕ) : ∑ k : Fin (Fintype.card (Fin 13) + 1), (cert13.getD k.val 0 : ℝ) *
      (krawtchouk (Fintype.card (Fin 13)) (Fintype.card (Fin 2)) k i : ℝ) =
      ((∑ k ∈ range 14, cert13.getD k 0 * krawtchouk 13 2 k i : ℤ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (cert13.getD k 0 : ℝ) *
      (krawtchouk (Fintype.card (Fin 13)) (Fintype.card (Fin 2)) k i : ℝ))]
    simp only [Fintype.card_fin]
    push_cast
    rfl
  have h := lp_bound C 5 hC (fun k => (cert13.getD k.val 0 : ℝ))
    (by simp [cert13]) (fun k => by exact_mod_cast cert13_nonneg k.val) ?_
  · rw [hsum, cert13_value] at h
    simp only [Fin.val_zero] at h
    have h10 : (cert13.getD 0 0 : ℝ) = 10 := by simp [cert13]
    rw [h10] at h
    have : (C.card : ℝ) ≤ 64 := by push_cast at h; linarith
    exact_mod_cast this
  · intro i hi h5
    rw [hsum]
    have hi14 : i.val < 14 := by simpa using i.isLt
    exact_mod_cast cert13_feasible i.val hi14 h5

end Example

end Delsarte.Hamming
