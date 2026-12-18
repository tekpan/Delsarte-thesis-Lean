module
public import Delsarte.Hamming.Krawtchouk
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

/-!
# The binary parity extension of the linear program (original Theorem 4.3)

For `q = 2` and an odd subset `M` of `{0, …, n}`, the linear program `(Q, M)` of the
Hamming scheme `H(n, 2)` and the program `(Q', M')` of `H(n + 1, 2)`, with `M'` the
even subset (4.13), have the same values (`parity_extension`). The thesis leaves the
details out; here both correspondences of programs are proved
(`parityExtend_isProgram`, `parityPuncture_isProgram`).

They rest on four identities for binary Krawtchouk numbers, all read off the
generating polynomial `(1 - z)^i (1 + z)^(n - i)`:

* `krawtchouk_succ_length`, `krawtchouk_succ_length_succ`: appending a coordinate;
* `krawtchouk_reflect`: `K_{n-k}(j) = (-1)^j K_k(j)`;
* `krawtchouk_puncture`:
  `(n + 1 - w) K^n_k(w) + w K^n_k(w - 1) = (n + 1 - k) K^{n+1}_k(w)`.

Programs are vectors indexed by `ℕ` (`IsBinaryProgram`).
-/

namespace Delsarte.Hamming
open Finset Polynomial

/-- The binary Krawtchouk generating polynomial `(1 - z)^i (1 + z)^(n - i)`. -/
noncomputable def binGen (n i : ℕ) : ℤ[X] := (1 - X) ^ i * (1 + X) ^ (n - i)

theorem coeff_binGen (n i k : ℕ) : (binGen n i).coeff k = krawtchouk n 2 k i := by
  have h := coeff_krawtchouk_generating (R := ℤ) n 2 k i
  rw [Int.cast_id] at h
  rw [← h, binGen]
  congr 3
  · simp [sub_eq_add_neg]
  · norm_num

/-- Adding a coordinate equal to `0`: `K^{n+1}_{k+1}(j) = K^n_{k+1}(j) + K^n_k(j)`. -/
theorem krawtchouk_succ_length (n k j : ℕ) (hj : j ≤ n) :
    krawtchouk (n + 1) 2 (k + 1) j = krawtchouk n 2 (k + 1) j + krawtchouk n 2 k j := by
  have h : binGen (n + 1) j = binGen n j + X * binGen n j := by
    rw [binGen, binGen, show n + 1 - j = n - j + 1 by omega, pow_succ]
    ring
  have := congrArg (fun p => p.coeff (k + 1)) h
  simp only [coeff_add, coeff_X_mul, coeff_binGen] at this
  exact this

/-- Adding a coordinate equal to `1`: `K^{n+1}_{k+1}(j+1) = K^n_{k+1}(j) - K^n_k(j)`. -/
theorem krawtchouk_succ_length_succ (n k j : ℕ) (hj : j ≤ n) :
    krawtchouk (n + 1) 2 (k + 1) (j + 1) =
      krawtchouk n 2 (k + 1) j - krawtchouk n 2 k j := by
  have h : binGen (n + 1) (j + 1) = binGen n j - X * binGen n j := by
    rw [binGen, binGen, show n + 1 - (j + 1) = n - j by omega, pow_succ]
    ring
  have := congrArg (fun p => p.coeff (k + 1)) h
  simp only [coeff_sub, coeff_X_mul, coeff_binGen] at this
  exact this

theorem natDegree_binGen_le (n i : ℕ) (hi : i ≤ n) : (binGen n i).natDegree ≤ n := by
  rw [binGen]
  calc ((1 - X : ℤ[X]) ^ i * (1 + X) ^ (n - i)).natDegree
      ≤ ((1 - X : ℤ[X]) ^ i).natDegree + ((1 + X : ℤ[X]) ^ (n - i)).natDegree :=
        natDegree_mul_le
    _ ≤ i * 1 + (n - i) * 1 := by
        gcongr
        · exact natDegree_pow_le_of_le _ (by
            rw [sub_eq_add_neg, ← C_1]; exact (natDegree_add_le _ _).trans (by simp))
        · exact natDegree_pow_le_of_le _ (by
            rw [← C_1]; exact (natDegree_add_le _ _).trans (by simp))
    _ = n := by omega

/-- `K^n_k(j) = 0` for `k > n`. -/
theorem krawtchouk_eq_zero_of_lt (n k j : ℕ) (hj : j ≤ n) (hk : n < k) :
    krawtchouk n 2 k j = 0 := by
  rw [← coeff_binGen]
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_binGen_le n j hj).trans_lt hk)

theorem reflect_pow_of_natDegree_le_one (p : ℤ[X]) (hp : p.natDegree ≤ 1) (m : ℕ) :
    reflect m (p ^ m) = (reflect 1 p) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : (p ^ m).natDegree ≤ m := (natDegree_pow_le_of_le m hp).trans (by simp)
    rw [pow_succ, reflect_mul (F := m) (G := 1) _ _ hm hp, ih, pow_succ]

/-- The binary symmetry `K_{n-k}(j) = (-1)^j K_k(j)`. -/
theorem krawtchouk_reflect (n k j : ℕ) (hk : k ≤ n) (hj : j ≤ n) :
    krawtchouk n 2 (n - k) j = (-1) ^ j * krawtchouk n 2 k j := by
  have h1 : (1 - X : ℤ[X]).natDegree ≤ 1 := by
    rw [sub_eq_add_neg, ← C_1]; exact (natDegree_add_le _ _).trans (by simp)
  have h2 : (1 + X : ℤ[X]).natDegree ≤ 1 := by
    rw [← C_1]; exact (natDegree_add_le _ _).trans (by simp)
  have r1 : reflect 1 (1 - X : ℤ[X]) = -(1 - X) := by
    ext i
    rcases i with _ | _ | i <;> simp [coeff_one, coeff_X]
  have r2 : reflect 1 (1 + X : ℤ[X]) = 1 + X := by
    ext i
    rcases i with _ | _ | i <;> simp [coeff_one, coeff_X]
  have hR : reflect n (binGen n j) = C ((-1) ^ j) * binGen n j := by
    obtain ⟨m, rfl⟩ : ∃ m, n = j + m := ⟨n - j, by omega⟩
    have e1 : ((1 - X : ℤ[X]) ^ j).natDegree ≤ j :=
      (natDegree_pow_le_of_le j h1).trans (by simp)
    have e2 : ((1 + X : ℤ[X]) ^ m).natDegree ≤ m :=
      (natDegree_pow_le_of_le m h2).trans (by simp)
    rw [binGen, show j + m - j = m by omega, reflect_mul _ _ e1 e2,
      reflect_pow_of_natDegree_le_one _ h1, reflect_pow_of_natDegree_le_one _ h2, r1, r2,
      neg_pow]
    simp only [map_pow, map_neg, map_one]
    ring
  have := congrArg (fun p => p.coeff k) hR
  simp only [coeff_reflect, revAt_le hk, coeff_C_mul, coeff_binGen] at this
  exact this

theorem coeff_X_mul_derivative (G : ℤ[X]) (k : ℕ) :
    (X * derivative G).coeff k = k * G.coeff k := by
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

/-- Puncturing a coordinate: for `w ≤ n + 1`,
`(n + 1 - w) K^n_k(w) + w K^n_k(w - 1) = (n + 1 - k) K^{n+1}_k(w)`. -/
theorem krawtchouk_puncture (n k w : ℕ) (hw : w ≤ n + 1) :
    ((n + 1 - w : ℕ) : ℤ) * krawtchouk n 2 k w + w * krawtchouk n 2 k (w - 1) =
      ((n : ℤ) + 1 - k) * krawtchouk (n + 1) 2 k w := by
  have hpoly : C ((n : ℤ) + 1) * binGen (n + 1) w - X * derivative (binGen (n + 1) w) =
      C ((n + 1 - w : ℕ) : ℤ) * binGen n w + C (w : ℤ) * binGen n (w - 1) := by
    rcases w with _ | u
    · simp only [binGen, pow_zero, one_mul, Nat.sub_zero, CharP.cast_eq_zero, map_zero,
        zero_mul, add_zero, derivative_pow, derivative_add, derivative_one, derivative_X]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one, Nat.add_sub_cancel]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, n = u + m := ⟨n - u, by omega⟩
      rcases m with _ | m
      · simp only [binGen, Nat.add_zero, Nat.sub_self, pow_zero, mul_one, Nat.add_sub_cancel,
          CharP.cast_eq_zero, map_zero, zero_mul, zero_add, derivative_pow, derivative_sub,
          derivative_one, derivative_X]
        simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
        ring
      · simp only [binGen]
        rw [show u + (m + 1) + 1 - (u + 1) = m + 1 by omega,
          show u + (m + 1) - (u + 1) = m by omega, show u + 1 - 1 = u by omega,
          show u + (m + 1) - u = m + 1 by omega]
        simp only [derivative_mul, derivative_pow, derivative_sub, derivative_add,
          derivative_one, derivative_X, Nat.add_sub_cancel]
        simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
        ring
  have := congrArg (fun p => p.coeff k) hpoly
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul_derivative, coeff_binGen] at this
  linear_combination -this

/-! ## The parity extension of the linear program -/

/-- A program of the binary Hamming problem `(Q, M)` in `H(n, 2)`, where `Q = K` is the
Krawtchouk matrix. Vectors are indexed by `ℕ`; the entries beyond `n` vanish when
`M ⊆ {0, …, n}`. -/
structure IsBinaryProgram (n : ℕ) (M : Finset ℕ) (b : ℕ → ℝ) : Prop where
  /-- The normalized zeroth entry. -/
  atZero : b 0 = 1
  /-- Every entry is nonnegative. -/
  nonneg : ∀ i, 0 ≤ b i
  /-- Entries outside `M` vanish. -/
  supported : ∀ i, i ∉ M → b i = 0
  /-- The Delsarte inequalities `(bQ)_k ≥ 0`. -/
  transformed : ∀ k ≤ n, 0 ≤ ∑ i ∈ range (n + 1), b i * (krawtchouk n 2 k i : ℝ)

/-- An odd subset of `{0, …, n}`: an even member `i ≥ 1` brings `i - 1`, and an odd
member `i ≤ n - 1` brings `i + 1`. -/
def IsOddSet (n : ℕ) (M : Finset ℕ) : Prop :=
  ∀ i ∈ M, (Even i → 1 ≤ i → i - 1 ∈ M) ∧ (Odd i → i + 1 ≤ n → i + 1 ∈ M)

/-- The even subset `M'` of `{0, …, n + 1}` attached to `M` (original (4.13)). -/
def evenPart (n : ℕ) (M : Finset ℕ) : Finset ℕ :=
  (range (n + 2)).filter fun i => Even i ∧ (i = 0 ∨ i - 1 ∈ M)

/-- Rounding up to the next even number. -/
def roundEven (j : ℕ) : ℕ := j + j % 2

/-- Remark (i): `b'_i = b_{i-1} + b_i` for even `i`, `b'_i = 0` for odd `i`. -/
noncomputable def parityExtend (n : ℕ) (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), if roundEven j = i then b j else 0

theorem sum_parityExtend_mul (n : ℕ) (b f : ℕ → ℝ) :
    ∑ i ∈ range (n + 2), parityExtend n b i * f i =
      ∑ j ∈ range (n + 1), b j * f (roundEven j) := by
  simp only [parityExtend, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_ite_eq]
  have : roundEven j ∈ range (n + 2) := by
    simp only [Finset.mem_range] at hj ⊢
    unfold roundEven
    omega
  simp [this]

/-- The value of a parity extension at an odd-or-even index, in Krawtchouk terms. -/
theorem krawtchouk_roundEven (n k j : ℕ) (hj : j ≤ n) :
    (krawtchouk (n + 1) 2 (k + 1) (roundEven j) : ℝ) =
      krawtchouk n 2 (k + 1) j + (-1) ^ j * krawtchouk n 2 k j := by
  rcases Nat.even_or_odd j with he | ho
  · have h2 : j % 2 = 0 := Nat.even_iff.mp he
    rw [roundEven, h2, add_zero, krawtchouk_succ_length n k j hj, he.neg_one_pow]
    push_cast
    ring
  · have h2 : j % 2 = 1 := Nat.odd_iff.mp ho
    rw [roundEven, h2, krawtchouk_succ_length_succ n k j hj, ho.neg_one_pow]
    push_cast
    ring

/-- **Remark (i) of Theorem 4.3.** -/
theorem parityExtend_isProgram (n : ℕ) (M : Finset ℕ) (hodd : IsOddSet n M) (b : ℕ → ℝ)
    (hb : IsBinaryProgram n M b) :
    IsBinaryProgram (n + 1) (evenPart n M) (parityExtend n b) ∧
      ∑ i ∈ range (n + 2), parityExtend n b i = ∑ i ∈ range (n + 1), b i := by
  have hval := sum_parityExtend_mul n b (fun _ => 1)
  simp only [mul_one] at hval
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hval⟩
  · rw [parityExtend, Finset.sum_eq_single 0]
    · simp [roundEven, hb.atZero]
    · intro j _ hj
      have : roundEven j ≠ 0 := by unfold roundEven; omega
      simp [this]
    · simp
  · intro i
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hb.nonneg]
  · intro i hi
    refine Finset.sum_eq_zero fun j hj => ?_
    split_ifs with he
    · by_contra hne
      have hjM : j ∈ M := by
        by_contra h
        exact hne (hb.supported j h)
      apply hi
      subst he
      simp only [evenPart, Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨by unfold roundEven; omega, Nat.even_iff.mpr (by unfold roundEven; omega), ?_⟩
      rcases Nat.even_or_odd j with hje | hjo
      · have h2 : j % 2 = 0 := Nat.even_iff.mp hje
        rw [roundEven, h2, add_zero]
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · exact Or.inl h0
        · exact Or.inr ((hodd j hjM).1 hje hpos)
      · have h2 : j % 2 = 1 := Nat.odd_iff.mp hjo
        rw [roundEven, h2, Nat.add_sub_cancel]
        exact Or.inr hjM
    · rfl
  · intro k hk
    have hbj : ∀ j ∈ range (n + 1), j ≤ n := fun j hj => by
      simp only [Finset.mem_range] at hj; omega
    rw [sum_parityExtend_mul n b (fun i => (krawtchouk (n + 1) 2 k i : ℝ))]
    rcases k with _ | k
    · simp only [krawtchouk_zero_left, Int.cast_one, mul_one]
      exact Finset.sum_nonneg fun j _ => hb.nonneg j
    · have hsplit : ∑ j ∈ range (n + 1), b j * (krawtchouk (n + 1) 2 (k + 1) (roundEven j) : ℝ) =
          ∑ j ∈ range (n + 1), b j * (krawtchouk n 2 (k + 1) j : ℝ) +
            ∑ j ∈ range (n + 1), b j * (krawtchouk n 2 (n - k) j : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [krawtchouk_roundEven n k j (hbj j hj),
          krawtchouk_reflect n k j (by omega) (hbj j hj)]
        push_cast
        ring
      rw [hsplit]
      refine add_nonneg ?_ (hb.transformed _ (Nat.sub_le n k))
      rcases Nat.lt_or_ge n (k + 1) with hlt | hle
      · refine le_of_eq (Finset.sum_eq_zero fun j hj => ?_).symm
        rw [krawtchouk_eq_zero_of_lt n (k + 1) j (hbj j hj) hlt]
        simp
      · exact hb.transformed _ hle

/-- Remark (ii): `(n + 1) b_i = (n + 1 - i) b'_i + (i + 1) b'_{i+1}` (one of the two
terms vanishes when `b'` lives on even indices). -/
noncomputable def parityPuncture (n : ℕ) (b' : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ≤ n then (((n + 1 - i : ℕ) : ℝ) * b' i + ((i : ℝ) + 1) * b' (i + 1)) / ((n : ℝ) + 1)
  else 0

theorem sum_parityPuncture_mul (n : ℕ) (b' f : ℕ → ℝ) :
    ((n : ℝ) + 1) * ∑ i ∈ range (n + 1), parityPuncture n b' i * f i =
      ∑ w ∈ range (n + 2), b' w * (((n + 1 - w : ℕ) : ℝ) * f w + (w : ℝ) * f (w - 1)) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Finset.mul_sum]
  have h1 : ∀ i ∈ range (n + 1), ((n : ℝ) + 1) * (parityPuncture n b' i * f i) =
      ((n + 1 - i : ℕ) : ℝ) * b' i * f i + ((i : ℝ) + 1) * b' (i + 1) * f (i + 1 - 1) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    simp only [parityPuncture, show i ≤ n by omega, ↓reduceIte, Nat.add_sub_cancel]
    field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have hA : ∑ i ∈ range (n + 1), ((n + 1 - i : ℕ) : ℝ) * b' i * f i =
      ∑ w ∈ range (n + 2), ((n + 1 - w : ℕ) : ℝ) * b' w * f w := by
    rw [Finset.sum_range_succ _ (n + 1)]
    simp
  have hB : ∑ i ∈ range (n + 1), ((i : ℝ) + 1) * b' (i + 1) * f (i + 1 - 1) =
      ∑ w ∈ range (n + 2), (w : ℝ) * b' w * f (w - 1) := by
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp
  rw [hA, hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- **Remark (ii) of Theorem 4.3.** -/
theorem parityPuncture_isProgram (n : ℕ) (M : Finset ℕ) (h0 : 0 ∈ M) (hodd : IsOddSet n M)
    (b' : ℕ → ℝ) (hb : IsBinaryProgram (n + 1) (evenPart n M) b') :
    IsBinaryProgram n M (parityPuncture n b') ∧
      ∑ i ∈ range (n + 1), parityPuncture n b' i = ∑ i ∈ range (n + 2), b' i := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hval := sum_parityPuncture_mul n b' (fun _ => 1)
  have hval' : ∑ i ∈ range (n + 1), parityPuncture n b' i = ∑ i ∈ range (n + 2), b' i := by
    have hterm : ∀ w ∈ range (n + 2), b' w * (((n + 1 - w : ℕ) : ℝ) * 1 + (w : ℝ) * 1) =
        ((n : ℝ) + 1) * b' w := by
      intro w hw
      simp only [Finset.mem_range] at hw
      rw [Nat.cast_sub (show w ≤ n + 1 by omega)]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hval
    simp only [mul_one] at hval
    exact mul_left_cancel₀ hn hval
  have hnotM : ∀ i, i ∉ evenPart n M → b' i = 0 := hb.supported
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hval'⟩
  · have h1 : b' 1 = 0 := hnotM 1 (by simp [evenPart])
    simp only [parityPuncture, Nat.zero_le, ↓reduceIte, Nat.sub_zero, CharP.cast_eq_zero,
      zero_add, one_mul, h1, add_zero, hb.atZero, mul_one]
    push_cast
    exact div_self hn
  · intro i
    unfold parityPuncture
    split_ifs
    · exact div_nonneg (add_nonneg (mul_nonneg (by positivity) (hb.nonneg _))
        (mul_nonneg (by positivity) (hb.nonneg _))) hnpos.le
    · exact le_rfl
  · intro i hi
    unfold parityPuncture
    split_ifs with hin
    · have ha : b' i = 0 := by
        apply hnotM
        intro h
        simp only [evenPart, Finset.mem_filter, Finset.mem_range] at h
        rcases h.2.2 with h' | h'
        · exact hi (h' ▸ h0)
        · have hi1 : 1 ≤ i := by
            rcases Nat.eq_zero_or_pos i with h0' | h0'
            · exact absurd (h0' ▸ h0) hi
            · exact h0'
          have hodd' : Odd (i - 1) := by
            have := Nat.even_iff.mp h.2.1
            exact Nat.odd_iff.mpr (by omega)
          have := (hodd (i - 1) h').2 hodd' (by omega)
          rw [Nat.sub_add_cancel hi1] at this
          exact hi this
      have hb1 : b' (i + 1) = 0 := by
        apply hnotM
        intro h
        simp only [evenPart, Finset.mem_filter, Finset.mem_range, Nat.add_sub_cancel] at h
        rcases h.2.2 with h' | h'
        · omega
        · exact hi h'
      simp [ha, hb1]
    · rfl
  · intro k hk
    have h := sum_parityPuncture_mul n b' (fun i => (krawtchouk n 2 k i : ℝ))
    have hterm : ∀ w ∈ range (n + 2), b' w * (((n + 1 - w : ℕ) : ℝ) *
        (krawtchouk n 2 k w : ℝ) + (w : ℝ) * (krawtchouk n 2 k (w - 1) : ℝ)) =
        ((n : ℝ) + 1 - k) * (b' w * (krawtchouk (n + 1) 2 k w : ℝ)) := by
      intro w hw
      simp only [Finset.mem_range] at hw
      have := krawtchouk_puncture n k w (by omega)
      have hR : ((((n + 1 - w : ℕ) : ℤ) * krawtchouk n 2 k w + w * krawtchouk n 2 k (w - 1) :
          ℤ) : ℝ) = (((n : ℤ) + 1 - k) * krawtchouk (n + 1) 2 k w : ℤ) := by rw [this]
      push_cast at hR
      linear_combination (b' w) * hR
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h
    have hk' : (0 : ℝ) < (n : ℝ) + 1 - k := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hk
      linarith
    have hpos := mul_nonneg hk'.le (hb.transformed k (by omega))
    rw [← h] at hpos
    exact (mul_nonneg_iff_of_pos_left hnpos).mp hpos

/-- **Theorem 4.3.** For an odd subset `M` of `{0, …, n}` containing `0`, the binary
problems `(Q, M)` in `H(n, 2)` and `(Q', M')` in `H(n + 1, 2)` have the same program
values, so `g(Q, M) = g(Q', M')`. -/
theorem parity_extension (n : ℕ) (M : Finset ℕ) (h0 : 0 ∈ M) (hodd : IsOddSet n M) :
    {g : ℝ | ∃ b, IsBinaryProgram n M b ∧ ∑ i ∈ range (n + 1), b i = g} =
      {g : ℝ | ∃ b', IsBinaryProgram (n + 1) (evenPart n M) b' ∧
        ∑ i ∈ range (n + 2), b' i = g} := by
  ext g
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨h1, h2⟩ := parityExtend_isProgram n M hodd b hb
    exact ⟨_, h1, h2⟩
  · rintro ⟨b', hb', rfl⟩
    obtain ⟨h1, h2⟩ := parityPuncture_isProgram n M h0 hodd b' hb'
    exact ⟨_, h1, h2⟩

/-- The thesis example: for `n = 13` and `δ = 5`, `M' = {0, 6, 8, 10, 12, 14}`. -/
theorem evenPart_example : evenPart 13 ({0} ∪ Finset.Icc 5 13) = {0, 6, 8, 10, 12, 14} := by
  decide

end Delsarte.Hamming
