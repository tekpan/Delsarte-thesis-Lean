module
public import Delsarte.Perfect.Qary

@[expose] public section

/-!
# Theorem 6.6: the classification of perfect additive codes

A perfect additive code of order `e` with `2 ≤ e` and `2e + 2 ≤ n` has the parameters of a
Golay code: `(n, q, e) = (23, 2, 3)` or `(11, 3, 2)`.

Lenstra's theorem makes the alphabet size a prime power `q = p^m`. Three cases remain.

* `q = 2`: proved in full (`binary_perfect`).
* `q ≥ 3` and `e ≥ p`: proved in full (`qary_perfect_of_le`); no such code exists.
* `q ≥ 3` and `e < p`: this is the part of the arithmetic of Tietäväinen and van Lint that is
  not formalized here. It is stated as the hypothesis `SmallOrderClassification`, a purely
  arithmetic statement about Lloyd's polynomial and the sphere size.

The two Golay codes are perfect (`binaryGolay_isPerfect`, `ternaryGolay_isPerfect`).
-/

open Finset

namespace Delsarte.Perfect

open Delsarte.Hamming

/-- **Lloyd's condition.** The Lloyd polynomial of length `n`, alphabet size `q` and order `e`
has `e` distinct zeros among `1, …, n`, and the sphere of radius `e` has `p^r` points. Every
perfect additive code over an alphabet of size `q = p^m` satisfies it. -/
def LloydCondition (p q e n : ℕ) : Prop :=
  (∃ W : Finset ℕ, W.card = e ∧ (∀ w ∈ W, 1 ≤ w ∧ w ≤ n) ∧ ∀ w ∈ W, lloydNum n q e w = 0) ∧
    ∃ r, ∑ j ∈ range (e + 1), n.choose j * (q - 1) ^ j = p ^ r

/-- The arithmetic statement for small orders `e < p` (Tietäväinen, van Lint): Lloyd's
condition with `q = p^m ≥ 3`, `2 ≤ e < p` and `2e + 2 ≤ n` forces the parameters of the
ternary Golay code. This is assumed, not proved, in `perfect_classification`. -/
def SmallOrderClassification : Prop :=
  ∀ p m e n : ℕ, p.Prime → 3 ≤ p ^ m → 2 ≤ e → e < p → 2 * e + 2 ≤ n →
    LloydCondition p (p ^ m) e n → n = 11 ∧ p ^ m = 3 ∧ e = 2

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup F] [Fintype F]
  [DecidableEq F] [Nontrivial F]

/-- Every perfect additive code satisfies Lloyd's condition. -/
theorem lloydCondition_of_perfect (B : InnerProduct F) (Y : AddSubgroup (ι → F))
    [DecidablePred (· ∈ Y)] {p m e : ℕ} (hp : p.Prime) (hF : Fintype.card F = p ^ m)
    (hP : IsPerfect (Y : Set (ι → F)) e) (hen : e ≤ Fintype.card ι) :
    LloydCondition p (p ^ m) e (Fintype.card ι) := by
  refine ⟨⟨dualWeights B Y, card_dualWeights B Y hP hen, fun w hw =>
    ⟨one_le_of_mem_dualWeights hw, le_of_mem_dualWeights hw⟩, fun w hw => ?_⟩, ?_⟩
  · obtain ⟨x', hx', h0, rfl⟩ := mem_dualWeights.mp hw
    rw [← hF]
    exact lloydNum_dual_weight B Y hP hx' h0
  · have hsph := card_mul_sphere Y hP
    rw [hF, ← pow_mul] at hsph
    obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left _ hsph)
    exact ⟨r, hr⟩

/-- **Theorem 6.6 (Tietäväinen, van Lint; Delsarte).** A perfect additive code of order `e`
with `2 ≤ e` and `2e + 2 ≤ n` has the parameters of the binary or the ternary Golay code.
The case `q ≥ 3`, `e < p` uses the hypothesis `SmallOrderClassification`; the cases `q = 2`
and `e ≥ p` are proved outright. -/
theorem perfect_classification (hSmall : SmallOrderClassification) (B : InnerProduct F)
    (Y : AddSubgroup (ι → F)) [DecidablePred (· ∈ Y)] {e : ℕ}
    (hP : IsPerfect (Y : Set (ι → F)) e) (he : 2 ≤ e) (hn : 2 * e + 2 ≤ Fintype.card ι) :
    (Fintype.card ι = 23 ∧ Fintype.card F = 2 ∧ e = 3) ∨
      (Fintype.card ι = 11 ∧ Fintype.card F = 3 ∧ e = 2) := by
  obtain ⟨p, hp, -, m, hF⟩ := prime_power_of_perfect hP (by omega) (by omega)
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rcases Nat.lt_or_ge (Fintype.card F) 3 with h3 | h3
  · have hF2 : Fintype.card F = 2 := by omega
    obtain ⟨he3, hn23⟩ := binary_perfect B Y hF2 hP he hn
    exact Or.inl ⟨hn23, hF2, he3⟩
  · rw [hF] at h3
    rcases Nat.lt_or_ge e p with hep | hpe
    · obtain ⟨h11, hq, he2⟩ := hSmall p m e _ hp h3 he hep hn
        (lloydCondition_of_perfect B Y hp hF hP (by omega))
      exact Or.inr ⟨h11, hF.trans hq, he2⟩
    · exact (qary_perfect_of_le B Y hp hF h3 hP he hpe hn).elim

end Delsarte.Perfect
