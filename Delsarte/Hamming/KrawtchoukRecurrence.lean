module
public import Delsarte.Hamming.Krawtchouk
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-!
# The three-term recurrence for Krawtchouk numbers

Original (4.11): for `0 ≤ u ≤ n`,

`(k + 1) K_{k+1}(u) = [k + (q - 1)(n - k) - q u] K_k(u) - (q - 1)(n - k + 1) K_{k-1}(u)`.

The thesis deduces it from the orthogonality relations and the classical theory of
orthogonal polynomials. Here it is read off from the generating function
`G(z) = (1 - z)^u (1 + (q - 1) z)^(n - u)`, which satisfies the first-order
differential equation

`(1 - z)(1 + (q - 1) z) G'(z) = [(q - 1)(n - u) - u - (q - 1) n z] G(z)`.

Comparing the coefficients of `z^(k+1)` on both sides gives the recurrence.
-/

namespace Delsarte.Hamming
open Polynomial

/-- `p · (p^m)' = m p' p^m`, valid also for `m = 0`. -/
theorem mul_derivative_pow {R : Type*} [CommRing R] (p : R[X]) (m : ℕ) :
    p * derivative (p ^ m) = C (m : R) * derivative p * p ^ m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_pow_succ]
    push_cast
    ring

/-- The differential equation of the Krawtchouk generating function. -/
theorem krawtchouk_generating_ode (n q u : ℕ) :
    (1 + C (-1 : ℤ) * X) * (1 + C ((q : ℤ) - 1) * X) *
        derivative ((1 + C (-1 : ℤ) * X) ^ u * (1 + C ((q : ℤ) - 1) * X) ^ (n - u)) =
      (C (u : ℤ) * C (-1) * (1 + C ((q : ℤ) - 1) * X) +
          C ((n - u : ℕ) : ℤ) * C ((q : ℤ) - 1) * (1 + C (-1 : ℤ) * X)) *
        ((1 + C (-1 : ℤ) * X) ^ u * (1 + C ((q : ℤ) - 1) * X) ^ (n - u)) := by
  set a : ℤ[X] := 1 + C (-1 : ℤ) * X with ha
  set b : ℤ[X] := 1 + C ((q : ℤ) - 1) * X with hb
  have hda : derivative a = C (-1) := by simp [ha]
  have hdb : derivative b = C ((q : ℤ) - 1) := by simp [hb]
  have h1 := mul_derivative_pow a u
  have h2 := mul_derivative_pow b (n - u)
  rw [hda] at h1
  rw [hdb] at h2
  rw [derivative_mul]
  calc a * b * (derivative (a ^ u) * b ^ (n - u) + a ^ u * derivative (b ^ (n - u)))
      = b * b ^ (n - u) * (a * derivative (a ^ u)) +
          a * a ^ u * (b * derivative (b ^ (n - u))) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- **Original (4.11), the three-term recurrence.** Write `K(j)` for `K_j(u)`. For
`u ≤ n` and every `k`,
`(k+2) K(k+2) = [(k+1) + (q-1)(n-k-1) - q u] K(k+1) - (q-1)(n-k) K(k)`.
This is the thesis's form with `k + 1` in place of `k`. -/
theorem krawtchouk_recurrence (n q u k : ℕ) (hu : u ≤ n) :
    ((k : ℤ) + 2) * krawtchouk n q (k + 2) u =
      ((k : ℤ) + 1 + ((q : ℤ) - 1) * ((n : ℤ) - k - 1) - (q : ℤ) * u) *
          krawtchouk n q (k + 1) u -
        ((q : ℤ) - 1) * ((n : ℤ) - k) * krawtchouk n q k u := by
  set G : ℤ[X] := (1 + C (-1 : ℤ) * X) ^ u * (1 + C ((q : ℤ) - 1) * X) ^ (n - u)
    with hG
  have hcoeff : ∀ j, G.coeff j = krawtchouk n q j u := fun j => by
    rw [hG, coeff_krawtchouk_generating, Int.cast_id]
  have hode := congrArg (fun p => p.coeff (k + 1)) (krawtchouk_generating_ode n q u)
  rw [← hG] at hode
  -- expand the left-hand side
  have hL : (1 + C (-1 : ℤ) * X) * (1 + C ((q : ℤ) - 1) * X) * derivative G =
      derivative G + C ((q : ℤ) - 2) * (derivative G * X) -
        C ((q : ℤ) - 1) * (derivative G * X ^ 2) := by
    simp only [map_sub, map_neg, map_one, map_natCast, map_ofNat]
    ring
  have hR : (C (u : ℤ) * C (-1) * (1 + C ((q : ℤ) - 1) * X) +
        C ((n - u : ℕ) : ℤ) * C ((q : ℤ) - 1) * (1 + C (-1 : ℤ) * X)) * G =
      C (((n - u : ℕ) : ℤ) * ((q : ℤ) - 1) - u) * G -
        C ((n : ℤ) * ((q : ℤ) - 1)) * (G * X) := by
    have hn : ((n - u : ℕ) : ℤ) = (n : ℤ) - u := Nat.cast_sub hu
    rw [hn]
    simp only [map_sub, map_neg, map_one, map_natCast, map_mul]
    ring
  rw [hL, hR] at hode
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_mul_X, coeff_derivative,
    coeff_mul_X_pow', hcoeff] at hode
  have hlast : (if 2 ≤ k + 1 then krawtchouk n q (k + 1 - 2 + 1) u *
        (((k + 1 - 2 : ℕ) : ℤ) + 1) else 0) = (k : ℤ) * krawtchouk n q k u := by
    split_ifs with h
    · rw [show k + 1 - 2 + 1 = k by omega, show ((k + 1 - 2 : ℕ) : ℤ) + 1 = k by omega]
      ring
    · rw [show k = 0 by omega]
      simp
  rw [hlast] at hode
  have hn : ((n - u : ℕ) : ℤ) = (n : ℤ) - u := Nat.cast_sub hu
  rw [hn] at hode
  push_cast at hode
  linear_combination hode

end Delsarte.Hamming
