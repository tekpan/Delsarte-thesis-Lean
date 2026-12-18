module
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Tactic

@[expose] public section

/-! # Character orthogonality on finite subgroups -/
namespace Delsarte.Characters
open Finset
variable {G R : Type*} [AddGroup G] [CommRing R]

/-- A trivial finite additive character sums to the order of the group. -/
theorem sum_character_trivial [Fintype G] (ψ : AddChar G R) (hψ : ψ = 0) :
    ∑ x, ψ x = (Fintype.card G : R) := by
  simp [hψ]

/-- A nontrivial finite additive character sums to zero. -/
theorem sum_character_nontrivial [Fintype G] [IsDomain R] (ψ : AddChar G R) (hψ : ψ ≠ 0) :
    ∑ x, ψ x = 0 := by
  classical
  simpa [hψ] using AddChar.sum_eq_ite ψ

/-- Original Theorem 6.2, with its two cases expressed without implicit
classical decidability in the theorem statement. -/
theorem sum_subgroup (H : AddSubgroup G) [Fintype H] [IsDomain R] (ψ : AddChar G R) :
    ((∀ y : H, ψ y = 1) → ∑ y : H, ψ y = (Fintype.card H : R)) ∧
    ((∃ y : H, ψ y ≠ 1) → ∑ y : H, ψ y = 0) := by
  classical
  constructor
  · intro h
    simp [h]
  · rintro ⟨y, hy⟩
    let χ : AddChar H R := ψ.compAddMonoidHom H.subtype
    have hχ : χ ≠ 0 := by
      intro h
      have he := congrArg (fun η : AddChar H R => η y) h
      exact hy (by simpa [χ] using he)
    simpa [χ] using sum_character_nontrivial χ hχ

end Delsarte.Characters
