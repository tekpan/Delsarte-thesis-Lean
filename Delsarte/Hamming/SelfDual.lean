module
public import Delsarte.AssociationScheme.TranslationDuality
public import Delsarte.Hamming.AbelianDuality
public import Delsarte.Hamming.LPBound

@[expose] public section

/-!
# Self-duality of the Hamming scheme (Theorem 4.2, second part)

The Hamming scheme `H(n, q)` is a translation scheme on `X = F^n`, so Theorem 2.9
gives a dual scheme on the character group of `X`. The natural product
`S(x, x') = ⟨x, x'⟩` identifies `X` with its character group (`x ↦ ⟨x, ·⟩` is an
isomorphism). Under this identification the dual relations are again the Hamming
distance relations: the character `⟨z, ·⟩` has eigenvalue `K_i(w(z))` on the class
`i` (Theorem 4.1), and the Krawtchouk vectors `(K_i(j))_i` are distinct for distinct
`j` by the inversion formula. So `H(n, q)` is self-dual with respect to `0` and `S`,
and `P = Q = K` as in the first part of the theorem.
-/

open Finset

namespace Delsarte.Hamming

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] [Nontrivial F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hamming scheme is a translation scheme. -/
theorem scheme_isTranslationInvariant :
    AssociationScheme.Translation.IsTranslationInvariant (scheme (ι := ι) (F := F)) := by
  intro x y z
  simp only [scheme_relation]
  refine Fin.ext ?_
  simp only [distIndex_val, hammingDist_eq_hammingNorm]
  congr 1
  abel

omit [AddCommGroup F] in
/-- Distinct weights have distinct Krawtchouk vectors `(K_i(j))_i`. -/
theorem krawtchouk_vec_injective {a b : Fin (Fintype.card ι + 1)}
    (h : ∀ i : Fin (Fintype.card ι + 1),
      (krawtchouk (Fintype.card ι) (Fintype.card F) i a : ℝ) =
        krawtchouk (Fintype.card ι) (Fintype.card F) i b) : a = b := by
  have ha := sum_krawtchouk_mul_krawtchouk (ι := ι) (F := F) a a
  have hb := sum_krawtchouk_mul_krawtchouk (ι := ι) (F := F) b a
  simp only [h] at ha
  rw [ha] at hb
  by_contra hab
  simp only [↓reduceIte, Ne.symm hab] at hb
  exact (pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)) hb

namespace InnerProduct
variable (B : InnerProduct F)

/-- **Theorem 4.1 as eigenvalues.** The character `⟨z, ·⟩` has eigenvalue `K_i(w(z))` on
the class `i` of `H(n, q)`. -/
theorem lam_naturalChar (i : Fin (Fintype.card ι + 1)) (z : ι → F) :
    AssociationScheme.Translation.lam (scheme (ι := ι) (F := F)) i (B.naturalChar z) =
      (krawtchouk (Fintype.card ι) (Fintype.card F) i (hammingNorm z) : ℂ) := by
  rw [← B.sum_natural_weight z i, AssociationScheme.Translation.lam, Finset.sum_filter]
  refine Fintype.sum_congr _ _ fun u => ?_
  have : (scheme (ι := ι) (F := F)).relation 0 u = i ↔ hammingNorm u = i := by
    rw [scheme_relation, Fin.ext_iff, distIndex_val, hammingDist_zero_left]
  by_cases hu : hammingNorm u = i
  · simp only [this.mpr hu, hu, ↓reduceIte, one_mul]; rfl
  · simp only [mt this.mp hu, hu, ↓reduceIte, zero_mul]

omit [Nontrivial F] in
/-- The natural product turns differences into differences of characters. -/
theorem naturalChar_sub (x y : ι → F) :
    B.naturalChar (y - x) = B.naturalChar y - B.naturalChar x :=
  map_sub B.naturalInner.pairHom y x

/-- **Original Theorem 4.2, self-duality.** Identify `X = F^n` with its character
group through the natural product, `x ↦ ⟨x, ·⟩` (a bijection). Then the dual relations
of Theorem 2.9 are the Hamming distance relations: `⟨x, ·⟩` and `⟨y, ·⟩` are in the same
dual relation as `⟨x', ·⟩` and `⟨y', ·⟩` exactly when `d(x, y) = d(x', y')`. -/
theorem dualRel_naturalChar_eq_iff (x y x' y' : ι → F) :
    AssociationScheme.Translation.dualRel (scheme (ι := ι) (F := F))
        (B.naturalChar x) (B.naturalChar y) =
      AssociationScheme.Translation.dualRel (scheme (ι := ι) (F := F))
        (B.naturalChar x') (B.naturalChar y') ↔
      hammingDist x y = hammingDist x' y' := by
  have hc : ∀ φ ψ : AddChar (ι → F) ℂ,
      AssociationScheme.Translation.dualClass (scheme (ι := ι) (F := F)) φ =
        AssociationScheme.Translation.dualClass (scheme (ι := ι) (F := F)) ψ ↔
      ∀ i, AssociationScheme.Translation.lam (scheme (ι := ι) (F := F)) i φ =
        AssociationScheme.Translation.lam (scheme (ι := ι) (F := F)) i ψ :=
    fun φ ψ => ⟨fun h i => congrFun (congrArg Subtype.val h) i,
      fun h => Subtype.ext (funext h)⟩
  rw [AssociationScheme.Translation.dualRel, AssociationScheme.Translation.dualRel, hc,
    ← naturalChar_sub, ← naturalChar_sub]
  simp only [B.lam_naturalChar]
  have hd : ∀ a b : ι → F, hammingDist a b = hammingNorm (b - a) := fun a b => by
    rw [hammingDist_eq_hammingNorm, neg_add_eq_sub]
  rw [hd, hd]
  constructor
  · intro h
    have hle : ∀ z : ι → F, hammingNorm z < Fintype.card ι + 1 :=
      fun z => Nat.lt_succ_of_le (hammingNorm_le_card_fintype)
    have := krawtchouk_vec_injective (ι := ι) (F := F)
      (a := ⟨hammingNorm (y - x), hle _⟩) (b := ⟨hammingNorm (y' - x'), hle _⟩)
      (fun i => by exact_mod_cast h i)
    exact congrArg Fin.val this
  · intro h i
    rw [h]

omit [Nontrivial F] in
/-- The identification `x ↦ ⟨x, ·⟩` of `F^n` with its character group is a bijection. -/
theorem naturalChar_bijective : Function.Bijective (B.naturalChar (ι := ι)) :=
  B.naturalInner.pairHom_bijective

end InnerProduct
end Delsarte.Hamming
