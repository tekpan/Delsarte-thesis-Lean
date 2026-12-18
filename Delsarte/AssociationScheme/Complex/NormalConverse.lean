module
public import Delsarte.AssociationScheme.Converse
public import Delsarte.AssociationScheme.ComplexSpectrum
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section

/-!
# Original Theorem 2.1 with axiom A2 derived from normality

`Converse.lean` proves Theorem 2.1 for relations satisfying A1 and A2. The thesis
instead assumes only A1 and that the adjacency matrices are normal, and derives A2.
This file does that.

For a family of commuting matrices that also commute with each other's adjoints,
the Hermitian parts `A + A*` and `i (A - A*)` commute, so they have a common
orthonormal eigenbasis (`exists_joint_hermitian_eigenbasis`); in it, `A` and `A*` act
by conjugate eigenvalues (`exists_joint_eigenbasis_normal`).

The key step: the transpose of a normal real matrix `M` is a polynomial in `M`. Over
`ℂ`, `M` is unitarily diagonalizable, `Mᴴ` acts on the same eigenvectors with the
conjugate eigenvalues, and Lagrange interpolation gives a polynomial `p` with
`p(λ) = conj λ` on the spectrum, so `Mᴴ = p(M)`; taking real parts of the
coefficients gives `Mᵀ = ∑ₙ (Re pₙ) Mⁿ`. Hence the transpose of each adjacency
matrix lies in their span, and a zero-one matrix in that span whose support is the
reverse of one class must be the adjacency matrix of one class.
-/

namespace Delsarte
open Finset Matrix Polynomial
noncomputable section

/-- If a unit vector is an eigenvector of `T` and of `Tᴴ`, the two eigenvalues are
complex conjugate. -/
theorem eigenvalue_conjTranspose_eq_star {X : Type*} [Fintype X] [DecidableEq X]
    {T : Matrix X X ℂ} {v : EuclideanSpace ℂ X} (hv : ‖v‖ = 1) {a b : ℂ}
    (h1 : T.toEuclideanLin v = a • v) (h2 : Tᴴ.toEuclideanLin v = b • v) : b = star a := by
  have hn : inner ℂ v v = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  have h := LinearMap.adjoint_inner_right T.toEuclideanLin v v
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, h2, h1, inner_smul_right,
    inner_smul_left, hn] at h
  simpa using h

/-- The Hermitian part `A + A*`. -/
def hermPart {X : Type*} (A : Matrix X X ℂ) : Matrix X X ℂ := A + Aᴴ

/-- The skew part, made Hermitian: `i (A - A*)`. -/
def skewPart {X : Type*} (A : Matrix X X ℂ) : Matrix X X ℂ := Complex.I • (A - Aᴴ)

theorem hermPart_isHermitian {X : Type*} (A : Matrix X X ℂ) : (hermPart A).IsHermitian := by
  simp [hermPart, Matrix.IsHermitian, Matrix.conjTranspose_add, add_comm]

theorem skewPart_isHermitian {X : Type*} (A : Matrix X X ℂ) : (skewPart A).IsHermitian := by
  unfold Matrix.IsHermitian skewPart
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  have : star Complex.I = -Complex.I := by simp
  rw [this, neg_smul, ← smul_neg, neg_sub]

/-- A matrix is recovered from its Hermitian and skew parts. -/
theorem hermPart_sub_skewPart {X : Type*} (A : Matrix X X ℂ) :
    (1 / 2 : ℂ) • (hermPart A - Complex.I • skewPart A) = A := by
  unfold hermPart skewPart
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
    show A + Aᴴ + (A - Aᴴ) = (2 : ℂ) • A by rw [two_smul]; abel, smul_smul]
  norm_num

/-- A family of pairwise commuting matrices that also commute with each other's
adjoints has a common orthonormal eigenbasis. -/
theorem exists_joint_eigenbasis_normal {X I : Type*} [Fintype X] [DecidableEq X]
    (A : I → Matrix X X ℂ) (hcomm : ∀ i j, Commute (A i) (A j))
    (hstar : ∀ i j, Commute (A i) (A j)ᴴ) :
    ∃ b : OrthonormalBasis X ℂ (EuclideanSpace ℂ X),
      ∃ μ : I → X → ℂ, ∀ i x,
        (A i).toEuclideanLin (b x) = μ i x • b x ∧
          (A i)ᴴ.toEuclideanLin (b x) = star (μ i x) • b x := by
  classical
  let B : Bool × I → Matrix X X ℂ := fun p =>
    if p.1 then hermPart (A p.2) else skewPart (A p.2)
  have hh : ∀ p, (B p).IsHermitian := by
    rintro ⟨_ | _, i⟩
    · exact skewPart_isHermitian _
    · exact hermPart_isHermitian _
  have hss : ∀ i j, Commute (A i)ᴴ (A j)ᴴ := fun i j => by
    have := (hcomm j i).eq
    show (A i)ᴴ * (A j)ᴴ = (A j)ᴴ * (A i)ᴴ
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, this]
  have hsa : ∀ i j, Commute (A i)ᴴ (A j) := fun i j => (hstar j i).symm
  have hcB : ∀ p q, Commute (B p) (B q) := by
    rintro ⟨b₁, i⟩ ⟨b₂, j⟩
    have h1 : Commute (hermPart (A i)) (A j) :=
      (hcomm i j).add_left (hsa i j)
    have h2 : Commute (hermPart (A i)) (A j)ᴴ :=
      (hstar i j).add_left (hss i j)
    have h3 : Commute (A i - (A i)ᴴ) (A j) := (hcomm i j).sub_left (hsa i j)
    have h4 : Commute (A i - (A i)ᴴ) (A j)ᴴ := (hstar i j).sub_left (hss i j)
    cases b₁ <;> cases b₂ <;> simp only [B, hermPart, skewPart, Bool.false_eq_true, ite_false,
      ite_true]
    · exact ((h3.sub_right h4).smul_left _).smul_right _
    · exact (h3.add_right h4).smul_left _
    · exact (h1.sub_right h2).smul_right _
    · exact h1.add_right h2
  obtain ⟨b, μ, hμ⟩ := exists_joint_hermitian_eigenbasis B hh hcB
  refine ⟨b, fun i x => (1 / 2 : ℂ) * (μ (true, i) x - Complex.I * μ (false, i) x), ?_⟩
  intro i x
  have ht := hμ (true, i) x
  have hf := hμ (false, i) x
  simp only [B, ite_true, Bool.false_eq_true, ite_false] at ht hf
  have hnorm : ‖b x‖ = 1 := b.orthonormal.1 x
  -- the eigenvalues of the Hermitian parts are real
  have hrt : star (μ (true, i) x) = μ (true, i) x :=
    (eigenvalue_conjTranspose_eq_star hnorm ht
      (by rw [(hermPart_isHermitian (A i)).eq]; exact ht)).symm
  have hrf : star (μ (false, i) x) = μ (false, i) x :=
    (eigenvalue_conjTranspose_eq_star hnorm hf
      (by rw [(skewPart_isHermitian (A i)).eq]; exact hf)).symm
  have hA : (A i).toEuclideanLin (b x) =
      ((1 / 2 : ℂ) * (μ (true, i) x - Complex.I * μ (false, i) x)) • b x := by
    conv_lhs => rw [← hermPart_sub_skewPart (A i)]
    rw [map_smul, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, ht, hf, smul_smul, ← sub_smul, smul_smul]
  refine ⟨hA, ?_⟩
  have hAs : (A i)ᴴ = (1 / 2 : ℂ) • (hermPart (A i) + Complex.I • skewPart (A i)) := by
    unfold hermPart skewPart
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub,
      show A i + (A i)ᴴ + ((A i)ᴴ - A i) = (2 : ℂ) • (A i)ᴴ by rw [two_smul]; abel, smul_smul]
    norm_num
  rw [hAs, map_smul, map_add, map_smul, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, ht, hf, smul_smul, ← add_smul, smul_smul]
  congr 1
  simp only [star_mul', star_sub, hrt, hrf]
  simp only [Complex.star_def, map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

/-- The conjugate transpose of a normal complex matrix is a polynomial in it. -/
theorem exists_polynomial_conjTranspose {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℂ) (hA : Commute A Aᴴ) : ∃ p : ℂ[X], aeval A p = Aᴴ := by
  classical
  obtain ⟨b, μ, hμ⟩ := exists_joint_eigenbasis_normal (fun _ : Unit => A)
    (fun _ _ => Commute.refl A) (fun _ _ => hA)
  let s : Finset ℂ := univ.image (μ ())
  let p : ℂ[X] := Lagrange.interpolate s id star
  have hp (x : X) : p.eval (μ () x) = star (μ () x) :=
    Lagrange.eval_interpolate_at_node (v := id) star (Set.injOn_id _)
      (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  refine ⟨p, ?_⟩
  apply (Matrix.toEuclideanLin (𝕜 := ℂ) (m := X) (n := X)).injective
  apply b.toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis]
  rw [(hμ () x).2]
  have hev : Module.End.HasEigenvector A.toEuclideanLin (μ () x) (b x) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr (hμ () x).1, ?_⟩
    intro h
    have := b.orthonormal.1 x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hmap : (aeval A p).toEuclideanLin = aeval A.toEuclideanLin p := by
    change (Matrix.toLpLinAlgEquiv 2) (aeval A p) = aeval ((Matrix.toLpLinAlgEquiv 2) A) p
    exact (Polynomial.aeval_algHom_apply (Matrix.toLpLinAlgEquiv 2).toAlgHom A p).symm
  rw [hmap, Module.End.aeval_apply_of_hasEigenvector hev, hp]

/-- The transpose of a normal real matrix is a real combination of its powers. -/
theorem exists_transpose_eq_sum_pow {X : Type*} [Fintype X] [DecidableEq X]
    (M : Matrix X X ℝ) (hM : M * Mᵀ = Mᵀ * M) :
    ∃ (n : ℕ) (c : ℕ → ℝ), Mᵀ = ∑ k ∈ range n, c k • M ^ k := by
  let A : Matrix X X ℂ := M.map (algebraMap ℝ ℂ)
  have hAt : Aᴴ = Mᵀ.map (algebraMap ℝ ℂ) := by
    ext x y
    simp [A, Matrix.conjTranspose_apply]
  have hA : Commute A Aᴴ := by
    rw [hAt]
    show A * _ = _ * A
    simp only [A, ← Matrix.map_mul, hM]
  obtain ⟨p, hp⟩ := exists_polynomial_conjTranspose A hA
  refine ⟨p.natDegree + 1, fun k => (p.coeff k).re, ?_⟩
  rw [aeval_eq_sum_range, hAt] at hp
  ext x y
  have h := congrArg (fun B : Matrix X X ℂ => (B x y).re) hp
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
    Matrix.map_apply, Complex.coe_algebraMap, Complex.ofReal_re] at h
  rw [← h, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  have hpow : A ^ k = (M ^ k).map (algebraMap ℝ ℂ) := by
    simp only [A]
    exact (Matrix.map_pow M (algebraMap ℝ ℂ) k).symm
  rw [hpow]
  simp [Complex.mul_re]

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] [Zero I]

/-- Powers of an adjacency matrix stay in the span, given closure under products and
the identity in the span. -/
theorem pow_mem_span (r : X → X → I)
    (hdiag : ∀ x y, r x y = 0 ↔ x = y)
    (hmul : ∀ i j, relAdj r i * relAdj r j ∈ Submodule.span ℝ (Set.range (relAdj r)))
    (i : I) (k : ℕ) : relAdj r i ^ k ∈ Submodule.span ℝ (Set.range (relAdj r)) := by
  have hone : (1 : Matrix X X ℝ) = relAdj r 0 := by
    ext x y
    simp [relAdj, hdiag, Matrix.one_apply]
  have hmulmem : ∀ A B, A ∈ Submodule.span ℝ (Set.range (relAdj r)) →
      B ∈ Submodule.span ℝ (Set.range (relAdj r)) →
      A * B ∈ Submodule.span ℝ (Set.range (relAdj r)) := by
    intro A B hA hB
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hA
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hB
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_mul_smul_comm]
    exact Submodule.smul_mem _ _ (hmul i j)
  induction k with
  | zero => rw [pow_zero, hone]; exact Submodule.subset_span ⟨0, rfl⟩
  | succ k ih => rw [pow_succ]; exact hmulmem _ _ ih (Submodule.subset_span ⟨i, rfl⟩)

/-- **Axiom A2 from normality.** If relations satisfying A1 have adjacency matrices
whose span is closed under products and consists of normal generators, then the
reverse of every relation is a relation. -/
theorem exists_inverse_of_normal (r : X → X → I) (hne : ∀ i, ∃ x y, r x y = i)
    (hdiag : ∀ x y, r x y = 0 ↔ x = y)
    (hmul : ∀ i j, relAdj r i * relAdj r j ∈ Submodule.span ℝ (Set.range (relAdj r)))
    (hnormal : ∀ i, relAdj r i * (relAdj r i)ᵀ = (relAdj r i)ᵀ * relAdj r i) :
    ∃ inv : I → I, ∀ x y, r y x = inv (r x y) := by
  -- the transpose of every adjacency matrix is in the span
  have hT : ∀ k, (relAdj r k)ᵀ ∈ Submodule.span ℝ (Set.range (relAdj r)) := by
    intro k
    obtain ⟨n, c, hc⟩ := exists_transpose_eq_sum_pow (relAdj r k) (hnormal k)
    rw [hc]
    exact Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (pow_mem_span r hdiag hmul k m)
  have hcoef : ∀ k, ∃ d : I → ℝ, ∀ u v, d (r u v) = if r v u = k then 1 else 0 := by
    intro k
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hT k)
    refine ⟨d, fun u v => ?_⟩
    have h := congrFun (congrFun hd u) v
    rw [sum_smul_relAdj_apply] at h
    rw [h]
    simp [relAdj, Matrix.transpose_apply]
  refine ⟨fun i => r (hne i).choose_spec.choose (hne i).choose, ?_⟩
  intro x y
  set i := r x y
  obtain ⟨d, hd⟩ := hcoef (r y x)
  have h₀ := (hne i).choose_spec.choose_spec
  have h1 : d i = 1 := by simpa [i] using hd x y
  have h2 := hd (hne i).choose (hne i).choose_spec.choose
  rw [h₀, h1] at h2
  by_contra hne'
  simp [Ne.symm hne'] at h2

/-- **Original Theorem 2.1 (thesis form).** Relations satisfying axiom A1 form an
association scheme if and only if their adjacency matrices are normal and span a
commutative algebra. Axiom A2 is derived, not assumed. -/
theorem isScheme_iff_normal_algebra (r : X → X → I) (hne : ∀ i, ∃ x y, r x y = i)
    (hdiag : ∀ x y, r x y = 0 ↔ x = y) :
    (∃ S : AssociationScheme X I, S.relation = r) ↔
      (∀ i j, relAdj r i * relAdj r j ∈ Submodule.span ℝ (Set.range (relAdj r))) ∧
        (∀ i j, relAdj r i * relAdj r j = relAdj r j * relAdj r i) ∧
        (∀ i, relAdj r i * (relAdj r i)ᵀ = (relAdj r i)ᵀ * relAdj r i) := by
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨hmul, hcomm⟩ := (isScheme_iff_algebra S.relation hne hdiag S.inverse
      S.reverse).mp ⟨S, rfl⟩
    refine ⟨hmul, hcomm, fun i => ?_⟩
    rw [AssociationScheme.relAdj_eq, S.adjacency_transpose]
    exact S.adjacency_commute ℝ i _
  · rintro ⟨hmul, hcomm, hnormal⟩
    obtain ⟨inv, hrev⟩ := exists_inverse_of_normal r hne hdiag hmul hnormal
    exact ⟨AssociationScheme.ofAlgebra r hne hdiag inv hrev hmul hcomm, rfl⟩

end
end Delsarte
