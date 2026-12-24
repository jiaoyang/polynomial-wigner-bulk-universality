import PolynomialWigner.Irreducibility
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# The positive-map argument in Proposition 2.10

Concrete finite-dimensional complex Kraus maps. Positivity, kernel invariance,
and scalar uniqueness for unital irreducible Kraus tuples are proved below.
-/

noncomputable section

open scoped BigOperators ComplexOrder Matrix
open Matrix

namespace PolynomialWigner

section AdjointIrreducibility

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype ι]

omit [Fintype ι] in
/-- Taking adjoints preserves irreducibility: an invariant subspace for all adjoints
has an orthogonal complement invariant for all original maps. -/
theorem tupleIrreducible_adjoint (C : ι → Module.End ℂ E)
    (hC : TupleIrreducible C) :
    TupleIrreducible (fun i => LinearMap.adjoint (C i)) := by
  intro W hW
  have hOrth : TupleInvariant C Wᗮ := by
    intro i x hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [← LinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal W x).mp hx _ (hW i y hy)
  rcases hC Wᗮ hOrth with h | h
  · exact Or.inr (Submodule.orthogonal_eq_bot_iff.mp h)
  · exact Or.inl ((Submodule.orthogonal_eq_top_iff W).mp h)

omit [FiniteDimensional ℂ E] [Fintype ι] in
/-- Invariant-subspace irreducibility is unchanged by a change of basis. -/
theorem tupleIrreducible_conjugate (C : ι → Module.End ℂ E)
    (hC : TupleIrreducible C) (S : E ≃ₗ[ℂ] E) :
    TupleIrreducible (fun i => S.symm.toLinearMap.comp ((C i).comp S.toLinearMap)) := by
  intro W hW
  have hImage : TupleInvariant C (W.map S.toLinearMap) := by
    intro i y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨S.symm (C i (S x)), hW i x hx, S.apply_symm_apply _⟩
  rcases hC _ hImage with h | h
  · exact Or.inl ((Submodule.map_eq_bot_iff (e := S)).mp h)
  · exact Or.inr ((Submodule.map_eq_top_iff (e := S)).mp h)

end AdjointIrreducibility

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- Irreducibility of a matrix tuple on the actual Euclidean space. -/
def MatrixTupleIrreducible (C : ι → Matrix n n ℂ) : Prop :=
  TupleIrreducible (fun i => (C i).toEuclideanLin)

/-- The completely positive map appearing in equations (2.42)--(2.43). -/
def kraus (C : ι → Matrix n n ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i, C i * A * (C i)ᴴ

omit [DecidableEq n] in
@[simp] theorem kraus_zero (C : ι → Matrix n n ℂ) : kraus C 0 = 0 := by
  simp [kraus]

omit [DecidableEq n] in
@[simp] theorem kraus_add (C : ι → Matrix n n ℂ) (A B : Matrix n n ℂ) :
    kraus C (A + B) = kraus C A + kraus C B := by
  simp [kraus, mul_add, add_mul, Finset.sum_add_distrib]

omit [DecidableEq n] in
@[simp] theorem kraus_sub (C : ι → Matrix n n ℂ) (A B : Matrix n n ℂ) :
    kraus C (A - B) = kraus C A - kraus C B := by
  simp [kraus, mul_sub, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem kraus_smul (C : ι → Matrix n n ℂ) (a : ℂ) (A : Matrix n n ℂ) :
    kraus C (a • A) = a • kraus C A := by
  simp [kraus, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]

omit [DecidableEq n] in
@[simp] theorem kraus_conjTranspose (C : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    kraus C Aᴴ = (kraus C A)ᴴ := by
  simp [kraus, conjTranspose_sum, conjTranspose_mul, mul_assoc]

omit [DecidableEq n] in
/-- The elementary quadratic-form identity used in (2.44). -/
theorem kraus_quadratic_form (C : ι → Matrix n n ℂ) (A : Matrix n n ℂ)
    (v : n → ℂ) :
    star v ⬝ᵥ (kraus C A *ᵥ v) =
      ∑ i, star ((C i)ᴴ *ᵥ v) ⬝ᵥ (A *ᵥ ((C i)ᴴ *ᵥ v)) := by
  have hs (s : Finset ι) (B : ι → Matrix n n ℂ) :
      star v ⬝ᵥ ((∑ i ∈ s, B i) *ᵥ v) = ∑ i ∈ s, star v ⬝ᵥ (B i *ᵥ v) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp only [Finset.sum_insert hi, add_mulVec, dotProduct_add, ih]
  rw [kraus, hs]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [mulVec_mulVec, star_mulVec, star_star, conjTranspose_conjTranspose,
    dotProduct_mulVec, vecMul_vecMul, mul_assoc]

/-- A vector in the kernel of a positive fixed matrix remains in the kernel under
every adjoint Kraus operator. Each nonnegative summand in (2.44) must vanish. -/
theorem kraus_fixed_kernel_invariant (C : ι → Matrix n n ℂ) (A : Matrix n n ℂ)
    (hA : A.PosSemidef) (hFix : kraus C A = A) :
    TupleInvariant (fun i => ((C i)ᴴ).toEuclideanLin) (LinearMap.ker A.toEuclideanLin) := by
  intro i v hv
  have hv' : A *ᵥ (WithLp.equiv 2 (n → ℂ) v) = 0 := by
    simpa only [LinearMap.mem_ker, toEuclideanLin_apply,
      Equiv.symm_apply_eq, WithLp.equiv_zero] using hv
  have hSum : (∑ j, star ((C j)ᴴ *ᵥ (WithLp.equiv 2 (n → ℂ) v)) ⬝ᵥ
      (A *ᵥ ((C j)ᴴ *ᵥ (WithLp.equiv 2 (n → ℂ) v)))) = 0 := by
    rw [← kraus_quadratic_form, hFix, hv', dotProduct_zero]
  have hi : star ((C i)ᴴ *ᵥ (WithLp.equiv 2 (n → ℂ) v)) ⬝ᵥ
      (A *ᵥ ((C i)ᴴ *ᵥ (WithLp.equiv 2 (n → ℂ) v))) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hA.2 _)).mp hSum i (Finset.mem_univ i)
  have hi' := (hA.dotProduct_mulVec_zero_iff _).mp hi
  simpa only [LinearMap.mem_ker, toEuclideanLin_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_eq, WithLp.equiv_zero] using hi'

/-- Irreducibility forces the kernel of a positive fixed matrix to be either zero
or the entire space. -/
theorem kraus_fixed_kernel_dichotomy (C : ι → Matrix n n ℂ) (A : Matrix n n ℂ)
    (hC : MatrixTupleIrreducible C) (hA : A.PosSemidef) (hFix : kraus C A = A) :
    (LinearMap.ker A.toEuclideanLin) = ⊥ ∨ (LinearMap.ker A.toEuclideanLin) = ⊤ := by
  have hAdj : TupleIrreducible (fun i => ((C i)ᴴ).toEuclideanLin) := by
    simpa only [Matrix.toEuclideanLin_conjTranspose_eq_adjoint] using
      tupleIrreducible_adjoint (fun i => (C i).toEuclideanLin) hC
  exact hAdj _ (kraus_fixed_kernel_invariant C A hA hFix)

/-- The positive fixed matrix in (2.42) is positive definite if it is nonzero. -/
theorem kraus_nonzero_positive_fixed_posDef (C : ι → Matrix n n ℂ) (A : Matrix n n ℂ)
    (hC : MatrixTupleIrreducible C) (hA : A.PosSemidef) (hFix : kraus C A = A)
    (hNe : A ≠ 0) : A.PosDef := by
  have hKer : (LinearMap.ker A.toEuclideanLin) = ⊥ := by
    rcases kraus_fixed_kernel_dichotomy C A hC hA hFix with h | h
    · exact h
    · exact False.elim (hNe (Matrix.toEuclideanLin.injective
        (by simpa using LinearMap.ker_eq_top.mp h)))
  refine ⟨hA.1, fun v hv => ?_⟩
  apply lt_of_le_of_ne (hA.2 v)
  intro hz
  have hv' := (hA.dotProduct_mulVec_zero_iff v).mp hz.symm
  have : (WithLp.equiv 2 (n → ℂ)).symm v ∈ (LinearMap.ker A.toEuclideanLin) := by
    simpa only [LinearMap.mem_ker, toEuclideanLin_apply_piLp_equiv_symm,
      Equiv.symm_apply_eq, WithLp.equiv_zero] using hv'
  rw [hKer, Submodule.mem_bot] at this
  exact hv (by simpa using congrArg (WithLp.equiv 2 (n → ℂ)) this)

/-- Consequently a positive fixed matrix with a nonzero kernel must vanish. -/
theorem kraus_positive_fixed_eq_zero_of_singular (C : ι → Matrix n n ℂ)
    (A : Matrix n n ℂ) (hC : MatrixTupleIrreducible C) (hA : A.PosSemidef)
    (hFix : kraus C A = A) (v : n → ℂ) (hv : v ≠ 0) (hAv : A *ᵥ v = 0) :
    A = 0 := by
  by_contra hNe
  have hPos := (kraus_nonzero_positive_fixed_posDef C A hC hA hFix hNe).2 v hv
  simp [hAv] at hPos

/-- The spectral theorem gives a positive barrier at the largest eigenvalue,
with a nonzero kernel vector. This is the `lam I - R` construction in the article. -/
theorem hermitian_maximum_barrier [Nonempty n] (R : Matrix n n ℂ)
    (hR : R.IsHermitian) :
    ∃ (lam : ℝ) (v : n → ℂ), v ≠ 0 ∧
      ((lam : ℂ) • (1 : Matrix n n ℂ) - R).PosSemidef ∧
      ((lam : ℂ) • (1 : Matrix n n ℂ) - R) *ᵥ v = 0 := by
  classical
  obtain ⟨j, hj, hMax⟩ := Finset.exists_max_image Finset.univ hR.eigenvalues
    Finset.univ_nonempty
  let lam := hR.eigenvalues j
  let U : Matrix n n ℂ := hR.eigenvectorUnitary
  have hDiag : (diagonal (fun i => ((lam - hR.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ ((lam - hR.eigenvalues i : ℝ) : ℂ)
    exact_mod_cast sub_nonneg.mpr (hMax i (Finset.mem_univ i))
  have hDecomp : (lam : ℂ) • (1 : Matrix n n ℂ) - R =
      U * diagonal (fun i => ((lam - hR.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have hD : diagonal (fun i => ((lam - hR.eigenvalues i : ℝ) : ℂ)) =
        (lam : ℂ) • (1 : Matrix n n ℂ) - diagonal (fun i => (hR.eigenvalues i : ℂ)) := by
      ext i k
      by_cases hik : i = k
      · subst k; simp
      · simp [Matrix.diagonal_apply, Matrix.one_apply, hik]
    rw [hD, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc]
    have hU : U * Uᴴ = 1 := unitary.coe_mul_star_self hR.eigenvectorUnitary
    rw [hU]
    congr 1
    exact hR.spectral_theorem
  refine ⟨lam, ⇑(hR.eigenvectorBasis j), hR.eigenvectorBasis.orthonormal.ne_zero j,
    ?_, ?_⟩
  · rw [hDecomp]
    exact hDiag.mul_mul_conjTranspose_same U
  · rw [sub_mulVec, smul_mulVec_assoc, one_mulVec, hR.mulVec_eigenvectorBasis]
    ext i
    simp [lam, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

/-- Every Hermitian fixed matrix of an irreducible unital Kraus map is real scalar. -/
theorem kraus_hermitian_fixed_scalar (C : ι → Matrix n n ℂ)
    (hC : MatrixTupleIrreducible C) (hUnital : kraus C 1 = 1)
    (R : Matrix n n ℂ) (hR : R.IsHermitian) (hFix : kraus C R = R) :
    ∃ lam : ℝ, R = (lam : ℂ) • (1 : Matrix n n ℂ) := by
  cases isEmpty_or_nonempty n with
  | inl h =>
      letI := h
      exact ⟨0, Subsingleton.elim _ _⟩
  | inr h =>
      letI := h
      obtain ⟨lam, v, hv, hPos, hKer⟩ := hermitian_maximum_barrier R hR
      have hBarrier : kraus C ((lam : ℂ) • (1 : Matrix n n ℂ) - R) =
          (lam : ℂ) • (1 : Matrix n n ℂ) - R := by
        rw [kraus_sub, kraus_smul, hUnital, hFix]
      have hZero := kraus_positive_fixed_eq_zero_of_singular C _ hC hPos
        hBarrier v hv hKer
      exact ⟨lam, (sub_eq_zero.mp hZero).symm⟩

/-- Every fixed matrix of an irreducible unital Kraus map is a complex scalar
multiple of the identity. The proof splits into the two Hermitian parts. -/
theorem kraus_fixed_scalar (C : ι → Matrix n n ℂ)
    (hC : MatrixTupleIrreducible C) (hUnital : kraus C 1 = 1)
    (R : Matrix n n ℂ) (hFix : kraus C R = R) :
    ∃ z : ℂ, R = z • (1 : Matrix n n ℂ) := by
  have hStar : kraus C Rᴴ = Rᴴ := by rw [kraus_conjTranspose, hFix]
  have hRe : (R + Rᴴ).IsHermitian := by
    simp only [Matrix.IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have hIm : (Complex.I • (R - Rᴴ)).IsHermitian := by
    simp only [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub,
      conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, smul_sub]
    abel
  obtain ⟨a, ha⟩ := kraus_hermitian_fixed_scalar C hC hUnital (R + Rᴴ) hRe
    (by rw [kraus_add, hFix, hStar])
  obtain ⟨b, hb⟩ := kraus_hermitian_fixed_scalar C hC hUnital
    (Complex.I • (R - Rᴴ)) hIm (by rw [kraus_smul, kraus_sub, hFix, hStar])
  refine ⟨((a : ℂ) - Complex.I * (b : ℂ)) / 2, ?_⟩
  ext i j
  have ha' := congrArg (fun M : Matrix n n ℂ => M i j) ha
  have hb' := congrArg (fun M : Matrix n n ℂ => M i j) hb
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at ha' hb' ⊢
  linear_combination (norm := (ring_nf; simp [Complex.I_sq]))
    (1 / 2 : ℂ) * ha' - (Complex.I / 2) * hb'

/-- The complete fixed-space characterization, including the converse. -/
theorem kraus_fixed_iff_scalar (C : ι → Matrix n n ℂ)
    (hC : MatrixTupleIrreducible C) (hUnital : kraus C 1 = 1)
    (R : Matrix n n ℂ) :
    kraus C R = R ↔ ∃ z : ℂ, R = z • (1 : Matrix n n ℂ) := by
  constructor
  · exact kraus_fixed_scalar C hC hUnital R
  · rintro ⟨z, rfl⟩
    rw [kraus_smul, hUnital]

omit [Fintype ι] in
/-- The matrix form of change-of-basis invariance. -/
theorem matrixTupleIrreducible_conjugate (C : ι → Matrix n n ℂ)
    (hC : MatrixTupleIrreducible C) (S : Matrix n n ℂ) (hS : IsUnit S) :
    MatrixTupleIrreducible (fun i => S⁻¹ * C i * S) := by
  let e := S.toLinearEquiv (EuclideanSpace.basisFun n ℂ).toBasis
    ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have h := tupleIrreducible_conjugate (fun i => (C i).toEuclideanLin) hC e
  have hEq : (fun i => (S⁻¹ * C i * S).toEuclideanLin) =
      (fun i => e.symm.toLinearMap.comp ((C i).toEuclideanLin.comp e.toLinearMap)) := by
    funext i
    apply LinearMap.ext
    intro x
    change ((Matrix.toLin (EuclideanSpace.basisFun n ℂ).toBasis
      (EuclideanSpace.basisFun n ℂ).toBasis) (S⁻¹ * C i * S)) x =
      ((Matrix.toLin (EuclideanSpace.basisFun n ℂ).toBasis
        (EuclideanSpace.basisFun n ℂ).toBasis) S⁻¹)
      (((Matrix.toLin (EuclideanSpace.basisFun n ℂ).toBasis
        (EuclideanSpace.basisFun n ℂ).toBasis) (C i))
      (((Matrix.toLin (EuclideanSpace.basisFun n ℂ).toBasis
        (EuclideanSpace.basisFun n ℂ).toBasis) S) x))
    rw [Matrix.toLin_mul (EuclideanSpace.basisFun n ℂ).toBasis
      (EuclideanSpace.basisFun n ℂ).toBasis (EuclideanSpace.basisFun n ℂ).toBasis,
      Matrix.toLin_mul (EuclideanSpace.basisFun n ℂ).toBasis
      (EuclideanSpace.basisFun n ℂ).toBasis (EuclideanSpace.basisFun n ℂ).toBasis]
    rfl
  change TupleIrreducible (fun i => (S⁻¹ * C i * S).toEuclideanLin)
  rw [hEq]
  exact h

/-- Conjugating a Kraus map by a self-adjoint invertible matrix intertwines the
maps exactly. The cancellation proof is purely algebraic. -/
theorem kraus_conjugate_intertwining (C : ι → Matrix n n ℂ)
    (S : Matrix n n ℂ) (hS : S.IsHermitian) (hUnit : IsUnit S)
    (R : Matrix n n ℂ) :
    kraus (fun i => S⁻¹ * C i * S) (S⁻¹ * R * S⁻¹) =
      S⁻¹ * kraus C R * S⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hUnit
  have hSinv : S⁻¹ᴴ = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hS.eq]
  simp only [kraus, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [conjTranspose_mul, hS.eq, hSinv]
  calc
    S⁻¹ * C i * S * (S⁻¹ * R * S⁻¹) * (S * ((C i)ᴴ * S⁻¹)) =
        S⁻¹ * C i * (S * S⁻¹) * R * (S⁻¹ * S) * (C i)ᴴ * S⁻¹ := by
      simp only [mul_assoc]
    _ = S⁻¹ * (C i * R * (C i)ᴴ) * S⁻¹ := by
      rw [Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet]
      simp only [mul_one, mul_assoc]

/-- The complete mixed fixed-space conclusion of Proposition 2.10: for an
irreducible Kraus tuple with a nonzero positive fixed matrix `P`, every fixed
matrix is a scalar multiple of `P`. Positivity and scalar uniqueness are both
proved, and the normalization matrix is constructed as the positive square root. -/
theorem kraus_fixed_iff_smul_positive_fixed (C : ι → Matrix n n ℂ)
    (hC : MatrixTupleIrreducible C) (P : Matrix n n ℂ)
    (hP : P.PosSemidef) (hFixP : kraus C P = P) (hNe : P ≠ 0)
    (R : Matrix n n ℂ) :
    kraus C R = R ↔ ∃ z : ℂ, R = z • P := by
  constructor
  · intro hFixR
    have hPdef := kraus_nonzero_positive_fixed_posDef C P hC hP hFixP hNe
    let S := hP.sqrt
    have hS : S.IsHermitian := hP.posSemidef_sqrt.isHermitian
    have hUnit : IsUnit S := by
      apply (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
      change IsUnit (hP.sqrt ^ 2)
      rw [hP.sq_sqrt]
      exact hPdef.isUnit
    have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hUnit
    have hSP : S⁻¹ * P * S⁻¹ = 1 := by
      rw [← hP.sqrt_mul_self]
      change S⁻¹ * (S * S) * S⁻¹ = 1
      calc
        S⁻¹ * (S * S) * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [mul_assoc]
        _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet, one_mul]
    let D := fun i => S⁻¹ * C i * S
    have hD : MatrixTupleIrreducible D := matrixTupleIrreducible_conjugate C hC S hUnit
    have hUnital : kraus D 1 = 1 := by
      rw [← hSP, kraus_conjugate_intertwining C S hS hUnit P, hFixP, hSP]
    have hRnorm : kraus D (S⁻¹ * R * S⁻¹) = S⁻¹ * R * S⁻¹ := by
      rw [kraus_conjugate_intertwining C S hS hUnit R, hFixR]
    obtain ⟨z, hz⟩ := kraus_fixed_scalar D hD hUnital _ hRnorm
    refine ⟨z, ?_⟩
    have hh := congrArg (fun A : Matrix n n ℂ => S * A * S) hz
    have hLeft : S * (S⁻¹ * R * S⁻¹) * S = R := by
      calc
        S * (S⁻¹ * R * S⁻¹) * S = (S * S⁻¹) * R * (S⁻¹ * S) := by simp only [mul_assoc]
        _ = R := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet,
          one_mul, mul_one]
    dsimp only at hh
    rw [hLeft, mul_smul_comm, mul_one, smul_mul_assoc] at hh
    exact hh.trans (congrArg (z • ·) hP.sqrt_mul_self)
  · rintro ⟨z, rfl⟩
    rw [kraus_smul, hFixP]

omit [DecidableEq n] in
/-- Nonnegativity of the Hilbert--Schmidt square, stated as a trace. -/
theorem trace_adjoint_mul_nonneg (B : Matrix n n ℂ) : 0 ≤ Matrix.trace (Bᴴ * B) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => star_mul_self_nonneg _))

omit [DecidableEq n] in
/-- The Hilbert--Schmidt square vanishes only for the zero matrix. -/
theorem trace_adjoint_mul_eq_zero_iff (B : Matrix n n ℂ) :
    Matrix.trace (Bᴴ * B) = 0 ↔ B = 0 := by
  constructor
  · intro h
    unfold Matrix.trace at h
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => star_mul_self_nonneg (B j i)))).mp h
      j (Finset.mem_univ j)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => star_mul_self_nonneg (B i j))).mp hj i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hij with he | he
    · simpa only [star_eq_zero] using he
    · exact he
  · rintro rfl
    simp

omit [DecidableEq n] in
/-- A nonzero matrix has strictly positive Hilbert--Schmidt square. -/
theorem trace_adjoint_mul_pos (B : Matrix n n ℂ) (hB : B ≠ 0) :
    0 < Matrix.trace (Bᴴ * B) := by
  exact lt_of_le_of_ne (trace_adjoint_mul_nonneg B)
    (fun h => hB ((trace_adjoint_mul_eq_zero_iff B).mp h.symm))

/-- Trace form of (2.45), for one Hermitian coefficient. -/
theorem mixed_trace_eq_square (K P : Matrix n n ℂ)
    (hK : K.IsHermitian) (hP : P.PosSemidef) :
    Matrix.trace (K * P * K * P) =
      Matrix.trace ((hP.sqrt * K * hP.sqrt)ᴴ * (hP.sqrt * K * hP.sqrt)) := by
  let S := hP.sqrt
  have hS : Sᴴ = S := hP.posSemidef_sqrt.isHermitian
  change Matrix.trace (K * P * K * P) = Matrix.trace ((S * K * S)ᴴ * (S * K * S))
  rw [conjTranspose_mul, conjTranspose_mul, hS, hK.eq]
  calc
    Matrix.trace (K * P * K * P) = Matrix.trace (P * (K * P * K)) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace (S * (S * (K * P * K))) := by
      rw [← hP.sqrt_mul_self]
      simp only [S, mul_assoc]
    _ = Matrix.trace ((S * (K * P * K)) * S) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (S * (K * S) * (S * K * S)) := by
      rw [← hP.sqrt_mul_self]
      simp only [S, mul_assoc]

/-- Strict positivity of the coefficient `c_E` in condition (S). -/
theorem mixed_trace_sum_pos (K : ι → Matrix n n ℂ) (P : Matrix n n ℂ)
    (hK : ∀ i, (K i).IsHermitian) (hP : P.PosDef) (hNonzero : ∃ i, K i ≠ 0) :
    0 < ∑ i, Matrix.trace (K i * P * K i * P) := by
  let S := hP.posSemidef.sqrt
  have hUnit : IsUnit S := by
    apply (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    change IsUnit (hP.posSemidef.sqrt ^ 2)
    rw [hP.posSemidef.sq_sqrt]
    exact hP.isUnit
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hUnit
  simp_rw [mixed_trace_eq_square _ P (hK _) hP.posSemidef]
  apply Finset.sum_pos'
  · intro i hi
    exact trace_adjoint_mul_nonneg _
  · obtain ⟨i, hi⟩ := hNonzero
    refine ⟨i, Finset.mem_univ i, trace_adjoint_mul_pos _ ?_⟩
    intro hZero
    apply hi
    have hh := congrArg (fun A : Matrix n n ℂ => S⁻¹ * A * S⁻¹) hZero
    change S⁻¹ * (S * K i * S) * S⁻¹ = S⁻¹ * 0 * S⁻¹ at hh
    have hCancel : S⁻¹ * (S * K i * S) * S⁻¹ = K i := by
      calc
        S⁻¹ * (S * K i * S) * S⁻¹ = (S⁻¹ * S) * K i * (S * S⁻¹) := by simp only [mul_assoc]
        _ = K i := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet,
          one_mul, mul_one]
    simpa only [hCancel, mul_zero, zero_mul] using hh

/-- Multiplication corresponds to composition on the Euclidean space. -/
theorem matrix_toEuclideanLin_mul (A B : Matrix n n ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  exact Matrix.toLin_mul (EuclideanSpace.basisFun n ℂ).toBasis
    (EuclideanSpace.basisFun n ℂ).toBasis (EuclideanSpace.basisFun n ℂ).toBasis A B

/-- Matrix specialization of the invariant-subspace transfer (2.41). -/
theorem matrix_dyson_tuple_irreducible (M K : Matrix n n ℂ)
    (hM : IsUnit M) (hK : IsUnit K) (A : ι → Matrix n n ℂ)
    (hDyson : K = M⁻¹ + ∑ i, A i * M * A i)
    (hIrred : MatrixTupleIrreducible (fun i => K⁻¹ * A i)) :
    MatrixTupleIrreducible (fun i => M * A i) := by
  let eM := M.toLinearEquiv (EuclideanSpace.basisFun n ℂ).toBasis
    ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  let eK := K.toLinearEquiv (EuclideanSpace.basisFun n ℂ).toBasis
    ((Matrix.isUnit_iff_isUnit_det K).mp hK)
  have hMmap : eM.toLinearMap = M.toEuclideanLin := rfl
  have hMinvmap : eM.symm.toLinearMap = M⁻¹.toEuclideanLin := rfl
  have hKmap : eK.toLinearMap = K.toEuclideanLin := rfl
  have hKinvmap : eK.symm.toLinearMap = K⁻¹.toEuclideanLin := rfl
  have hd : DysonPencilIdentity eM eK (fun i => (A i).toEuclideanLin) := by
    intro x
    change K.toEuclideanLin x = M⁻¹.toEuclideanLin x +
      ∑ i, (A i).toEuclideanLin (M.toEuclideanLin ((A i).toEuclideanLin x))
    rw [hDyson, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [matrix_toEuclideanLin_mul, matrix_toEuclideanLin_mul]
    rfl
  have hi : TupleIrreducible (fun i => eK.symm.toLinearMap.comp (A i).toEuclideanLin) := by
    simpa only [hKinvmap, ← matrix_toEuclideanLin_mul] using hIrred
  have ho := irreducible_dyson_tuple_of_irreducible_normalized_pencil eM eK
    (fun i => (A i).toEuclideanLin) hd hi
  simpa only [hMmap, ← matrix_toEuclideanLin_mul] using ho

omit [DecidableEq n] in
/-- Rewriting the Kraus form as the mixed Dyson map. -/
theorem kraus_dyson_eq (M : Matrix n n ℂ) (A : ι → Matrix n n ℂ)
    (hA : ∀ i, (A i).IsHermitian) (R : Matrix n n ℂ) :
    kraus (fun i => M * A i) R = M * (∑ i, A i * R * A i) * Mᴴ := by
  simp only [kraus, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [conjTranspose_mul, (hA i).eq]
  simp only [mul_assoc]

/-- Deterministic algebraic content of Proposition 2.10. The boundary Dyson and
positivity identities are explicit hypotheses; all irreducibility transfers,
positive definiteness, both mixed fixed spaces, and strict trace positivity are
proved. The analytic construction of boundary values belongs to Lemma 2.4. -/
theorem irreducible_pencil_single_mixed_mode (M K P : Matrix n n ℂ)
    (A : ι → Matrix n n ℂ) (hM : IsUnit M) (hK : IsUnit K)
    (hKHerm : K.IsHermitian) (hA : ∀ i, (A i).IsHermitian)
    (hDyson : K = M⁻¹ + ∑ i, A i * M * A i)
    (hIrred : MatrixTupleIrreducible (fun i => K⁻¹ * A i))
    (hP : P.PosSemidef) (hNe : P ≠ 0)
    (hPlus : M * (∑ i, A i * P * A i) * Mᴴ = P)
    (hMinus : Mᴴ * (∑ i, A i * P * A i) * M = P)
    (hNonzero : ∃ i, A i ≠ 0) :
    P.PosDef ∧
    (∀ R, M * (∑ i, A i * R * A i) * Mᴴ = R ↔ ∃ z : ℂ, R = z • P) ∧
    (∀ R, Mᴴ * (∑ i, A i * R * A i) * M = R ↔ ∃ z : ℂ, R = z • P) ∧
    0 < ∑ i, Matrix.trace (A i * P * A i * P) := by
  have hIp := matrix_dyson_tuple_irreducible M K hM hK A hDyson hIrred
  have hFp : kraus (fun i => M * A i) P = P := by rw [kraus_dyson_eq M A hA, hPlus]
  have hPd := kraus_nonzero_positive_fixed_posDef _ P hIp hP hFp hNe
  have hMstar : IsUnit Mᴴ := by
    simpa only [Matrix.star_eq_conjTranspose] using hM.star
  have hDysonStar : K = Mᴴ⁻¹ + ∑ i, A i * Mᴴ * A i := by
    have hh := congrArg Matrix.conjTranspose hDyson
    simpa only [hKHerm.eq, conjTranspose_add, conjTranspose_sum,
      conjTranspose_nonsing_inv, conjTranspose_mul, (hA _).eq, mul_assoc] using hh
  have hIm := matrix_dyson_tuple_irreducible Mᴴ K hMstar hK A hDysonStar hIrred
  have hFm : kraus (fun i => Mᴴ * A i) P = P := by
    rw [kraus_dyson_eq Mᴴ A hA, conjTranspose_conjTranspose, hMinus]
  refine ⟨hPd, ?_, ?_, mixed_trace_sum_pos A P hA hPd hNonzero⟩
  · intro R
    rw [← kraus_dyson_eq M A hA]
    exact kraus_fixed_iff_smul_positive_fixed _ hIp P hP hFp hNe R
  · intro R
    simpa only [kraus_dyson_eq Mᴴ A hA, conjTranspose_conjTranspose] using
      kraus_fixed_iff_smul_positive_fixed _ hIm P hP hFm hNe R

end PolynomialWigner
