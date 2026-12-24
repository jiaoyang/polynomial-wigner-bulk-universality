import PolynomialWigner.Algebra
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Matrix

/-!
# The concrete Schur lift

This file proves the finite-dimensional matrix identities in Lemma 2.1.
The physical and auxiliary coordinates are represented by a sum of two
finite index types, so the rectangular lift is an actual matrix.
-/

noncomputable section

namespace PolynomialWigner

open Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- The projection onto the physical coordinates. -/
def schurProjection : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  Matrix.fromBlocks (1 : Matrix m m ℂ) 0 0 (0 : Matrix n n ℂ)

/-- The spectral-parameter independent term in the generalized resolvent. -/
def schurBackground (D : Matrix n n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  Matrix.fromBlocks (0 : Matrix m m ℂ) 0 0 D⁻¹

/-- The rectangular polynomial lift `[I; -D⁻¹b]`. -/
def schurLift (D : Matrix n n ℂ) (b : Matrix n m ℂ) : Matrix (m ⊕ n) m ℂ :=
  Matrix.fromRows (1 : Matrix m m ℂ) (-(D⁻¹ * b))

/-- The upper-left Schur complement, before inverting it. -/
def schurComplement (A : Matrix m m ℂ) (b : Matrix n m ℂ)
    (D : Matrix n n ℂ) : Matrix m m ℂ := A - b.conjTranspose * D⁻¹ * b

omit [Fintype m] [DecidableEq m] in
theorem schurBackground_hermitian (D : Matrix n n ℂ)
    (hD : D.conjTranspose = D) :
    (schurBackground (m := m) D).conjTranspose = schurBackground D := by
  simp [schurBackground, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_nonsing_inv, hD]

theorem schurBackground_mul_projection (D : Matrix n n ℂ) :
    schurBackground (m := m) D * schurProjection = 0 := by
  simp [schurBackground, schurProjection, Matrix.fromBlocks_multiply]

theorem projection_mul_schurBackground (D : Matrix n n ℂ) :
    schurProjection * schurBackground (m := m) D = 0 := by
  simp [schurBackground, schurProjection, Matrix.fromBlocks_multiply]

/-- The normalization of the lift, `V*JV=I`, in (2.6). -/
theorem schurLift_normalized (D : Matrix n n ℂ) (b : Matrix n m ℂ) :
    (schurLift D b).conjTranspose * schurProjection * schurLift D b =
      (1 : Matrix m m ℂ) := by
  simp [schurLift, schurProjection,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]

omit [Fintype m] in
theorem schurLift_first_block (D : Matrix n n ℂ) (b : Matrix n m ℂ) :
    (schurLift D b).toRows₁ = 1 := rfl

/-- Expanding the rank-physical-dimension lift into its four actual blocks. -/
theorem schurLift_expansion (D : Matrix n n ℂ) (b : Matrix n m ℂ)
    (g : Matrix m m ℂ) (hD : D.conjTranspose = D) :
    schurBackground D + schurLift D b * g * (schurLift D b).conjTranspose =
      Matrix.fromBlocks g (-(g * b.conjTranspose * D⁻¹))
        (-(D⁻¹ * b * g)) (D⁻¹ + D⁻¹ * b * g * b.conjTranspose * D⁻¹) := by
  simp [schurBackground, schurLift,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.conjTranspose_nonsing_inv, hD, Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add, Matrix.mul_assoc]

/-- The concrete Schur decomposition (2.6). Its only invertibility assumptions
are on the auxiliary block and the ordinary Schur complement. -/
theorem schur_inverse_decomposition (A : Matrix m m ℂ) (b : Matrix n m ℂ)
    (D : Matrix n n ℂ) (hD : D.conjTranspose = D)
    (hDdet : D.det ≠ 0) (hSdet : (schurComplement A b D).det ≠ 0) :
    (Matrix.fromBlocks A b.conjTranspose b D)⁻¹ =
      schurBackground D + schurLift D b * (schurComplement A b D)⁻¹ *
        (schurLift D b).conjTranspose := by
  letI : Invertible D := Matrix.invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hDdet)
  letI : Invertible (A - b.conjTranspose * ⅟ D * b) :=
    Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hSdet)
  letI : Invertible (Matrix.fromBlocks A b.conjTranspose b D) :=
    Matrix.fromBlocks₂₂Invertible A b.conjTranspose b D
  rw [schurLift_expansion D b _ hD, ← Matrix.invOf_eq_nonsing_inv,
    Matrix.invOf_fromBlocks₂₂_eq]
  simp only [Matrix.invOf_eq_nonsing_inv, schurComplement]

/-- The physical block of the generalized inverse is exactly the ordinary inverse. -/
theorem schur_inverse_first_block (A : Matrix m m ℂ) (b : Matrix n m ℂ)
    (D : Matrix n n ℂ) (hD : D.conjTranspose = D)
    (hDdet : D.det ≠ 0) (hSdet : (schurComplement A b D).det ≠ 0) :
    ((Matrix.fromBlocks A b.conjTranspose b D)⁻¹).toBlocks₁₁ =
      (schurComplement A b D)⁻¹ := by
  rw [schur_inverse_decomposition A b D hD hDdet hSdet,
    schurLift_expansion D b _ hD, Matrix.toBlocks_fromBlocks₁₁]

/-- The imaginary part of a complex matrix as a Hermitian matrix. -/
def hermitianImag {ι : Type*} (G : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2 * Complex.I)⁻¹ • (G - G.conjTranspose)

/-- Taking imaginary parts through the Schur lift proves the last equality
of (2.7); the background contributes zero because it is Hermitian. -/
theorem schurLift_imaginary_part (D : Matrix n n ℂ) (b : Matrix n m ℂ)
    (g : Matrix m m ℂ) (hD : D.conjTranspose = D) :
    hermitianImag (schurBackground D + schurLift D b * g * (schurLift D b).conjTranspose) =
      schurLift D b * hermitianImag g * (schurLift D b).conjTranspose := by
  unfold hermitianImag
  rw [Matrix.conjTranspose_add, schurBackground_hermitian D hD]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc]
  have hcancel :
      schurBackground D + schurLift D b * g * (schurLift D b).conjTranspose -
        (schurBackground D + schurLift D b * g.conjTranspose *
          (schurLift D b).conjTranspose) =
      schurLift D b * (g - g.conjTranspose) * (schurLift D b).conjTranspose := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hcancel, Matrix.mul_smul, Matrix.smul_mul]

/-- The other order of multiplication in the generalized Ward identity. -/
theorem generalized_ward_identity_reverse {A : Type*} [Ring A] [Algebra ℂ A]
    [StarRing A] (L G J : A) (η : ℝ)
    (hG : L * G = 1)
    (hL : star L - L = (2 * Complex.I * (η : ℂ)) • J) :
    (2 * Complex.I)⁻¹ • (G - star G) = (η : ℂ) • (star G * J * G) := by
  have hstar : star G * star L = 1 := by
    simpa only [StarMul.star_mul, star_one] using congrArg star hG
  have h := inverse_difference (star L) L (star G) G hstar hG
  have hd : G - star G = star G * (star L - L) * G := by
    calc
      G - star G = -(star G - G) := by abel
      _ = -(star G * (L - star L) * G) := by rw [h]
      _ = star G * (star L - L) * G := by noncomm_ring
  rw [hL, mul_smul_comm, smul_mul_assoc] at hd
  rw [hd, smul_smul]
  have hc : (2 * Complex.I)⁻¹ * (2 * Complex.I * (η : ℂ)) = (η : ℂ) := by
    rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero), one_mul]
  rw [hc]

/-- Both generalized Ward identities follow from Hermitian coefficients of
the pencil and its actual inverse; neither Ward identity is an assumption. -/
theorem hermitian_pencil_ward (H J : Matrix m m ℂ) (z : ℂ)
    (hH : H.conjTranspose = H) (hJ : J.conjTranspose = J)
    (hdet : (H - z • J).det ≠ 0) :
    hermitianImag (H - z • J)⁻¹ =
        (z.im : ℂ) • ((H - z • J)⁻¹ * J * ((H - z • J)⁻¹).conjTranspose) ∧
      hermitianImag (H - z • J)⁻¹ =
        (z.im : ℂ) • (((H - z • J)⁻¹).conjTranspose * J * (H - z • J)⁻¹) := by
  have hjump : star (H - z • J) - (H - z • J) =
      (2 * Complex.I * (z.im : ℂ)) • J := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, hH, hJ]
    calc
      H - star z • J - (H - z • J) = (z - star z) • J := by
        rw [sub_smul]
        abel
      _ = (2 * Complex.I * (z.im : ℂ)) • J := by
        congr 1
        rw [Complex.star_def, Complex.sub_conj]
        push_cast
        ring
  constructor
  · exact generalized_ward_identity (H - z • J) (H - z • J)⁻¹ J z.im
      (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)) hjump
  · exact generalized_ward_identity_reverse (H - z • J) (H - z • J)⁻¹ J z.im
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)) hjump

/-- The ordinary resolvent of a Hermitian matrix is invertible at every
nonreal spectral parameter. This is proved from the spectral theorem. -/
theorem hermitian_shift_det_ne_zero (H : Matrix m m ℂ) (hH : H.IsHermitian)
    (z : ℂ) (hz : z.im ≠ 0) : (H - z • (1 : Matrix m m ℂ)).det ≠ 0 := by
  let U := hH.eigenvectorUnitary
  have hU : (U : Matrix m m ℂ) * star (U : Matrix m m ℂ) = 1 :=
    unitary.coe_mul_star_self U
  have hUdet : (U : Matrix m m ℂ).det ≠ 0 :=
    Matrix.det_ne_zero_of_right_inverse hU
  have hUstardet : (star (U : Matrix m m ℂ)).det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse hU
  have hshift : H - z • (1 : Matrix m m ℂ) =
      (U : Matrix m m ℂ) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) - z) *
        star (U : Matrix m m ℂ) := by
    have hdiag : Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) - z) =
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) - z • (1 : Matrix m m ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.diagonal_apply]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hU]
    exact congrArg (fun T : Matrix m m ℂ => T - z • 1) hH.spectral_theorem
  rw [hshift, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  apply mul_ne_zero (mul_ne_zero hUdet ?_) hUstardet
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  intro heq
  have heq' : (hH.eigenvalues i : ℂ) = z := sub_eq_zero.mp heq
  apply hz
  simpa using (congrArg Complex.im heq').symm

omit [Fintype m] [DecidableEq m] in
theorem schurComplement_hermitian (a : Matrix m m ℂ) (b : Matrix n m ℂ)
    (D : Matrix n n ℂ) (ha : a.conjTranspose = a) (hD : D.conjTranspose = D) :
    (schurComplement a b D).IsHermitian := by
  simp [schurComplement, Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv,
    hD, ha, Matrix.mul_assoc]

omit [Fintype m] in
theorem schurComplement_shift (a : Matrix m m ℂ) (b : Matrix n m ℂ)
    (D : Matrix n n ℂ) (z : ℂ) :
    schurComplement (a - z • 1) b D = schurComplement a b D - z • 1 := by
  unfold schurComplement
  abel

/-- Equation (2.6) at every nonreal `z`, with the inverse hypotheses discharged
using Hermitian spectral theory. Only invertibility of the auxiliary block
is required, as in the Schur linearization in the article. -/
theorem schur_resolvent_decomposition (a : Matrix m m ℂ) (b : Matrix n m ℂ)
    (D : Matrix n n ℂ) (ha : a.conjTranspose = a) (hD : D.conjTranspose = D)
    (hDdet : D.det ≠ 0) (z : ℂ) (hz : z.im ≠ 0) :
    (Matrix.fromBlocks (a - z • 1) b.conjTranspose b D)⁻¹ =
      schurBackground D + schurLift D b * (schurComplement a b D - z • 1)⁻¹ *
        (schurLift D b).conjTranspose := by
  have hS := hermitian_shift_det_ne_zero (schurComplement a b D)
    (schurComplement_hermitian a b D ha hD) z hz
  rw [← schurComplement_shift a b D z] at hS ⊢
  exact schur_inverse_decomposition (a - z • 1) b D hD hDdet hS

/-- Nonreal invertibility of the full Schur pencil follows from that of the
ordinary Hermitian resolvent and the auxiliary block. -/
theorem schur_pencil_det_ne_zero (a : Matrix m m ℂ) (b : Matrix n m ℂ)
    (D : Matrix n n ℂ) (ha : a.conjTranspose = a) (hD : D.conjTranspose = D)
    (hDdet : D.det ≠ 0) (z : ℂ) (hz : z.im ≠ 0) :
    (Matrix.fromBlocks (a - z • 1) b.conjTranspose b D).det ≠ 0 := by
  have hS := hermitian_shift_det_ne_zero (schurComplement a b D)
    (schurComplement_hermitian a b D ha hD) z hz
  rw [← schurComplement_shift a b D z] at hS
  letI : Invertible D := Matrix.invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hDdet)
  letI : Invertible (a - z • 1 - b.conjTranspose * ⅟ D * b) :=
    Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hS)
  letI := Matrix.fromBlocks₂₂Invertible (a - z • 1) b.conjTranspose b D
  exact (Matrix.isUnit_det_of_invertible _).ne_zero

omit [Fintype m] [Fintype n] [DecidableEq n] in
theorem schur_pencil_affine (a : Matrix m m ℂ) (b : Matrix n m ℂ)
    (D : Matrix n n ℂ) (z : ℂ) :
    Matrix.fromBlocks a b.conjTranspose b D - z • schurProjection =
      Matrix.fromBlocks (a - z • 1) b.conjTranspose b D := by
  ext (i | i) (j | j) <;> simp [schurProjection, Matrix.fromBlocks]

/-- The three equalities for the imaginary part in (2.7), for the concrete
Schur inverse and concrete rectangular lift. -/
theorem schur_resolvent_ward (a : Matrix m m ℂ) (b : Matrix n m ℂ)
    (D : Matrix n n ℂ) (ha : a.conjTranspose = a) (hD : D.conjTranspose = D)
    (hDdet : D.det ≠ 0) (z : ℂ) (hz : z.im ≠ 0) :
    let G := (Matrix.fromBlocks (a - z • 1) b.conjTranspose b D)⁻¹
    let g := (schurComplement a b D - z • 1)⁻¹
    hermitianImag G = (z.im : ℂ) • (G * schurProjection * G.conjTranspose) ∧
      hermitianImag G = (z.im : ℂ) • (G.conjTranspose * schurProjection * G) ∧
      hermitianImag G = schurLift D b * hermitianImag g * (schurLift D b).conjTranspose := by
  dsimp only
  have hH : (Matrix.fromBlocks a b.conjTranspose b D).conjTranspose =
      Matrix.fromBlocks a b.conjTranspose b D := by
    simp [Matrix.fromBlocks_conjTranspose, ha, hD]
  have hJ : (schurProjection (m := m) (n := n)).conjTranspose = schurProjection := by
    simp [schurProjection, Matrix.fromBlocks_conjTranspose]
  have hdet := schur_pencil_det_ne_zero a b D ha hD hDdet z hz
  rw [← schur_pencil_affine a b D z] at hdet
  have hward := hermitian_pencil_ward (Matrix.fromBlocks a b.conjTranspose b D)
    schurProjection z hH hJ hdet
  rw [schur_pencil_affine a b D z] at hward
  refine ⟨hward.1, hward.2, ?_⟩
  rw [schur_resolvent_decomposition a b D ha hD hDdet z hz]
  exact schurLift_imaginary_part D b _ hD

/-- The generalized resolvent difference identity (2.8) for the actual
Schur pencil, with all inverse identities proved. -/
theorem schur_resolvent_identity (a : Matrix m m ℂ) (b : Matrix n m ℂ)
    (D : Matrix n n ℂ) (ha : a.conjTranspose = a) (hD : D.conjTranspose = D)
    (hDdet : D.det ≠ 0) (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    let Gz := (Matrix.fromBlocks (a - z • 1) b.conjTranspose b D)⁻¹
    let Gw := (Matrix.fromBlocks (a - w • 1) b.conjTranspose b D)⁻¹
    Gz - Gw = (z - w) • (Gz * schurProjection * Gw) := by
  dsimp only
  have hzd := schur_pencil_det_ne_zero a b D ha hD hDdet z hz
  have hwd := schur_pencil_det_ne_zero a b D ha hD hDdet w hw
  rw [← schur_pencil_affine a b D z] at hzd
  rw [← schur_pencil_affine a b D w] at hwd
  simpa only [schur_pencil_affine] using
    pencil_resolvent_identity (Matrix.fromBlocks a b.conjTranspose b D) schurProjection
      _ _ z w (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hzd))
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hwd))

section Derivative

/-- The derivative assertion in (2.8), valid in a complete normed algebra. -/
theorem pencil_inverse_hasDerivAt {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (H J : A) (z : ℂ) (hz : IsUnit (H - z • J)) :
    HasDerivAt (fun w : ℂ => Ring.inverse (H - w • J))
      (Ring.inverse (H - z • J) * J * Ring.inverse (H - z • J)) z := by
  obtain ⟨u, hu⟩ := hz
  have hlin : HasDerivAt (fun w : ℂ => H - w • J) (-J) z := by
    simpa using (hasDerivAt_const z H).sub ((hasDerivAt_id z).smul_const J)
  have hc := (hasFDerivAt_ringInverse (𝕜 := ℂ) u).comp_hasDerivAt_of_eq z hlin hu
  simpa only [Function.comp_def, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, mul_neg, neg_mul, neg_neg,
    ← Ring.inverse_unit, hu] using hc

/- The operator norm provides a normed-ring structure. The underlying topology
is the usual finite-dimensional matrix topology. -/
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Matrix form of the derivative of the generalized pencil inverse. -/
theorem matrix_pencil_inverse_hasDerivAt (H J : Matrix m m ℂ) (z : ℂ)
    (hz : (H - z • J).det ≠ 0) :
    HasDerivAt (fun w : ℂ => (H - w • J)⁻¹)
      ((H - z • J)⁻¹ * J * (H - z • J)⁻¹) z := by
  simpa only [← Matrix.nonsing_inv_eq_ringInverse] using
    pencil_inverse_hasDerivAt H J z
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz))

/-- The complex derivative in (2.8) for the concrete Schur linearization. -/
theorem schur_resolvent_hasDerivAt (a : Matrix m m ℂ) (b : Matrix n m ℂ)
    (D : Matrix n n ℂ) (ha : a.conjTranspose = a) (hD : D.conjTranspose = D)
    (hDdet : D.det ≠ 0) (z : ℂ) (hz : z.im ≠ 0) :
    let G := (Matrix.fromBlocks (a - z • 1) b.conjTranspose b D)⁻¹
    HasDerivAt (fun w : ℂ => (Matrix.fromBlocks (a - w • 1) b.conjTranspose b D)⁻¹)
      (G * schurProjection * G) z := by
  have hdet := schur_pencil_det_ne_zero a b D ha hD hDdet z hz
  rw [← schur_pencil_affine a b D z] at hdet
  simpa only [schur_pencil_affine] using
    matrix_pencil_inverse_hasDerivAt (Matrix.fromBlocks a b.conjTranspose b D)
      schurProjection z hdet

end Derivative

end PolynomialWigner
