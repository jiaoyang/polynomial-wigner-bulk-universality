import PolynomialWigner.Schur
import PolynomialWigner.Estimates
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Matrix.Basis

/-!
# Lifted overlap identities and deterministic tomography

The overlap matrices in Section 4.1 are constructed from actual vectors.
Their trace pairings, adjoint symmetry, physical normalization and Parseval
identities are proved. The regular coordinate observables recover every
entry of the matrix remainder, so the scalar estimates imply a matrix bound.
-/

noncomputable section

namespace PolynomialWigner

open scoped BigOperators ComplexConjugate

variable {α ι E : Type*} [Fintype α] [DecidableEq α]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Equation (4.1), with the physical Hilbert space left arbitrary. -/
def liftedOverlap (v : ι → α → E) (i j : ι) : Matrix α α ℂ :=
  fun a b => @inner ℂ E _ (v j b) (v i a)

/-- An internal matrix acts on the internal coordinates and leaves the
physical Hilbert-space coordinate unchanged. -/
def internalAction (B : Matrix α α ℂ) (v : α → E) : α → E :=
  fun a => ∑ b, B a b • v b

omit [DecidableEq α] in
/-- The trace pairing in (4.2), with the full observable action explicit. -/
theorem trace_liftedOverlap (v : ι → α → E) (i j : ι) (B : Matrix α α ℂ) :
    Matrix.trace (B * liftedOverlap v i j) =
      ∑ a, @inner ℂ E _ (v j a) (internalAction B (v i) a) := by
  simp [Matrix.trace, Matrix.mul_apply, liftedOverlap, internalAction,
    inner_sum, inner_smul_right]

omit [Fintype α] [DecidableEq α] in
theorem liftedOverlap_conjTranspose (v : ι → α → E) (i j : ι) :
    (liftedOverlap v i j).conjTranspose = liftedOverlap v j i := by
  ext a b
  simp [liftedOverlap, Matrix.conjTranspose_apply, inner_conj_symm]

omit [Fintype α] [DecidableEq α] in
/-- Orthonormality of the physical first block gives the exact Kronecker
delta, regardless of whether the eigenvalues have multiplicities. -/
theorem liftedOverlap_first_block [DecidableEq ι] (v : ι → α → E)
    (u : ι → E) (hu : Orthonormal ℂ u) (a₀ : α)
    (hv : ∀ i, v i a₀ = u i) (i j : ι) :
    liftedOverlap v i j a₀ a₀ = if i = j then 1 else 0 := by
  simp [liftedOverlap, hv, orthonormal_iff_ite.mp hu, eq_comm]

section Parseval

variable [Fintype ι] [CompleteSpace E]

omit [Fintype α] [DecidableEq α] in
/-- The exact Parseval equality (4.8) for every pair of internal blocks. -/
theorem liftedOverlap_row_parseval (u : OrthonormalBasis ι ℂ E)
    (V : α → E →L[ℂ] E) (i : ι) (a b : α) :
    (∑ j, ‖liftedOverlap (fun l c => V c (u l)) i j a b‖ ^ 2) =
      ‖(V b).adjoint (V a (u i))‖ ^ 2 := by
  simp only [liftedOverlap, ← ContinuousLinearMap.adjoint_inner_right]
  exact u.sum_sq_norm_inner _

omit [Fintype α] [DecidableEq α] in
/-- A quantitative bound for each coordinate in the row sum. -/
theorem liftedOverlap_row_coordinate_bound (u : OrthonormalBasis ι ℂ E)
    (V : α → E →L[ℂ] E) (i : ι) (a b : α) :
    (∑ j, ‖liftedOverlap (fun l c => V c (u l)) i j a b‖ ^ 2) ≤
      (‖V b‖ * ‖V a‖) ^ 2 := by
  rw [liftedOverlap_row_parseval]
  have hnorm : ‖(V b).adjoint (V a (u i))‖ ≤ ‖V b‖ * ‖V a‖ := by
    calc
      ‖(V b).adjoint (V a (u i))‖ ≤ ‖(V b).adjoint‖ * ‖V a (u i)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖V b‖ * (‖V a‖ * ‖u i‖) := by
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖V b‖ * ‖V a‖ := by rw [u.orthonormal.1 i, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- The squared Hilbert--Schmidt norm, expressed without choosing a matrix norm. -/
def overlapHSSq (A : Matrix α α ℂ) : ℝ := ∑ a, ∑ b, ‖A a b‖ ^ 2

omit [DecidableEq α] in
theorem overlapHSSq_conjTranspose (A : Matrix α α ℂ) :
    overlapHSSq A.conjTranspose = overlapHSSq A := by
  unfold overlapHSSq
  simp only [Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

omit [DecidableEq α] in
/-- The global row bound in (4.4), with an explicit deterministic constant. -/
theorem liftedOverlap_row_hs_bound (u : OrthonormalBasis ι ℂ E)
    (V : α → E →L[ℂ] E) (i : ι) :
    (∑ j, overlapHSSq (liftedOverlap (fun l c => V c (u l)) i j)) ≤
      ∑ a, ∑ b, (‖V b‖ * ‖V a‖) ^ 2 := by
  unfold overlapHSSq
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a ha
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun b hb => liftedOverlap_row_coordinate_bound u V i a b

omit [DecidableEq α] in
/-- The column estimate follows from the proved adjoint symmetry. -/
theorem liftedOverlap_column_hs_bound (u : OrthonormalBasis ι ℂ E)
    (V : α → E →L[ℂ] E) (j : ι) :
    (∑ i, overlapHSSq (liftedOverlap (fun l c => V c (u l)) i j)) ≤
      ∑ a, ∑ b, (‖V b‖ * ‖V a‖) ^ 2 := by
  have heq : ∀ i, overlapHSSq (liftedOverlap (fun l c => V c (u l)) i j) =
      overlapHSSq (liftedOverlap (fun l c => V c (u l)) j i) := by
    intro i
    rw [← liftedOverlap_conjTranspose, overlapHSSq_conjTranspose]
  simp_rw [heq]
  exact liftedOverlap_row_hs_bound u V j

omit [DecidableEq α] in
/-- Diagonal overlaps satisfy the same deterministic Hilbert--Schmidt bound. -/
theorem liftedOverlap_diagonal_hs_bound (u : OrthonormalBasis ι ℂ E)
    (V : α → E →L[ℂ] E) (i : ι) :
    overlapHSSq (liftedOverlap (fun l c => V c (u l)) i i) ≤
      ∑ a, ∑ b, (‖V b‖ * ‖V a‖) ^ 2 := by
  classical
  apply (Finset.single_le_sum (f := fun j =>
    overlapHSSq (liftedOverlap (fun l c => V c (u l)) i j)) ?_
      (Finset.mem_univ i)).trans (liftedOverlap_row_hs_bound u V i)
  intro j hj
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _

end Parseval

section Tomography

/-- The regular coordinate observables from (4.7). -/
def regularCoordinate (P : Matrix α α ℂ) (a₀ a b : α) : Matrix α α ℂ :=
  Matrix.stdBasisMatrix b a 1 - (P a b / P a₀ a₀) • Matrix.stdBasisMatrix a₀ a₀ 1

theorem trace_coordinate_matrix_scalar (A : Matrix α α ℂ) (a b : α) (c : ℂ) :
    Matrix.trace (Matrix.stdBasisMatrix b a c * A) = c * A a b := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.stdBasisMatrix, ite_and, eq_comm]

theorem trace_coordinate_matrix (A : Matrix α α ℂ) (a b : α) :
    Matrix.trace (Matrix.stdBasisMatrix b a 1 * A) = A a b := by
  simpa using trace_coordinate_matrix_scalar A a b 1

/-- Every coordinate test is regular, in the exact trace-pairing sense. -/
theorem regularCoordinate_regular (P : Matrix α α ℂ) (a₀ a b : α)
    (hP : P a₀ a₀ ≠ 0) : Matrix.trace (P * regularCoordinate P a₀ a b) = 0 := by
  rw [Matrix.trace_mul_comm]
  simp [regularCoordinate, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub,
    Matrix.trace_smul, trace_coordinate_matrix_scalar, hP]

/-- Regular pairings are exactly the entries of the density-mode remainder. -/
theorem regularCoordinate_pairing (P A : Matrix α α ℂ) (a₀ a b : α) :
    Matrix.trace (regularCoordinate P a₀ a b * A) =
      A a b - (P a b / P a₀ a₀) * A a₀ a₀ := by
  simp [regularCoordinate, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub,
    Matrix.trace_smul, trace_coordinate_matrix_scalar]

attribute [local instance] Matrix.normedAddCommGroup

/-- Simultaneous scalar estimates for the finite family (4.7) give the
matrix estimate used in (4.3). No union bound over eigenvector labels occurs. -/
theorem regularCoordinate_tomography (P A : Matrix α α ℂ) (a₀ : α) (δ : ℂ)
    (hA : A a₀ a₀ = δ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a b, ‖Matrix.trace (regularCoordinate P a₀ a b * A)‖ ≤ ε) :
    ‖A - (δ / P a₀ a₀) • P‖ ≤ ε := by
  apply (Matrix.norm_le_iff hε).mpr
  intro a b
  have heq : (A - (δ / P a₀ a₀) • P) a b =
      Matrix.trace (regularCoordinate P a₀ a b * A) := by
    rw [regularCoordinate_pairing, hA]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    congr 1
    ring
  rw [heq]
  exact h a b

end Tomography

section SpectralTrace

variable {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The diagonal-weight trace identity underlying positivity in (4.5). -/
theorem diagonal_weight_trace (w : ι → ℝ) (C : Matrix ι ι ℂ) :
    (Matrix.trace (Matrix.diagonal (fun i => (w i : ℂ)) * C *
      Matrix.diagonal (fun i => (w i : ℂ)) * C.conjTranspose)).re =
      ∑ i, ∑ j, w i * w j * ‖C i j‖ ^ 2 := by
  change (∑ i, ∑ j, ((Matrix.diagonal (fun i => (w i : ℂ)) * C *
    Matrix.diagonal (fun i => (w i : ℂ))) i j) * C.conjTranspose j i).re = _
  simp only [Complex.re_sum, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.mul_re, Complex.normSq_apply]
  ring

omit [DecidableEq κ] in
/-- Positive spectral expansion for an arbitrary rectangular lifted eigenvector
matrix `V`. No orthogonality of the lifted vectors is required. -/
theorem lifted_spectral_trace (w : ι → ℝ) (V : Matrix κ ι ℂ) (B : Matrix κ κ ℂ) :
    let Q := V * Matrix.diagonal (fun i => (w i : ℂ)) * V.conjTranspose
    (Matrix.trace (Q * B * Q * B.conjTranspose)).re =
      ∑ i, ∑ j, w i * w j * ‖(V.conjTranspose * B * V) i j‖ ^ 2 := by
  dsimp only
  have htrace :
      Matrix.trace (V * Matrix.diagonal (fun i => (w i : ℂ)) * V.conjTranspose * B *
        (V * Matrix.diagonal (fun i => (w i : ℂ)) * V.conjTranspose) * B.conjTranspose) =
      Matrix.trace (Matrix.diagonal (fun i => (w i : ℂ)) *
        (V.conjTranspose * B * V) * Matrix.diagonal (fun i => (w i : ℂ)) *
        (V.conjTranspose * B * V).conjTranspose) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm V]
    simp only [Matrix.mul_assoc]
  rw [htrace]
  exact diagonal_weight_trace w (V.conjTranspose * B * V)

omit [DecidableEq κ] in
/-- In particular the weighted trace is nonnegative for nonnegative weights. -/
theorem lifted_spectral_trace_nonneg (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (V : Matrix κ ι ℂ) (B : Matrix κ κ ℂ) :
    let Q := V * Matrix.diagonal (fun i => (w i : ℂ)) * V.conjTranspose
    0 ≤ (Matrix.trace (Q * B * Q * B.conjTranspose)).re := by
  dsimp only
  rw [lifted_spectral_trace]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)

omit [DecidableEq κ] in
/-- The normalized formula (4.5), for the explicitly weighted spectral matrix. -/
theorem poisson_spectral_trace (x : ι → ℝ) (N η : ℝ)
    (V : Matrix κ ι ℂ) (B : Matrix κ κ ℂ) :
    let Q := V * Matrix.diagonal (fun i => ((η / (x i ^ 2 + η ^ 2) : ℝ) : ℂ)) * V.conjTranspose
    (Matrix.trace (Q * B * Q * B.conjTranspose)).re / N =
      ∑ p : ι × ι, overlapSummand N η (x p.1) (x p.2)
        ((V.conjTranspose * B * V) p.1 p.2) := by
  dsimp only
  rw [lifted_spectral_trace, Fintype.sum_prod_type]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [overlapSummand, div_eq_mul_inv, mul_inv_rev]
  ring

omit [DecidableEq κ] in
/-- The bound (4.6) extracted from the actual positive matrix trace, rather
than a hypothesis about its individual spectral summands. -/
theorem lifted_overlap_bound_of_trace (x : ι → ℝ) {N η C : ℝ}
    (hN : 0 < N) (hη : 0 < η) (V : Matrix κ ι ℂ) (B : Matrix κ κ ℂ)
    (htrace :
      let Q := V * Matrix.diagonal (fun i => ((η / (x i ^ 2 + η ^ 2) : ℝ) : ℂ)) * V.conjTranspose
      (Matrix.trace (Q * B * Q * B.conjTranspose)).re / N ≤ C)
    (i j : ι) (hi : |x i| ≤ η) (hj : |x j| ≤ η) :
    ‖(V.conjTranspose * B * V) i j‖ ^ 2 ≤ 4 * N * η ^ 2 * C := by
  dsimp only at htrace
  rw [poisson_spectral_trace] at htrace
  exact overlap_sq_le_of_positive_sum x (fun i j => (V.conjTranspose * B * V) i j)
    hN hη htrace i j hi hj

/-- The spectral theorem for an ordinary matrix resolvent, proved by
checking its matrix inverse. -/
theorem hermitian_resolvent_spectral (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (z : ℂ) (hz : z.im ≠ 0) :
    (H - z • 1)⁻¹ = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) - z)⁻¹) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  let U := hH.eigenvectorUnitary
  have hUU : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 :=
    unitary.coe_mul_star_self U
  have hUU' : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 :=
    unitary.coe_star_mul_self U
  let d := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) - z)
  let d' := Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) - z)⁻¹)
  have hn (i : ι) : (hH.eigenvalues i : ℂ) - z ≠ 0 := by
    intro h
    apply hz
    simpa using (congrArg Complex.im (sub_eq_zero.mp h)).symm
  have hdd' : d * d' = 1 := by
    change Matrix.diagonal _ * Matrix.diagonal _ = _
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij, hn]
  have hshift : H - z • 1 = (U : Matrix ι ι ℂ) * d * star (U : Matrix ι ι ℂ) := by
    have hd : d = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) - z • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [d, hij, Matrix.diagonal_apply]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU]
    exact congrArg (fun T : Matrix ι ι ℂ => T - z • 1) hH.spectral_theorem
  apply Matrix.inv_eq_right_inv
  rw [hshift]
  change (U : Matrix ι ι ℂ) * d * star (U : Matrix ι ι ℂ) *
    ((U : Matrix ι ι ℂ) * d' * star (U : Matrix ι ι ℂ)) = 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star (U : Matrix ι ι ℂ)) (U : Matrix ι ι ℂ),
    hUU', Matrix.one_mul, ← Matrix.mul_assoc d d', hdd',
    Matrix.one_mul, hUU]

omit [DecidableEq κ] [DecidableEq ι] [Fintype κ] in
/-- Hermitian imaginary parts commute with rectangular conjugation. -/
theorem hermitianImag_conjugation (V : Matrix κ ι ℂ) (R : Matrix ι ι ℂ) :
    hermitianImag (V * R * V.conjTranspose) = V * hermitianImag R * V.conjTranspose := by
  simp only [hermitianImag, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_sub, Matrix.mul_assoc]

omit [Fintype ι] in
theorem hermitianImag_diagonal (f : ι → ℂ) :
    hermitianImag (Matrix.diagonal f) = Matrix.diagonal (fun i => ((f i).im : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [hermitianImag, Matrix.conjTranspose_apply, Complex.im_eq_sub_conj,
      div_eq_mul_inv, mul_comm]
  · simp [hermitianImag, Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]

/-- The imaginary part of a Hermitian matrix resolvent has the positive
Poisson spectral weights used in (4.5). -/
theorem hermitian_resolvent_imaginary_spectral (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (z : ℂ) (hz : z.im ≠ 0) :
    hermitianImag (H - z • 1)⁻¹ = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((z.im / ((hH.eigenvalues i - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  rw [hermitian_resolvent_spectral H hH z hz]
  rw [Matrix.star_eq_conjTranspose, hermitianImag_conjugation, hermitianImag_diagonal]
  congr 2
  ext i
  congr 1
  simp [Complex.inv_im, Complex.normSq_apply, pow_two]

omit [DecidableEq κ] in
/-- The positive trace expansion for the imaginary part of an actual
Hermitian resolvent after applying a rectangular lift. -/
theorem lifted_resolvent_spectral_trace (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (z : ℂ) (hz : z.im ≠ 0) (N : ℝ) (V : Matrix κ ι ℂ) (B : Matrix κ κ ℂ) :
    let Q := V * hermitianImag (H - z • 1)⁻¹ * V.conjTranspose
    let W := V * (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    (Matrix.trace (Q * B * Q * B.conjTranspose)).re / N =
      ∑ p : ι × ι, overlapSummand N z.im (hH.eigenvalues p.1 - z.re)
        (hH.eigenvalues p.2 - z.re) ((W.conjTranspose * B * W) p.1 p.2) := by
  dsimp only
  rw [hermitian_resolvent_imaginary_spectral H hH z hz]
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    poisson_spectral_trace (fun i => hH.eigenvalues i - z.re) N z.im
      (V * (hH.eigenvectorUnitary : Matrix ι ι ℂ)) B

/-- Equation (4.5) for the actual generalized Schur resolvent. The positive
spectral expansion is derived from the inverse and spectral theorem. -/
theorem schur_two_resolvent_spectral_trace (a : Matrix ι ι ℂ) (b : Matrix κ ι ℂ)
    (D : Matrix κ κ ℂ) (ha : a.conjTranspose = a) (hD : D.conjTranspose = D)
    (hDdet : D.det ≠ 0) (z : ℂ) (hz : z.im ≠ 0) (N : ℝ)
    (B : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :
    let hH := schurComplement_hermitian a b D ha hD
    let W := schurLift D b * (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    let G := (Matrix.fromBlocks (a - z • 1) b.conjTranspose b D)⁻¹
    (Matrix.trace (hermitianImag G * B * hermitianImag G * B.conjTranspose)).re / N =
      ∑ p : ι × ι, overlapSummand N z.im (hH.eigenvalues p.1 - z.re)
        (hH.eigenvalues p.2 - z.re) ((W.conjTranspose * B * W) p.1 p.2) := by
  dsimp only
  rw [schur_resolvent_decomposition a b D ha hD hDdet z hz,
    schurLift_imaginary_part D b _ hD]
  exact lifted_resolvent_spectral_trace (schurComplement a b D)
    (schurComplement_hermitian a b D ha hD) z hz N (schurLift D b) B

/-- Deterministic overlap control from a bound on the actual two-resolvent
trace. This combines (4.5) and the positivity argument in (4.6). -/
theorem schur_overlap_bound_of_two_resolvent (a : Matrix ι ι ℂ) (b : Matrix κ ι ℂ)
    (D : Matrix κ κ ℂ) (ha : a.conjTranspose = a) (hD : D.conjTranspose = D)
    (hDdet : D.det ≠ 0) (z : ℂ) (hz : 0 < z.im) {N C : ℝ} (hN : 0 < N)
    (B : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (htrace :
      let G := (Matrix.fromBlocks (a - z • 1) b.conjTranspose b D)⁻¹
      (Matrix.trace (hermitianImag G * B * hermitianImag G * B.conjTranspose)).re / N ≤ C)
    (i j : ι)
    (hi : |(schurComplement_hermitian a b D ha hD).eigenvalues i - z.re| ≤ z.im)
    (hj : |(schurComplement_hermitian a b D ha hD).eigenvalues j - z.re| ≤ z.im) :
    let W := schurLift D b *
      ((schurComplement_hermitian a b D ha hD).eigenvectorUnitary : Matrix ι ι ℂ)
    ‖(W.conjTranspose * B * W) i j‖ ^ 2 ≤ 4 * N * z.im ^ 2 * C := by
  dsimp only at htrace ⊢
  rw [schur_two_resolvent_spectral_trace a b D ha hD hDdet z (ne_of_gt hz) N B] at htrace
  exact overlap_sq_le_of_positive_sum
    (fun l => (schurComplement_hermitian a b D ha hD).eigenvalues l - z.re)
    _ hN hz htrace i j hi hj

end SpectralTrace

end PolynomialWigner
