import PolynomialWigner.MicroscopicDecomposition
import PolynomialWigner.PhysicalBlocks

/-!
# Actual spectral representation of the averaged Schur resolvent

The weights in the microscopic comparison are the diagonal lifted overlaps
of the actual Hermitian eigenvectors. This file identifies the abstract
spectral transform with the normalized physical block trace.
-/
noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace
namespace PolynomialWigner
variable {m : Type*} [Fintype m] [DecidableEq m] {N : ℕ}

/-- The diagonal overlap obtained by summing the actual lifted eigenvector
over its physical coordinate. -/
def physicalSpectralWeight (V : Matrix (m × Fin N) (Fin N) ℂ) (i : Fin N) : Matrix m m ℂ :=
  fun a b => ∑ p, V (a,p) i * star (V (b,p) i)

/-- A column of the lifted eigenvector matrix in its physical Hilbert space. -/
def physicalLiftedVector (V : Matrix (m × Fin N) (Fin N) ℂ) (i : Fin N) (a : m) :
    EuclideanSpace ℂ (Fin N) := (EuclideanSpace.equiv (Fin N) ℂ).symm (fun p => V (a,p) i)

theorem physicalSpectralWeight_eq_overlap (V : Matrix (m × Fin N) (Fin N) ℂ) (i : Fin N) :
    physicalSpectralWeight V i = liftedOverlap (physicalLiftedVector V) i i := by
  ext a b
  simp only [physicalSpectralWeight, liftedOverlap, physicalLiftedVector, PiLp.inner_apply,
    RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro p _
  rfl

/-- The normalized physical mean of a spectral sandwich has exactly the
weights and normalization used by the microscopic decomposition. -/
theorem physicalBlockMean_spectral_sandwich
    (V : Matrix (m × Fin N) (Fin N) ℂ) (f : Fin N → ℂ) (a : ℂ) :
    physicalBlockMeanLinearMap a (V * Matrix.diagonal f * V.conjTranspose) =
      a • ∑ i, f i • physicalSpectralWeight V i := by
  ext b c
  simp only [physicalBlockMeanLinearMap_apply, physicalBlockMean, Matrix.trace,
    Matrix.diag_apply, Matrix.smul_apply, Matrix.sum_apply, physicalBlocks_apply,
    Matrix.mul_apply, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    physicalSpectralWeight, smul_eq_mul, Finset.mul_sum]
  simp only [← Matrix.mul_apply, Matrix.mul_diagonal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Actual Hermitian spectral theory supplies the scalar denominators. -/
theorem physicalBlockMean_lifted_resolvent
    (Gbackground : Matrix (m × Fin N) (m × Fin N) ℂ)
    (V : Matrix (m × Fin N) (Fin N) ℂ)
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (z : ℂ) (hz : z.im ≠ 0) :
    physicalBlockMeanLinearMap (N : ℂ)⁻¹
      (Gbackground + V * (H - z • 1)⁻¹ * V.conjTranspose) =
    matrixSpectralTransform hH.eigenvalues
      (physicalSpectralWeight (V * (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)))
      (physicalBlockMeanLinearMap (N : ℂ)⁻¹ Gbackground) z := by
  rw [map_add, hermitian_resolvent_spectral H hH z hz]
  have heq : V * ((hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) - z)⁻¹) *
        star (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)) * V.conjTranspose =
      (V * (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)) *
        Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) - z)⁻¹) *
          (V * (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)).conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  rw [heq, physicalBlockMean_spectral_sandwich]
  rfl

section Schur
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- An exact lifted resolvent identity survives arbitrary selection of its
internal/physical coordinates. -/
theorem submatrix_lifted_resolvent (B : Matrix (Fin N ⊕ κ) (Fin N ⊕ κ) ℂ)
    (V : Matrix (Fin N ⊕ κ) (Fin N) ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (e : m × Fin N → Fin N ⊕ κ) :
    (B + V * R * V.conjTranspose).submatrix e e =
      B.submatrix e e + V.submatrix e id * R * (V.submatrix e id).conjTranspose := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, id_eq]

/-- The genuine normalized Schur inverse equals the weighted spectral
transform; the background is independent of the spectral parameter. -/
theorem schur_physical_mean_spectral
    (a : Matrix (Fin N) (Fin N) ℂ) (b : Matrix κ (Fin N) ℂ) (D : Matrix κ κ ℂ)
    (ha : a.conjTranspose = a) (hD : D.conjTranspose = D) (hDdet : D.det ≠ 0)
    (e : m × Fin N → Fin N ⊕ κ) (z : ℂ) (hz : z.im ≠ 0) :
    let hH := schurComplement_hermitian a b D ha hD
    physicalBlockMeanLinearMap (N : ℂ)⁻¹
      ((Matrix.fromBlocks (a - z • 1) b.conjTranspose b D)⁻¹.submatrix e e) =
      matrixSpectralTransform hH.eigenvalues
        (physicalSpectralWeight ((schurLift D b).submatrix e id *
          (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)))
        (physicalBlockMeanLinearMap (N : ℂ)⁻¹ ((schurBackground D).submatrix e e)) z := by
  dsimp only
  rw [schur_resolvent_decomposition a b D ha hD hDdet z hz,
    submatrix_lifted_resolvent]
  exact physicalBlockMean_lifted_resolvent _ _ _ (schurComplement_hermitian a b D ha hD) z hz

end Schur
end PolynomialWigner
