import PolynomialWigner.MesoscopicOverlap
import PolynomialWigner.PhysicalLiftL2

/-! Exact spectral-projector contraction identities, retaining the complex
overlap orientation in Lemma 4.6. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1200000
variable {m : Type*} [Fintype m] [DecidableEq m] {N : ℕ}

/-- The actual full-space rank-one projector of a lifted eigenvector. -/
def liftedColumnProjector (V : Matrix (m × Fin N) (Fin N) ℂ) (i : Fin N) :
    Matrix (m × Fin N) (m × Fin N) ℂ := Matrix.of fun a b=>V a i*star (V b i)

/-- The same vector organized as N rows of internal coordinates. -/
def liftedColumnMatrix (V : Matrix (m × Fin N) (Fin N) ℂ) (i : Fin N) :
    Matrix (Fin N) m ℂ := Matrix.of fun p a=>V (a,p) i

/-- Equation (4.38), including the internal transpose. -/
theorem physicalTraceMatrix_liftedProjector (K : Matrix m m ℂ)
    (V : Matrix (m × Fin N) (Fin N) ℂ) (i : Fin N) :
    physicalTraceMatrix (Matrix.traceLinearMap m ℂ ℂ) K (physicalBlocks (liftedColumnProjector V i)) =
      liftedColumnMatrix V i*K.transpose*(liftedColumnMatrix V i).conjTranspose := by
  ext p q
  simp only [physicalTraceMatrix,Matrix.of_apply,Matrix.traceLinearMap_apply,
    Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,physicalBlocks_apply,liftedColumnProjector,
    liftedColumnMatrix,Matrix.transpose_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- The physical scalar product equals the transpose of the oriented overlap. -/
theorem liftedColumnMatrix_gram (V : Matrix (m × Fin N) (Fin N) ℂ) (i j : Fin N) :
    (liftedColumnMatrix V j).conjTranspose*liftedColumnMatrix V i=(physicalOverlap V i j).transpose := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,liftedColumnMatrix,Matrix.of_apply,
    Matrix.transpose_apply,physicalOverlap_apply]
  apply Finset.sum_congr rfl
  intro p hp
  ring

/-- Equation (4.39) is exact for arbitrary complex vectors and coefficients. -/
theorem physicalTraceMatrix_projector_product (K : Matrix m m ℂ)
    (V : Matrix (m × Fin N) (Fin N) ℂ) (i j : Fin N) :
    Matrix.trace
      (physicalTraceMatrix (Matrix.traceLinearMap m ℂ ℂ) K (physicalBlocks (liftedColumnProjector V i))*
       physicalTraceMatrix (Matrix.traceLinearMap m ℂ ℂ) K (physicalBlocks (liftedColumnProjector V j))) =
      Matrix.trace (K*physicalOverlap V i j*K*physicalOverlap V j i) := by
  rw [physicalTraceMatrix_liftedProjector,physicalTraceMatrix_liftedProjector]
  have he : (liftedColumnMatrix V i*K.transpose*(liftedColumnMatrix V i).conjTranspose)*
      (liftedColumnMatrix V j*K.transpose*(liftedColumnMatrix V j).conjTranspose) =
      liftedColumnMatrix V i*(K.transpose*((liftedColumnMatrix V i).conjTranspose*liftedColumnMatrix V j)*
        K.transpose*(liftedColumnMatrix V j).conjTranspose) := by simp only [Matrix.mul_assoc]
  rw [he,Matrix.trace_mul_comm]
  have he' : K.transpose*((liftedColumnMatrix V i).conjTranspose*liftedColumnMatrix V j)*
      K.transpose*(liftedColumnMatrix V j).conjTranspose*liftedColumnMatrix V i =
      K.transpose*((liftedColumnMatrix V i).conjTranspose*liftedColumnMatrix V j)*
        K.transpose*((liftedColumnMatrix V j).conjTranspose*liftedColumnMatrix V i) := by simp only [Matrix.mul_assoc]
  rw [he',liftedColumnMatrix_gram,liftedColumnMatrix_gram]
  have ht : K.transpose*(physicalOverlap V j i).transpose*K.transpose*(physicalOverlap V i j).transpose =
      (physicalOverlap V i j*K*physicalOverlap V j i*K).transpose := by
    simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  rw [ht,Matrix.trace_transpose,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Spectral sandwiches are finite sums of the actual lifted projectors. -/
theorem spectral_sandwich_eq_projectors (V : Matrix (m × Fin N) (Fin N) ℂ) (f : Fin N → ℂ) :
    V*Matrix.diagonal f*V.conjTranspose=∑ i,f i • liftedColumnProjector V i := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.mul_diagonal,Matrix.conjTranspose_apply,Matrix.sum_apply,
    Matrix.smul_apply,liftedColumnProjector,Matrix.of_apply,smul_eq_mul]
  simp only [←Matrix.mul_apply,Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end PolynomialWigner
