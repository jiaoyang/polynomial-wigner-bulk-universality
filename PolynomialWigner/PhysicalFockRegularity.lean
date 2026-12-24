import PolynomialWigner.PhysicalFock
import PolynomialWigner.DysonIFT

/-! Holomorphy, Schwarz reflection, and the `DysonData` object for the actual
Fock-space physical branch. -/
noncomputable section
open scoped BigOperators Topology ComplexConjugate
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
namespace PolynomialWigner
namespace PolynomialDescriptor
variable {k : ℕ} {p : NCPolynomial k}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem analyticAt_operator_matrix_mul {l m n : Type*} [Fintype m]
    (F : ℂ → Matrix l m (Fock.Operator k)) (G : ℂ → Matrix m n (Fock.Operator k))
    {z : ℂ} (hF : ∀ i j, AnalyticAt ℂ (fun w => F w i j) z)
    (hG : ∀ i j, AnalyticAt ℂ (fun w => G w i j) z) (i : l) (j : n) :
    AnalyticAt ℂ (fun w => (F w * G w) i j) z := by
  simpa only [Matrix.mul_apply] using
    Finset.analyticAt_sum Finset.univ (fun a _ => (hF i a).mul (hG a j))

/-- The actual Schur inverse is entrywise analytic off the real axis. -/
theorem analyticAt_fockInverse_entry (A : PolynomialDescriptor p)
    (hp : SelfAdjointPolynomial p) (z : ℂ) (hz : z.im ≠ 0)
    (i j : Unit ⊕ (A.index ⊕ A.index)) :
    AnalyticAt ℂ (fun w => A.fockInverse w i j) z := by
  let B := A.fockColumn.conjTranspose
  let C := A.fockColumn
  let Q := A.fockAuxiliaryInverse
  let U : Matrix (Unit ⊕ (A.index ⊕ A.index)) (Unit ⊕ (A.index ⊕ A.index)) (Fock.Operator k) :=
    Matrix.fromBlocks 1 0 (-(Q * C)) 1
  let V : Matrix (Unit ⊕ (A.index ⊕ A.index)) (Unit ⊕ (A.index ⊕ A.index)) (Fock.Operator k) :=
    Matrix.fromBlocks 1 (-(B * Q)) 0 1
  let T : ℂ → Matrix (Unit ⊕ (A.index ⊕ A.index))
      (Unit ⊕ (A.index ⊕ A.index)) (Fock.Operator k) :=
    fun w => Matrix.fromBlocks (fun _ _ : Unit => fockResolvent p w) 0 0 Q
  have hT : ∀ a b, AnalyticAt ℂ (fun w => T w a b) z := by
    intro a b
    rcases a with a | a <;> rcases b with b | b
    · exact analyticAt_selfAdjoint_resolvent _ (fockPolynomial_selfAdjoint hp) z hz
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
  change AnalyticAt ℂ (fun w => (U * T w * V) i j) z
  apply analyticAt_operator_matrix_mul
  · intro a b
    exact analyticAt_operator_matrix_mul (fun _ => U) T
      (fun _ _ => analyticAt_const) hT a b
  · intro _ _
    exact analyticAt_const

/-- Vacuum compression is analytic because it is a bounded linear functional. -/
theorem analyticAt_indexedFockM (A : PolynomialDescriptor p)
    (hp : SelfAdjointPolynomial p) (z : ℂ) (hz : z.im ≠ 0) :
    AnalyticAt ℂ A.indexedFockM z := by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  exact (Fock.expectation.analyticAt _).comp (A.analyticAt_fockInverse_entry hp z hz i j)

/-- The operator Schur lift respects adjoints, including at real parameters
where the totalized ordinary inverse may vanish. -/
theorem fockInverse_reflection (A : PolynomialDescriptor p) (hp : SelfAdjointPolynomial p)
    (z : ℂ) : A.fockInverse (star z) = (A.fockInverse z).conjTranspose := by
  have hg : (Matrix.of (fun _ _ : Unit => fockResolvent p z)).conjTranspose =
      Matrix.of (fun _ _ : Unit => fockResolvent p (star z)) := by
    apply Matrix.ext
    intro i j
    exact (selfAdjoint_resolvent_reflection _ (fockPolynomial_selfAdjoint hp) z).symm
  simp only [fockInverse, operatorSchurInverse_blocks, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, fockAuxiliaryInverse_hermitian]
  change Matrix.fromBlocks (Matrix.of (fun _ _ : Unit => fockResolvent p (star z))) _ _ _ = _
  rw [← hg]
  simp only [Matrix.mul_assoc]

theorem indexedFockM_reflection (A : PolynomialDescriptor p) (hp : SelfAdjointPolynomial p)
    (z : ℂ) : A.indexedFockM (star z) = (A.indexedFockM z).conjTranspose := by
  rw [indexedFockM, A.fockInverse_reflection hp, Fock.matrixExpectation_conjTranspose]
  rfl

/-- Reindex the actual vacuum-compressed matrix, keeping its physical entry
at the distinguished zero index used throughout the article. -/
def fockM (A : PolynomialDescriptor p) (z : ℂ) :
    InternalMatrix (Fintype.card (A.index ⊕ A.index)) :=
  (A.indexedFockM z).submatrix (distinguishedIndexEquiv (A.index ⊕ A.index)).symm
    (distinguishedIndexEquiv (A.index ⊕ A.index)).symm

theorem indexedSpectralConstant_reindex (A : PolynomialDescriptor p) (z : ℂ) :
    (A.indexedSpectralConstant z).submatrix
      (distinguishedIndexEquiv (A.index ⊕ A.index)).symm
      (distinguishedIndexEquiv (A.index ⊕ A.index)).symm = A.pencil.constant z := by
  apply Matrix.ext
  intro i j
  simp [indexedSpectralConstant, pencil, Pencil.constant, distinguished]

theorem fockM_dyson (A : PolynomialDescriptor p) (hp : SelfAdjointPolynomial p)
    (z : ℂ) (hz : z.im ≠ 0) :
    (A.fockM z)⁻¹ = A.pencil.constant z - A.pencil.variance (A.fockM z) := by
  rw [fockM, Matrix.inv_submatrix_equiv, A.indexedFockM_dyson hp z hz,
    Matrix.submatrix_sub]
  simp only [Pi.sub_apply]
  rw [A.indexedSpectralConstant_reindex]
  congr 1
  simp only [Pencil.variance, pencil, fockM, Matrix.submatrix_mul_equiv]
  apply Matrix.ext
  intro i j
  simp [Matrix.sum_apply]

/-- The physical `DysonData` is now a constructed object, with all three
fields proved from the concrete free-operator model. -/
def physicalDysonData (A : PolynomialDescriptor p) (hp : SelfAdjointPolynomial p) :
    DysonData A.pencil where
  M := A.fockM
  invertible z hz := by
    rw [fockM, Matrix.det_submatrix_equiv_self]
    exact A.indexedFockM_det_ne_zero hp z hz
  dyson := A.fockM_dyson hp
  reflection z := by
    simp only [fockM, A.indexedFockM_reflection hp, Matrix.conjTranspose_submatrix]

/-- Holomorphy of the actual physical branch. -/
theorem physicalDysonData_upperHolomorphic (A : PolynomialDescriptor p)
    (hp : SelfAdjointPolynomial p) : UpperHolomorphic (A.physicalDysonData hp) := by
  intro z hz
  apply AnalyticAt.differentiableAt
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
    (A.analyticAt_indexedFockM hp z (ne_of_gt hz)) _) _

@[simp] theorem physicalDysonData_physical_entry (A : PolynomialDescriptor p)
    (hp : SelfAdjointPolynomial p) (z : ℂ) :
    (A.physicalDysonData hp).M z 0 0 = Fock.expectation (fockResolvent p z) := by
  simp [physicalDysonData, fockM, indexedFockM]

end PolynomialDescriptor
end PolynomialWigner
