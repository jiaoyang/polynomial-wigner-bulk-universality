import PolynomialWigner.FockDyson
import PolynomialWigner.FockPositivity
import PolynomialWigner.OperatorSchur
import PolynomialWigner.OperatorPolynomialLinearization
import PolynomialWigner.OperatorResolvent

/-! The physical matrix Dyson branch is constructed from a selfadjoint
polynomial evaluated on the concrete full-Fock semicircular operators.  Its
operator inverse is the explicit polynomial Schur lift of the actual scalar
resolvent.  Thus neither invertibility nor the Dyson equation is assumed. -/
noncomputable section
open scoped BigOperators Topology ComplexConjugate
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
namespace PolynomialWigner
namespace PolynomialDescriptor
variable {k : ℕ} {p : NCPolynomial k}

/-- The actual bounded polynomial in the concrete free semicircular operators. -/
def fockPolynomial (p : NCPolynomial k) : Fock.Operator k :=
  evalStarAlgebra p Fock.semicircular

theorem fockPolynomial_selfAdjoint (hp : SelfAdjointPolynomial p) :
    IsSelfAdjoint (fockPolynomial p) :=
  hp.evalStarAlgebra Fock.semicircular (fun r => (Fock.semicircular_selfAdjoint r))

def fockAuxiliary (A : PolynomialDescriptor p) :
    Matrix (A.index ⊕ A.index) (A.index ⊕ A.index) (Fock.Operator k) :=
  operatorDoubledAuxiliary (evalAlgebraMatrix A.D Fock.semicircular)

def fockAuxiliaryInverse (A : PolynomialDescriptor p) :
    Matrix (A.index ⊕ A.index) (A.index ⊕ A.index) (Fock.Operator k) :=
  operatorDoubledAuxiliaryInverse (evalAlgebraMatrix A.Q Fock.semicircular)

def fockColumn (A : PolynomialDescriptor p) :
    Matrix (A.index ⊕ A.index) Unit (Fock.Operator k) :=
  operatorDoubledColumn (evalAlgebraMatrix A.u Fock.semicircular)
    (evalAlgebraMatrix A.v Fock.semicircular)

def fockResolvent (p : NCPolynomial k) (z : ℂ) : Fock.Operator k :=
  Ring.inverse (fockPolynomial p - z • 1)

/-- The explicit physical generalized resolvent, including its nonzero
auxiliary background term. -/
def fockInverse (A : PolynomialDescriptor p) (z : ℂ) :
    Matrix (Unit ⊕ (A.index ⊕ A.index)) (Unit ⊕ (A.index ⊕ A.index)) (Fock.Operator k) :=
  operatorSchurInverse A.fockColumn.conjTranspose A.fockColumn A.fockAuxiliaryInverse
    (Matrix.of (fun _ _ : Unit => fockResolvent p z))

def indexedSpectralConstant (A : PolynomialDescriptor p) (z : ℂ) :
    Matrix (Unit ⊕ (A.index ⊕ A.index)) (Unit ⊕ (A.index ⊕ A.index)) ℂ :=
  fun i j => A.indexedConstant i j - z *
    (if i = Sum.inl () ∧ j = Sum.inl () then 1 else 0)

/-- The same fixed coefficient pencil, evaluated at the Fock generators. -/
def fockPencil (A : PolynomialDescriptor p) (z : ℂ) :
    Matrix (Unit ⊕ (A.index ⊕ A.index)) (Unit ⊕ (A.index ⊕ A.index)) (Fock.Operator k) :=
  Fock.operatorPencil (A.indexedSpectralConstant z) A.indexedCoefficient

theorem fockPencil_eq_blocks (A : PolynomialDescriptor p) (z : ℂ) :
    A.fockPencil z = Matrix.fromBlocks (Matrix.of (fun _ _ : Unit => -(z • (1 : Fock.Operator k))))
      A.fockColumn.conjTranspose A.fockColumn A.fockAuxiliary := by
  refine Eq.trans ?_ (A.operator_pencil_eq_schur Fock.semicircular
    (fun r => Fock.semicircular_selfAdjoint r) z).symm
  apply Matrix.ext
  intro i j
  simp [fockPencil, Fock.operatorPencil, Fock.operatorTensor, indexedSpectralConstant,
    Matrix.sub_apply, Matrix.sum_apply, Algebra.algebraMap_eq_smul_one, sub_smul]

theorem fockAuxiliary_inverse (A : PolynomialDescriptor p) :
    A.fockAuxiliary * A.fockAuxiliaryInverse = 1 ∧
      A.fockAuxiliaryInverse * A.fockAuxiliary = 1 := by
  have h := A.operator_inverse Fock.semicircular
  exact operatorDoubledAuxiliary_inverse _ _ h.1 h.2

@[simp] theorem fockAuxiliaryInverse_hermitian (A : PolynomialDescriptor p) :
    A.fockAuxiliaryInverse.conjTranspose = A.fockAuxiliaryInverse := by
  simp [fockAuxiliaryInverse, operatorDoubledAuxiliaryInverse, Matrix.fromBlocks_conjTranspose]

theorem fock_schurComplement (A : PolynomialDescriptor p) (hp : SelfAdjointPolynomial p)
    (z : ℂ) :
    (Matrix.of (fun _ _ : Unit => -(z • (1 : Fock.Operator k)))) -
      A.fockColumn.conjTranspose * A.fockAuxiliaryInverse * A.fockColumn =
        fun _ _ : Unit => fockPolynomial p - z • 1 := by
  have h := (A.operator_selfAdjoint_schur hp Fock.semicircular
    (fun r => (Fock.semicircular_selfAdjoint r))).2.2.2
  change (-A.fockColumn.conjTranspose * A.fockAuxiliaryInverse * A.fockColumn) () () =
    fockPolynomial p at h
  apply Matrix.ext
  intro i j
  cases i; cases j
  simp only [Matrix.sub_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.of_apply] at h ⊢
  rw [← h]
  abel

/-- Both inverse identities hold at every nonreal spectral parameter. -/
theorem fockInverse_two_sided (A : PolynomialDescriptor p) (hp : SelfAdjointPolynomial p)
    (z : ℂ) (hz : z.im ≠ 0) :
    A.fockPencil z * A.fockInverse z = 1 ∧
      A.fockInverse z * A.fockPencil z = 1 := by
  have h := selfAdjoint_resolvent_inverse (fockPolynomial p)
    (fockPolynomial_selfAdjoint hp) z hz
  have hg₁ : ((Matrix.of (fun _ _ : Unit => -(z • (1 : Fock.Operator k)))) -
      A.fockColumn.conjTranspose * A.fockAuxiliaryInverse * A.fockColumn) *
        (Matrix.of (fun _ _ : Unit => fockResolvent p z)) = 1 := by
    rw [A.fock_schurComplement hp z]
    apply Matrix.ext
    intro i j
    simpa [Matrix.mul_apply, fockResolvent] using h.1
  have hg₂ : (Matrix.of (fun _ _ : Unit => fockResolvent p z)) *
      ((Matrix.of (fun _ _ : Unit => -(z • (1 : Fock.Operator k)))) -
        A.fockColumn.conjTranspose * A.fockAuxiliaryInverse * A.fockColumn) = 1 := by
    rw [A.fock_schurComplement hp z]
    apply Matrix.ext
    intro i j
    simpa [Matrix.mul_apply, fockResolvent] using h.2
  rw [A.fockPencil_eq_blocks]
  exact operatorSchurInverse_two_sided _ _ _ _ _ _
    A.fockAuxiliary_inverse.1 A.fockAuxiliary_inverse.2 hg₁ hg₂

/-- The actual scalar Stieltjes-transform entry of the generalized inverse. -/
@[simp] theorem fockInverse_physical_entry (A : PolynomialDescriptor p) (z : ℂ) :
    A.fockInverse z (Sum.inl ()) (Sum.inl ()) = fockResolvent p z := by
  exact congrArg (fun M : Matrix Unit Unit (Fock.Operator k) => M () ())
    (operatorSchurInverse_physical_block _ _ _ _)

/-- The physical matrix-valued branch is vacuum compression of that inverse. -/
def indexedFockM (A : PolynomialDescriptor p) (z : ℂ) :
    Matrix (Unit ⊕ (A.index ⊕ A.index)) (Unit ⊕ (A.index ⊕ A.index)) ℂ :=
  Fock.matrixExpectation (A.fockInverse z)

theorem indexedFockM_dyson (A : PolynomialDescriptor p) (hp : SelfAdjointPolynomial p)
    (z : ℂ) (hz : z.im ≠ 0) :
    (A.indexedFockM z)⁻¹ = A.indexedSpectralConstant z -
      ∑ r, A.indexedCoefficient r * A.indexedFockM z * A.indexedCoefficient r := by
  exact Fock.matrixExpectation_dyson _ _ _
    (A.fockInverse_two_sided hp z hz).2 (A.fockInverse_two_sided hp z hz).1

theorem indexedFockM_det_ne_zero (A : PolynomialDescriptor p) (hp : SelfAdjointPolynomial p)
    (z : ℂ) (hz : z.im ≠ 0) : (A.indexedFockM z).det ≠ 0 :=
  Fock.matrixExpectation_det_ne_zero _ _ _
    (A.fockInverse_two_sided hp z hz).2 (A.fockInverse_two_sided hp z hz).1

end PolynomialDescriptor
end PolynomialWigner
