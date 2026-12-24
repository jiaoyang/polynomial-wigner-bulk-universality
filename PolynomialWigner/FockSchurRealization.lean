import PolynomialWigner.PhysicalFockBounds

/-! A reusable physical-branch construction from concrete algebraic operator
Schur data.  This interface accommodates both the doubled descriptor and the
canonical minimal pencil.  All analytic and Dyson conclusions are derived. -/
noncomputable section
open scoped BigOperators Topology ComplexConjugate
open Filter
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
namespace PolynomialWigner
variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Algebraic Schur data evaluated on the concrete Fock space.  The fields
assert polynomial linearization identities, not properties of a Dyson branch. -/
structure FockSchurRealization (L : Pencil k (Fintype.card ι)) where
  polynomial : Fock.Operator k
  polynomial_selfAdjoint : IsSelfAdjoint polynomial
  diagonal : Fock.Operator k
  auxiliary : Matrix ι ι (Fock.Operator k)
  auxiliaryInverse : Matrix ι ι (Fock.Operator k)
  column : Matrix ι Unit (Fock.Operator k)
  auxiliary_hermitian : auxiliary.conjTranspose = auxiliary
  auxiliary_mul_inverse : auxiliary * auxiliaryInverse = 1
  inverse_mul_auxiliary : auxiliaryInverse * auxiliary = 1
  schur : diagonal - (column.conjTranspose * auxiliaryInverse * column) () () = polynomial
  pencil_eq : ∀ z : ℂ, Fock.operatorPencil (L.constant z) L.K =
    (Matrix.fromBlocks (fun _ _ : Unit => diagonal - z • 1)
      column.conjTranspose column auxiliary).submatrix
        (distinguishedIndexEquiv ι).symm (distinguishedIndexEquiv ι).symm

namespace FockSchurRealization
variable {L : Pencil k (Fintype.card ι)} (S : FockSchurRealization (ι := ι) L)

/-- The actual bounded scalar operator resolvent. -/
def resolvent (z : ℂ) : Fock.Operator k := Ring.inverse (S.polynomial - z • 1)

/-- The generalized inverse in its physical/auxiliary block coordinates. -/
def blockInverse (z : ℂ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) (Fock.Operator k) :=
  operatorSchurInverse S.column.conjTranspose S.column S.auxiliaryInverse
    (Matrix.of (fun _ _ : Unit => S.resolvent z))

/-- The generalized inverse with the finite indexing used by `Pencil`. -/
def operatorInverse (z : ℂ) : Matrix (Fin (Fintype.card ι + 1))
    (Fin (Fintype.card ι + 1)) (Fock.Operator k) :=
  (S.blockInverse z).submatrix (distinguishedIndexEquiv ι).symm
    (distinguishedIndexEquiv ι).symm

/-- The physical matrix obtained by vacuum compression. -/
def M (z : ℂ) : InternalMatrix (Fintype.card ι) := Fock.matrixExpectation (S.operatorInverse z)

theorem auxiliaryInverse_hermitian : S.auxiliaryInverse.conjTranspose = S.auxiliaryInverse := by
  have h : S.auxiliaryInverse.conjTranspose * S.auxiliary = 1 := by
    simpa only [Matrix.conjTranspose_mul, S.auxiliary_hermitian,
      Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose S.auxiliary_mul_inverse
  calc
    S.auxiliaryInverse.conjTranspose = S.auxiliaryInverse.conjTranspose *
        (S.auxiliary * S.auxiliaryInverse) := by rw [S.auxiliary_mul_inverse]; simp
    _ = (S.auxiliaryInverse.conjTranspose * S.auxiliary) * S.auxiliaryInverse := by
      rw [Matrix.mul_assoc]
    _ = S.auxiliaryInverse := by rw [h]; simp

theorem blockInverse_two_sided (z : ℂ) (hz : z.im ≠ 0) :
    Matrix.fromBlocks (fun _ _ : Unit => S.diagonal - z • 1)
      S.column.conjTranspose S.column S.auxiliary * S.blockInverse z = 1 ∧
    S.blockInverse z * Matrix.fromBlocks (fun _ _ : Unit => S.diagonal - z • 1)
      S.column.conjTranspose S.column S.auxiliary = 1 := by
  have hs : Matrix.of (fun _ _ : Unit => S.diagonal - z • 1) -
      S.column.conjTranspose * S.auxiliaryInverse * S.column =
      Matrix.of (fun _ _ : Unit => S.polynomial - z • 1) := by
    apply Matrix.ext
    intro i j
    cases i; cases j
    simp only [Matrix.sub_apply, Matrix.of_apply]
    rw [← S.schur]
    abel
  have h := selfAdjoint_resolvent_inverse S.polynomial S.polynomial_selfAdjoint z hz
  apply operatorSchurInverse_two_sided _ _ _ _ _ _
    S.auxiliary_mul_inverse S.inverse_mul_auxiliary
  · change (Matrix.of (fun _ _ : Unit => S.diagonal - z • 1) -
      S.column.conjTranspose * S.auxiliaryInverse * S.column) *
      Matrix.of (fun _ _ : Unit => S.resolvent z) = 1
    rw [hs]
    apply Matrix.ext
    intro i j
    simpa [Matrix.mul_apply, resolvent] using h.1
  · change Matrix.of (fun _ _ : Unit => S.resolvent z) *
      (Matrix.of (fun _ _ : Unit => S.diagonal - z • 1) -
        S.column.conjTranspose * S.auxiliaryInverse * S.column) = 1
    rw [hs]
    apply Matrix.ext
    intro i j
    simpa [Matrix.mul_apply, resolvent] using h.2

theorem operatorInverse_two_sided (z : ℂ) (hz : z.im ≠ 0) :
    Fock.operatorPencil (L.constant z) L.K * S.operatorInverse z = 1 ∧
      S.operatorInverse z * Fock.operatorPencil (L.constant z) L.K = 1 := by
  have h := S.blockInverse_two_sided z hz
  rw [S.pencil_eq, operatorInverse]
  constructor <;> rw [Matrix.submatrix_mul_equiv]
  · rw [h.1]; simp
  · rw [h.2]; simp

theorem M_dyson (z : ℂ) (hz : z.im ≠ 0) :
    (S.M z)⁻¹ = L.constant z - L.variance (S.M z) :=
  Fock.matrixExpectation_dyson _ _ _
    (S.operatorInverse_two_sided z hz).2 (S.operatorInverse_two_sided z hz).1

theorem M_det_ne_zero (z : ℂ) (hz : z.im ≠ 0) : (S.M z).det ≠ 0 :=
  Fock.matrixExpectation_det_ne_zero _ _ _
    (S.operatorInverse_two_sided z hz).2 (S.operatorInverse_two_sided z hz).1

theorem blockInverse_reflection (z : ℂ) :
    S.blockInverse (star z) = (S.blockInverse z).conjTranspose := by
  have hg : (Matrix.of (fun _ _ : Unit => S.resolvent z)).conjTranspose =
      Matrix.of (fun _ _ : Unit => S.resolvent (star z)) := by
    apply Matrix.ext
    intro i j
    exact (selfAdjoint_resolvent_reflection _ S.polynomial_selfAdjoint z).symm
  simp only [blockInverse, operatorSchurInverse_blocks, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, S.auxiliaryInverse_hermitian]
  change Matrix.fromBlocks (Matrix.of (fun _ _ : Unit => S.resolvent (star z))) _ _ _ = _
  rw [← hg]
  simp only [Matrix.mul_assoc]

theorem M_reflection (z : ℂ) : S.M (star z) = (S.M z).conjTranspose := by
  simp only [M, operatorInverse, S.blockInverse_reflection,
    ← Matrix.conjTranspose_submatrix, Fock.matrixExpectation_conjTranspose]

/-- The physical branch for this concrete Schur realization. -/
def dysonData : DysonData L where
  M := S.M
  invertible := S.M_det_ne_zero
  dyson := S.M_dyson
  reflection := S.M_reflection

@[simp] theorem physical_entry (z : ℂ) : S.M z 0 0 = Fock.expectation (S.resolvent z) := by
  change Fock.expectation (S.blockInverse z (Sum.inl ()) (Sum.inl ())) = _
  exact congrArg Fock.expectation (congrArg (fun B : Matrix Unit Unit (Fock.Operator k) => B () ())
    (operatorSchurInverse_physical_block _ _ _ _))

theorem analyticAt_blockInverse_entry (z : ℂ) (hz : z.im ≠ 0) (i j : Unit ⊕ ι) :
    AnalyticAt ℂ (fun w => S.blockInverse w i j) z := by
  let U : Matrix (Unit ⊕ ι) (Unit ⊕ ι) (Fock.Operator k) :=
    Matrix.fromBlocks 1 0 (-(S.auxiliaryInverse * S.column)) 1
  let V : Matrix (Unit ⊕ ι) (Unit ⊕ ι) (Fock.Operator k) :=
    Matrix.fromBlocks 1 (-(S.column.conjTranspose * S.auxiliaryInverse)) 0 1
  let T : ℂ → Matrix (Unit ⊕ ι) (Unit ⊕ ι) (Fock.Operator k) :=
    fun w => Matrix.fromBlocks (fun _ _ : Unit => S.resolvent w) 0 0 S.auxiliaryInverse
  have hT : ∀ a b, AnalyticAt ℂ (fun w => T w a b) z := by
    intro a b
    rcases a with a | a <;> rcases b with b | b
    · exact analyticAt_selfAdjoint_resolvent _ S.polynomial_selfAdjoint z hz
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
  change AnalyticAt ℂ (fun w => (U * T w * V) i j) z
  apply PolynomialDescriptor.analyticAt_operator_matrix_mul
  · intro a b
    exact PolynomialDescriptor.analyticAt_operator_matrix_mul (fun _ => U) T
      (fun _ _ => analyticAt_const) hT a b
  · intro _ _
    exact analyticAt_const

theorem analyticAt_M (z : ℂ) (hz : z.im ≠ 0) : AnalyticAt ℂ S.M z := by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  exact (Fock.expectation.analyticAt _).comp (S.analyticAt_blockInverse_entry z hz _ _)

theorem upperHolomorphic : UpperHolomorphic S.dysonData := by
  intro z hz
  exact (S.analyticAt_M z (ne_of_gt hz)).differentiableAt

end FockSchurRealization
end PolynomialWigner
