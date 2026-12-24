import PolynomialWigner.PhysicalFockRegularity

/-! Positivity and the actual auxiliary limit at infinity of the constructed
physical Fock branch.  The limit includes the nonzero auxiliary background. -/
noncomputable section
open scoped BigOperators Topology ComplexConjugate ComplexOrder
open Filter
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
namespace PolynomialWigner
namespace PolynomialDescriptor
variable {k : ℕ} {p : NCPolynomial k}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The operator pencil has exactly the imaginary part prescribed by its
single distinguished spectral coordinate. -/
theorem fockPencil_adjoint_difference (A : PolynomialDescriptor p) (z : ℂ) :
    (A.fockPencil z).conjTranspose - A.fockPencil z =
      (2 * Complex.I * (z.im : ℂ)) • Fock.physicalProjection (Sum.inl ()) := by
  rw [A.fockPencil_eq_blocks]
  have hD : A.fockAuxiliary.conjTranspose = A.fockAuxiliary :=
    operatorDoubledAuxiliary_hermitian _
  rw [Matrix.fromBlocks_conjTranspose, hD, Matrix.conjTranspose_conjTranspose]
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · cases i; cases j
    simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.conjTranspose_apply,
      Matrix.of_apply, star_neg, star_smul, star_one, Matrix.smul_apply,
      Fock.physicalProjection, Matrix.diagonal_apply_eq, if_pos rfl]
    have hc : z - star z = 2 * Complex.I * (z.im : ℂ) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm, mul_left_comm,
        mul_assoc] using Complex.sub_conj z
    rw [← hc, sub_smul]
    simp only [sub_neg_eq_add, sub_eq_add_neg, add_comm, neg_neg, if_true]
  · simp [Fock.physicalProjection, Matrix.diagonal_apply]
  · simp [Fock.physicalProjection, Matrix.diagonal_apply]
  · simp [Fock.physicalProjection, Matrix.diagonal_apply]

/-- Matrix-valued Herglotz positivity of the actual physical branch. -/
theorem indexedFockM_imaginary_posSemidef (A : PolynomialDescriptor p)
    (hp : SelfAdjointPolynomial p) (z : ℂ) (hz : 0 < z.im) :
    (hermitianImag (A.indexedFockM z)).PosSemidef :=
  Fock.matrixExpectation_imaginary_posSemidef (A.fockPencil z) (A.fockInverse z)
    (Sum.inl ()) z.im hz.le (A.fockInverse_two_sided hp z (ne_of_gt hz)).2
      (A.fockPencil_adjoint_difference z)

theorem physicalDysonData_imaginary_posSemidef (A : PolynomialDescriptor p)
    (hp : SelfAdjointPolynomial p) (z : ℂ) (hz : 0 < z.im) :
    (hermitianImag ((A.physicalDysonData hp).M z)).PosSemidef := by
  have h := (A.indexedFockM_imaginary_posSemidef hp z hz).submatrix
    (distinguishedIndexEquiv (A.index ⊕ A.index)).symm
  convert h using 1

/-- The physical scalar entry has strictly positive imaginary part. -/
theorem physicalDysonData_physical_entry_im_pos (A : PolynomialDescriptor p)
    (hp : SelfAdjointPolynomial p) (z : ℂ) (hz : 0 < z.im) :
    0 < ((A.physicalDysonData hp).M z 0 0).im := by
  rw [A.physicalDysonData_physical_entry hp z, Fock.expectation_eq_inner]
  apply selfAdjoint_resolvent_inner_im_pos _ (fockPolynomial_selfAdjoint hp) z hz
  intro hv
  have hn := Fock.norm_vacuum (k := k)
  rw [hv, norm_zero] at hn
  exact zero_ne_one hn

/-- The actual nonzero auxiliary background of the generalized inverse. -/
def fockInverseLimit (A : PolynomialDescriptor p) :
    Matrix (Unit ⊕ (A.index ⊕ A.index)) (Unit ⊕ (A.index ⊕ A.index)) (Fock.Operator k) :=
  Matrix.fromBlocks 0 0 0 A.fockAuxiliaryInverse

theorem tendsto_operator_matrix_mul {l m n : Type*} [Fintype m]
    (F : ℂ → Matrix l m (Fock.Operator k)) (G : ℂ → Matrix m n (Fock.Operator k))
    (F₀ : Matrix l m (Fock.Operator k)) (G₀ : Matrix m n (Fock.Operator k))
    (hF : ∀ i j, Tendsto (fun w => F w i j) (cocompact ℂ) (𝓝 (F₀ i j)))
    (hG : ∀ i j, Tendsto (fun w => G w i j) (cocompact ℂ) (𝓝 (G₀ i j))) (i : l) (j : n) :
    Tendsto (fun w => (F w * G w) i j) (cocompact ℂ) (𝓝 ((F₀ * G₀) i j)) := by
  simpa only [Matrix.mul_apply] using
    tendsto_finset_sum Finset.univ (fun a _ => (hF i a).mul (hG a j))

/-- The generalized inverse converges to its polynomial auxiliary background,
using decay of the actual bounded selfadjoint polynomial resolvent. -/
theorem tendsto_fockInverse (A : PolynomialDescriptor p) :
    Tendsto A.fockInverse (cocompact ℂ) (𝓝 A.fockInverseLimit) := by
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
  have hT : ∀ a b, Tendsto (fun w => T w a b) (cocompact ℂ) (𝓝 (A.fockInverseLimit a b)) := by
    intro a b
    rcases a with a | a <;> rcases b with b | b
    · exact selfAdjoint_resolvent_tendsto_zero _
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have hlim : U * A.fockInverseLimit * V = A.fockInverseLimit := by
    simp [U, V, fockInverseLimit, Matrix.fromBlocks_multiply]
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h := tendsto_operator_matrix_mul (fun w => U * T w) (fun _ => V)
    (U * A.fockInverseLimit) V
    (fun a b => tendsto_operator_matrix_mul (fun _ => U) T U A.fockInverseLimit
      (fun _ _ => tendsto_const_nhds) hT a b) (fun _ _ => tendsto_const_nhds) i j
  rw [hlim] at h
  exact h

/-- The auxiliary limit of the compressed physical matrix. -/
def indexedFockLimit (A : PolynomialDescriptor p) := Fock.matrixExpectation A.fockInverseLimit

def fockLimit (A : PolynomialDescriptor p) : InternalMatrix (Fintype.card (A.index ⊕ A.index)) :=
  A.indexedFockLimit.submatrix (distinguishedIndexEquiv (A.index ⊕ A.index)).symm
    (distinguishedIndexEquiv (A.index ⊕ A.index)).symm

theorem tendsto_indexedFockM (A : PolynomialDescriptor p) :
    Tendsto A.indexedFockM (cocompact ℂ) (𝓝 A.indexedFockLimit) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact Fock.expectation.continuous.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp A.tendsto_fockInverse i) j)

theorem tendsto_physicalDysonData (A : PolynomialDescriptor p) (hp : SelfAdjointPolynomial p) :
    Tendsto (A.physicalDysonData hp).M (cocompact ℂ) (𝓝 A.fockLimit) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp A.tendsto_indexedFockM _) _

theorem fockLimit_hermitian (A : PolynomialDescriptor p) :
    A.fockLimit.conjTranspose = A.fockLimit := by
  have hB : A.fockInverseLimit.conjTranspose = A.fockInverseLimit := by
    simp [fockInverseLimit, Matrix.fromBlocks_conjTranspose]
  have hM : A.indexedFockLimit.conjTranspose = A.indexedFockLimit := by
    rw [indexedFockLimit, ← Fock.matrixExpectation_conjTranspose, hB]
  simp only [fockLimit, Matrix.conjTranspose_submatrix, hM]

end PolynomialDescriptor
end PolynomialWigner
