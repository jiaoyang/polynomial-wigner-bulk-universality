import PolynomialWigner.FockSchurRealization

/-! Positivity and the true auxiliary limit of every concrete Fock Schur
realization, including the canonical minimal pencil. -/
noncomputable section
open scoped BigOperators Topology ComplexConjugate ComplexOrder
open Filter
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

namespace Fock
variable {k d : ℕ}

theorem operatorPencil_adjoint_difference (L : Pencil k d) (z : ℂ) :
    (operatorPencil (L.constant z) L.K).conjTranspose - operatorPencil (L.constant z) L.K =
      (2 * Complex.I * (z.im : ℂ)) • physicalProjection (0 : Fin (d + 1)) := by
  have h₀ (i j) : star (L.K₀ j i) = L.K₀ i j :=
    congrArg (fun B => B i j) L.hermitian₀
  have hK (r : Fin k) (i j) : star (L.K r j i) = L.K r i j :=
    congrArg (fun B => B i j) (L.hermitian r)
  have hS (r : Fin k) : star (semicircular r) = semicircular r := semicircular_selfAdjoint r
  have hc : z - star z = 2 * Complex.I * (z.im : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm, mul_left_comm,
      mul_assoc] using Complex.sub_conj z
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, operatorPencil,
    Matrix.sub_apply, operatorTensor_apply, Matrix.sum_apply, star_sub,
    star_smul, star_one, star_sum, hS, Pencil.constant,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, star_sub, star_mul,
    h₀, hK]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst i; subst j
    simp only [distinguished, and_self, if_pos rfl, mul_one, star_one,
      Matrix.smul_apply, physicalProjection, Matrix.diagonal_apply_eq, if_pos rfl]
    simp only [if_true, star_one, mul_one]
    rw [← hc, sub_smul]
    module
  · simp [distinguished, hi, hj, physicalProjection, Matrix.diagonal_apply, hS, eq_comm]
  · simp [distinguished, hi, hj, physicalProjection, Matrix.diagonal_apply, hS, eq_comm]
  · simp [distinguished, hi, hj, physicalProjection, Matrix.diagonal_apply, hS, eq_comm]

end Fock

namespace FockSchurRealization
variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Pencil k (Fintype.card ι)} (S : FockSchurRealization (ι := ι) L)

theorem imaginary_posSemidef (z : ℂ) (hz : 0 < z.im) :
    (hermitianImag (S.M z)).PosSemidef :=
  Fock.matrixExpectation_imaginary_posSemidef _ _ 0 z.im hz.le
    (S.operatorInverse_two_sided z (ne_of_gt hz)).2 (Fock.operatorPencil_adjoint_difference L z)

theorem physical_entry_im_pos (z : ℂ) (hz : 0 < z.im) : 0 < (S.M z 0 0).im := by
  rw [S.physical_entry z, Fock.expectation_eq_inner]
  apply selfAdjoint_resolvent_inner_im_pos _ S.polynomial_selfAdjoint z hz
  intro hv
  have hn := Fock.norm_vacuum (k := k)
  rw [hv, norm_zero] at hn
  exact zero_ne_one hn

/-- The actual auxiliary operator background. -/
def blockLimit : Matrix (Unit ⊕ ι) (Unit ⊕ ι) (Fock.Operator k) :=
  Matrix.fromBlocks 0 0 0 S.auxiliaryInverse

/-- Its vacuum compression, in the numbering of the fixed pencil. -/
def limit : InternalMatrix (Fintype.card ι) :=
  Fock.matrixExpectation (S.blockLimit.submatrix (distinguishedIndexEquiv ι).symm
    (distinguishedIndexEquiv ι).symm)

theorem tendsto_blockInverse : Tendsto S.blockInverse (cocompact ℂ) (𝓝 S.blockLimit) := by
  let U : Matrix (Unit ⊕ ι) (Unit ⊕ ι) (Fock.Operator k) :=
    Matrix.fromBlocks 1 0 (-(S.auxiliaryInverse * S.column)) 1
  let V : Matrix (Unit ⊕ ι) (Unit ⊕ ι) (Fock.Operator k) :=
    Matrix.fromBlocks 1 (-(S.column.conjTranspose * S.auxiliaryInverse)) 0 1
  let T : ℂ → Matrix (Unit ⊕ ι) (Unit ⊕ ι) (Fock.Operator k) :=
    fun w => Matrix.fromBlocks (fun _ _ : Unit => S.resolvent w) 0 0 S.auxiliaryInverse
  have hT : ∀ a b, Tendsto (fun w => T w a b) (cocompact ℂ) (𝓝 (S.blockLimit a b)) := by
    intro a b
    rcases a with a | a <;> rcases b with b | b
    · exact selfAdjoint_resolvent_tendsto_zero _
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have hlim : U * S.blockLimit * V = S.blockLimit := by
    simp [U, V, blockLimit, Matrix.fromBlocks_multiply]
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h := PolynomialDescriptor.tendsto_operator_matrix_mul (fun w => U * T w) (fun _ => V)
    (U * S.blockLimit) V
    (fun a b => PolynomialDescriptor.tendsto_operator_matrix_mul (fun _ => U) T U S.blockLimit
      (fun _ _ => tendsto_const_nhds) hT a b) (fun _ _ => tendsto_const_nhds) i j
  rw [hlim] at h
  exact h

theorem tendsto_M : Tendsto S.M (cocompact ℂ) (𝓝 S.limit) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact Fock.expectation.continuous.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp S.tendsto_blockInverse _) _)

theorem limit_hermitian : S.limit.conjTranspose = S.limit := by
  have hB : S.blockLimit.conjTranspose = S.blockLimit := by
    simp [blockLimit, Matrix.fromBlocks_conjTranspose, S.auxiliaryInverse_hermitian]
  rw [limit, ← Fock.matrixExpectation_conjTranspose, Matrix.conjTranspose_submatrix, hB]

end FockSchurRealization
end PolynomialWigner
