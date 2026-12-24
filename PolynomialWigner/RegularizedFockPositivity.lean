import PolynomialWigner.RegularizedFockDyson
import PolynomialWigner.FockDiagonalPositivity
import PolynomialWigner.DysonImaginaryIdentity

/-! Strict Herglotz positivity of the actual regularized Fock Dyson branch. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
namespace PolynomialWigner.Pencil
variable {k d : ℕ} (L : Pencil k d)

theorem regularizedOperatorPencil_adjoint_difference (z : ℂ) (u : ℝ) :
    (L.regularizedOperatorPencil z u).conjTranspose-L.regularizedOperatorPencil z u =
      (2*Complex.I) • Matrix.diagonal (fun i =>
        (L.regularizedWeight z u i : ℂ) • (1 : Fock.Operator k)) := by
  have hW : (Matrix.diagonal (fun i => (L.regularizedWeight z u i : ℂ) •
      (1 : Fock.Operator k))).conjTranspose =
      Matrix.diagonal (fun i => (L.regularizedWeight z u i : ℂ) • (1 : Fock.Operator k)) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i=j <;> simp [Matrix.conjTranspose_apply,Matrix.diagonal_apply,hij,eq_comm]
  rw [L.regularizedOperatorPencil_eq,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul,L.real_operatorPencil_hermitian,hW]
  simp only [Complex.star_def,Complex.conj_I,neg_smul]
  module

theorem regularizedM_imaginary_posSemidef {z : ℂ} {u : ℝ}
    (hz : 0 ≤ z.im) (hu : 0 < u) : (hermitianImag (L.regularizedM z u)).PosSemidef :=
  Fock.matrixExpectation_diagonal_imaginary_posSemidef _ _ _
    (fun i => (L.regularizedWeight_pos hz hu i).le)
    (L.regularizedOperatorInverse_two_sided hz hu).2
    (L.regularizedOperatorPencil_adjoint_difference z u)

theorem regularizedWeight_diagonal (z : ℂ) (u : ℝ) :
    Matrix.diagonal (fun i => (L.regularizedWeight z u i : ℂ)) =
      (u : ℂ) • (1 : InternalMatrix d)+(z.im : ℂ) • distinguished d := by
  apply Matrix.ext
  intro i j
  by_cases hij : i=j
  · subst j
    by_cases hi : i=0 <;>
      simp [regularizedWeight,distinguished,Matrix.diagonal_apply,Matrix.one_apply,hi]
  · have hnot : ¬(i=0 ∧ j=0) := by rintro ⟨rfl,rfl⟩; exact hij rfl
    simp [regularizedWeight,distinguished,Matrix.diagonal_apply,Matrix.one_apply,hij,hnot]

theorem regularizedConstant_adjoint_difference (z : ℂ) (u : ℝ) :
    (L.regularizedConstant z u).conjTranspose-L.regularizedConstant z u =
      (2*Complex.I) • Matrix.diagonal (fun i => (L.regularizedWeight z u i : ℂ)) := by
  have hc : z-star z=2*Complex.I*(z.im : ℂ) := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,mul_comm,mul_left_comm,mul_assoc]
      using Complex.sub_conj z
  rw [L.regularizedWeight_diagonal]
  simp only [regularizedConstant,constant,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul,L.hermitian₀,distinguished_hermitian.eq,
    Matrix.conjTranspose_one,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
  have he : (z-star z) • distinguished d =
      (2*Complex.I*(z.im : ℂ)) • distinguished d := congrArg (fun c => c • distinguished d) hc
  simp only [sub_smul] at he
  match_scalars
  all_goals try simp only [←Complex.star_def]
  all_goals try ring
  all_goals linear_combination hc

theorem regularizedConstant_negative_imaginary (z : ℂ) (u : ℝ) :
    -hermitianImag (L.regularizedConstant z u) =
      Matrix.diagonal (fun i => (L.regularizedWeight z u i : ℂ)) := by
  have h := L.regularizedConstant_adjoint_difference z u
  have he : L.regularizedConstant z u-(L.regularizedConstant z u).conjTranspose =
      -((2*Complex.I) • Matrix.diagonal (fun i => (L.regularizedWeight z u i : ℂ))) := by
    rw [←h]
    abel
  rw [hermitianImag,he,smul_neg,neg_neg,smul_smul,
    inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero),one_smul]

theorem regularizedConstant_negative_imaginary_posDef {z : ℂ} {u : ℝ}
    (hz : 0 ≤ z.im) (hu : 0 < u) : (-hermitianImag (L.regularizedConstant z u)).PosDef := by
  rw [L.regularizedConstant_negative_imaginary]
  apply Matrix.PosDef.diagonal
  intro i
  exact Complex.zero_lt_real.mpr (L.regularizedWeight_pos hz hu i)

theorem regularizedM_imaginary_posDef {z : ℂ} {u : ℝ}
    (hz : 0 ≤ z.im) (hu : 0 < u) : (hermitianImag (L.regularizedM z u)).PosDef := by
  apply L.dyson_imaginary_posDef (L.regularizedConstant z u) (L.regularizedM z u)
  · rw [←L.regularizedM_dyson hz hu]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (L.regularizedM_det_ne_zero hz hu))
  · exact L.regularizedConstant_negative_imaginary_posDef hz hu
  · exact L.regularizedM_imaginary_posSemidef hz hu

end PolynomialWigner.Pencil
