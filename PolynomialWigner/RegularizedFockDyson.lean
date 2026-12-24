import PolynomialWigner.PositiveDiagonalOperatorInverse
import PolynomialWigner.FockSchurBounds

/-! The regularization `zJ + iuI` is constructed from an actual bounded
operator inverse on full Fock space. In particular, the regularized Dyson
equation and invertibility of its vacuum compression are conclusions. -/
noncomputable section
open scoped BigOperators ComplexOrder
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace PolynomialWigner
namespace Pencil
variable {k d : ℕ} (L : Pencil k d)

def regularizedConstant (z : ℂ) (u : ℝ) : InternalMatrix d :=
  L.constant z - ((u : ℂ)*Complex.I) • 1

def regularizedOperatorPencil (z : ℂ) (u : ℝ) :
    Matrix (Fin (d+1)) (Fin (d+1)) (Fock.Operator k) :=
  Fock.operatorPencil (L.regularizedConstant z u) L.K

def regularizedOperatorInverse (z : ℂ) (u : ℝ) :
    Matrix (Fin (d+1)) (Fin (d+1)) (Fock.Operator k) :=
  Ring.inverse (L.regularizedOperatorPencil z u)

def regularizedM (z : ℂ) (u : ℝ) : InternalMatrix d :=
  Fock.matrixExpectation (L.regularizedOperatorInverse z u)

def regularizedWeight (_L : Pencil k d) (z : ℂ) (u : ℝ) (i : Fin (d+1)) : ℝ :=
  u + if i=0 then z.im else 0

theorem regularizedWeight_pos {z : ℂ} {u : ℝ} (hz : 0 ≤ z.im) (hu : 0 < u)
    (i : Fin (d+1)) : 0 < L.regularizedWeight z u i := by
  dsimp [regularizedWeight]
  split_ifs <;> linarith

theorem real_operatorPencil_hermitian (E : ℝ) :
    (Fock.operatorPencil (L.constant (E : ℂ)) L.K).conjTranspose =
      Fock.operatorPencil (L.constant (E : ℂ)) L.K := by
  have h := Fock.operatorPencil_adjoint_difference L (E : ℂ)
  simp only [Complex.ofReal_im,Complex.ofReal_zero,mul_zero,zero_smul] at h
  exact sub_eq_zero.mp h

theorem regularizedOperatorPencil_eq (z : ℂ) (u : ℝ) :
    L.regularizedOperatorPencil z u =
      Fock.operatorPencil (L.constant (z.re : ℂ)) L.K -
        Complex.I • Matrix.diagonal (fun i =>
          (L.regularizedWeight z u i : ℂ) • (1 : Fock.Operator k)) := by
  apply Matrix.ext
  intro i j
  simp only [regularizedOperatorPencil,Fock.operatorPencil,Fock.operatorTensor_apply,
    Matrix.sub_apply,regularizedConstant,constant,Matrix.smul_apply]
  by_cases hij : i=j
  · subst j
    by_cases hi : i=0
    · subst i
      simp only [distinguished,Matrix.one_apply_eq,Matrix.diagonal_apply_eq,regularizedWeight,
        if_pos rfl,and_self,if_true,smul_eq_mul,mul_one,Complex.ofReal_add]
      rw [←Complex.re_add_im z]
      simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
        mul_one,zero_add,add_zero,sub_zero]
      module
    · simp only [distinguished,Matrix.one_apply_eq,Matrix.diagonal_apply_eq,regularizedWeight,
        hi,and_self,if_false,smul_eq_mul,mul_one,mul_zero,sub_zero,add_zero]
      module
  · have hnot : ¬(i=0 ∧ j=0) := by rintro ⟨rfl,rfl⟩; exact hij rfl
    simp only [distinguished,if_neg hnot,Matrix.one_apply_ne hij,
      Matrix.diagonal_apply_ne _ hij,smul_eq_mul,mul_zero,sub_zero,smul_zero]

theorem regularizedOperatorPencil_isUnit {z : ℂ} {u : ℝ}
    (hz : 0 ≤ z.im) (hu : 0 < u) : IsUnit (L.regularizedOperatorPencil z u) := by
  rw [L.regularizedOperatorPencil_eq]
  exact HilbertOperatorMatrix.isUnit_sub_positive_diagonal (H:=Fock.Space k) _
    (L.real_operatorPencil_hermitian _) _ (L.regularizedWeight_pos hz hu)

theorem regularizedOperatorInverse_two_sided {z : ℂ} {u : ℝ}
    (hz : 0 ≤ z.im) (hu : 0 < u) :
    L.regularizedOperatorPencil z u * L.regularizedOperatorInverse z u = 1 ∧
      L.regularizedOperatorInverse z u * L.regularizedOperatorPencil z u = 1 := by
  have h := L.regularizedOperatorPencil_isUnit hz hu
  exact ⟨Ring.mul_inverse_cancel _ h,Ring.inverse_mul_cancel _ h⟩

theorem regularizedM_det_ne_zero {z : ℂ} {u : ℝ} (hz : 0 ≤ z.im) (hu : 0 < u) :
    (L.regularizedM z u).det ≠ 0 := by
  obtain ⟨hr,hl⟩ := L.regularizedOperatorInverse_two_sided hz hu
  exact Fock.matrixExpectation_det_ne_zero _ _ _ hl hr

theorem regularizedM_dyson {z : ℂ} {u : ℝ} (hz : 0 ≤ z.im) (hu : 0 < u) :
    (L.regularizedM z u)⁻¹ = L.regularizedConstant z u - L.variance (L.regularizedM z u) := by
  obtain ⟨hr,hl⟩ := L.regularizedOperatorInverse_two_sided hz hu
  exact Fock.matrixExpectation_dyson _ _ _ hl hr

end Pencil
end PolynomialWigner
