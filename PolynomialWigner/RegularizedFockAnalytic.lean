import PolynomialWigner.RegularizedFockContinuity

/-! Holomorphy of the actual regularized physical branch, including open
neighborhoods of real spectral parameters when the damping is positive. -/
noncomputable section
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace PolynomialWigner
namespace Pencil
variable {k d : ℕ} (L : Pencil k d)

theorem operatorTensor_distinguished :
    Fock.operatorTensor (distinguished d) (1 : Fock.Operator k)=
      Fock.physicalProjection (0 : Fin (d+1)) := by
  apply Matrix.ext
  intro i j
  by_cases hi : i=0 <;> by_cases hj : j=0 <;>
    simp [Fock.operatorTensor,distinguished,Fock.physicalProjection,
      Matrix.diagonal_apply,hi,hj,eq_comm]

theorem regularizedOperatorPencil_affine (z : ℂ) (u : ℝ) :
    L.regularizedOperatorPencil z u=L.regularizedOperatorPencil 0 u-
      z • Fock.physicalProjection (0 : Fin (d+1)) := by
  rw [←operatorTensor_distinguished (k:=k)]
  apply Matrix.ext
  intro i j
  simp only [regularizedOperatorPencil,Fock.operatorPencil,Fock.operatorTensor_apply,
    Matrix.sub_apply,regularizedConstant,constant,Matrix.smul_apply,zero_smul,sub_zero]
  simp only [smul_eq_mul]
  module

section OperatorNorm
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [local instance] regularizedFockRowComplete regularizedFockMatrixComplete

/-- A fixed scalar vacuum entry is a continuous linear functional on the
actual operator-matrix Banach algebra. -/
def regularizedEntryExpectation (i j : Fin (d+1)) :
    Matrix (Fin (d+1)) (Fin (d+1)) (Fock.Operator k) →L[ℂ] ℂ where
  toFun R := Fock.expectation (R i j)
  map_add' R T := by simp
  map_smul' c R := by simp
  cont := Fock.expectation.continuous.comp ((continuous_apply j).comp (continuous_apply i))

theorem analyticAt_regularizedOperatorInverse {z : ℂ} {u : ℝ}
    (hz : 0 ≤ z.im) (hu : 0 < u) :
    AnalyticAt ℂ (fun w => L.regularizedOperatorInverse w u) z := by
  have hunit := L.regularizedOperatorPencil_isUnit hz hu
  have hi : AnalyticAt ℂ Ring.inverse (L.regularizedOperatorPencil z u) := by
    simpa only [hunit.unit_spec] using analyticAt_inverse (𝕜:=ℂ) hunit.unit
  have hf : AnalyticAt ℂ (fun w => L.regularizedOperatorPencil w u) z := by
    rw [show (fun w : ℂ => L.regularizedOperatorPencil w u)=
        (fun w => L.regularizedOperatorPencil 0 u-w • Fock.physicalProjection 0) from
      funext (fun w => L.regularizedOperatorPencil_affine w u)]
    apply AnalyticAt.sub analyticAt_const
    exact (analyticAt_id (𝕜:=ℂ) (E:=ℂ)).smul
      (analyticAt_const (v:=Fock.physicalProjection (k:=k) (0 : Fin (d+1))))
  exact hi.comp (f:=fun w : ℂ => L.regularizedOperatorPencil w u) hf

theorem analyticAt_regularizedM_entry {z : ℂ} {u : ℝ}
    (hz : 0 ≤ z.im) (hu : 0 < u) (i j : Fin (d+1)) :
    AnalyticAt ℂ (fun w => L.regularizedM w u i j) z := by
  exact ((regularizedEntryExpectation (k:=k) i j).analyticAt _).comp
    (L.analyticAt_regularizedOperatorInverse hz hu)

end OperatorNorm

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem analyticAt_regularizedM {z : ℂ} {u : ℝ}
    (hz : 0 ≤ z.im) (hu : 0 < u) :
    AnalyticAt ℂ (fun w => L.regularizedM w u) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  exact L.analyticAt_regularizedM_entry hz hu i j

end Pencil
end PolynomialWigner
