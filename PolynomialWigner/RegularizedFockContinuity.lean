import PolynomialWigner.RegularizedFockDyson

/-! Continuity of the actual damped Fock resolvent, including its genuine
undamped endpoint. This identifies the regularized branch with the physical
Schur branch without adding a selection hypothesis. -/
noncomputable section
open scoped BigOperators Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace Pencil
variable {k d : ℕ} (L : Pencil k d)

local instance regularizedFockRowComplete :
    CompleteSpace (PiLp 1 (fun _ : Fin (d+1) => Fock.Operator k)) :=
  (completeSpace_congr
    (e := (PiLp.continuousLinearEquiv 1 ℂ (fun _ : Fin (d+1) => Fock.Operator k)).toEquiv)
    (PiLp.continuousLinearEquiv 1 ℂ (fun _ : Fin (d+1) => Fock.Operator k)).isUniformEmbedding).2
      inferInstance

local instance regularizedFockMatrixComplete :
    CompleteSpace (Matrix (Fin (d+1)) (Fin (d+1)) (Fock.Operator k)) :=
  inferInstanceAs (CompleteSpace (Fin (d+1) → PiLp 1 (fun _ : Fin (d+1) => Fock.Operator k)))


@[simp] theorem regularizedConstant_zero (z : ℂ) : L.regularizedConstant z 0=L.constant z := by
  simp [regularizedConstant]

@[simp] theorem regularizedOperatorPencil_zero (z : ℂ) :
    L.regularizedOperatorPencil z 0=Fock.operatorPencil (L.constant z) L.K := by
  simp [regularizedOperatorPencil]

theorem continuous_regularizedOperatorPencil (z : ℂ) :
    Continuous (L.regularizedOperatorPencil z) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [regularizedOperatorPencil,Fock.operatorPencil,Fock.operatorTensor_apply,
    Matrix.sub_apply,regularizedConstant,Matrix.smul_apply]
  fun_prop

theorem continuousAt_regularizedM {z : ℂ} {u : ℝ}
    (hunit : IsUnit (L.regularizedOperatorPencil z u)) :
    ContinuousAt (L.regularizedM z) u := by
  obtain ⟨a,ha⟩ := hunit
  have hInv := NormedRing.inverse_continuousAt a
  rw [ha] at hInv
  have hR := hInv.comp (L.continuous_regularizedOperatorPencil z).continuousAt
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact Fock.expectation.continuous.continuousAt.comp
    ((continuousAt_pi.mp (continuousAt_pi.mp hR i) j))

end Pencil
namespace FockSchurRealization
variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Pencil k (Fintype.card ι)} (S : FockSchurRealization (ι:=ι) L)

include S in
theorem regularizedOperatorPencil_zero_isUnit (z : ℂ) (hz : z.im ≠ 0) :
    IsUnit (L.regularizedOperatorPencil z 0) := by
  rw [L.regularizedOperatorPencil_zero]
  obtain ⟨hr,hl⟩ := S.operatorInverse_two_sided z hz
  exact ⟨⟨_,S.operatorInverse z,hr,hl⟩,rfl⟩

theorem regularizedM_zero (z : ℂ) (hz : z.im ≠ 0) : L.regularizedM z 0=S.M z := by
  have hu := S.regularizedOperatorPencil_zero_isUnit z hz
  obtain ⟨hr,hl⟩ := S.operatorInverse_two_sided z hz
  have he : L.regularizedOperatorInverse z 0=S.operatorInverse z := by
    unfold Pencil.regularizedOperatorInverse
    calc
      _ = Ring.inverse (L.regularizedOperatorPencil z 0) *
          (L.regularizedOperatorPencil z 0 * S.operatorInverse z) := by
        rw [L.regularizedOperatorPencil_zero,hr,mul_one]
      _ = _ := by rw [←mul_assoc,Ring.inverse_mul_cancel _ hu,one_mul]
  exact congrArg Fock.matrixExpectation he

include S in
theorem continuousOn_regularizedM (z : ℂ) (hz : 0 < z.im) :
    ContinuousOn (L.regularizedM z) (Set.Ici 0) := by
  intro u hu
  apply (L.continuousAt_regularizedM (z:=z) (u:=u) ?_).continuousWithinAt
  change (0 : ℝ) ≤ u at hu
  rcases eq_or_lt_of_le hu with rfl|hu
  · exact S.regularizedOperatorPencil_zero_isUnit z hz.ne'
  · exact L.regularizedOperatorPencil_isUnit hz.le hu

end FockSchurRealization
end PolynomialWigner
