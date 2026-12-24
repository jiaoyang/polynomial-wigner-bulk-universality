import PolynomialWigner.PolynomialSchurFiniteFamily
import PolynomialWigner.WignerPolynomialNorm

/-! Size-independent operator stochastic bounds for the literal polynomial
Schur lift and background of an arbitrary fixed linearization. -/
noncomputable section
open scoped BigOperators Topology Matrix.L2OpNorm
open MeasureTheory Filter
namespace PolynomialWigner
namespace Pencil.PolynomialSchurRealization
variable {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {L : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
variable (S : L.PolynomialSchurRealization p)

def schurLiftSize (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : ℝ := ‖S.schurLift X‖

theorem schurLiftSize_nonneg (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ S.schurLiftSize X := norm_nonneg _

theorem schurLiftSize_action (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    L2ActionBound (S.schurLift X) (S.schurLiftSize X) := l2ActionBound_opNorm _

variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

theorem schurLift_stochasticallyDominated :
    StochasticallyDominated μ
      (fun N ω => S.schurLiftSize (fun r => W.X N r ω)) (fun _ => 1) := by
  apply W.polynomialGrowth_stochasticallyDominated _
    (polynomialBlockL2Constant S.liftPolynomial 1) (polynomialBlockDegree S.liftPolynomial)
  intro N hN R hR ω hX
  letI : NeZero N := ⟨by omega⟩
  change |‖S.schurLift (fun r => W.X N r ω)‖| ≤ _
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (l2OpNorm_le_of_action _ _ (polynomialBlockL2Constant_nonneg S.liftPolynomial R)
    (S.schurLift_l2_bound (fun r => W.X N r ω) R hR hX)).trans
    (polynomialBlockL2Constant_le_power S.liftPolynomial hR)

theorem schurBackground_stochasticallyDominated :
    StochasticallyDominated μ
      (fun N ω => ‖S.schurBackground (fun r => W.X N r ω)‖) (fun _ => 1) :=
  W.evalPolynomialMatrix_operatorNorm_stochasticallyDominated S.backgroundPolynomial

end Pencil.PolynomialSchurRealization
end PolynomialWigner
