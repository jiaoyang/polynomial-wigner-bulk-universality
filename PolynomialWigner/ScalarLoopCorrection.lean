import PolynomialWigner.ScalarHierarchyReduction
import PolynomialWigner.ScalarInteractionCovariance
import PolynomialWigner.ActualSingleProductJets

/-! The explicit diagonal correction retained in the exact finite-N scalar
loop expression. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (W : WignerInput k β Ω μ)

 def scalarLoopDiagonalExpression {d N n : ℕ} (P : Pencil k d) (σ : ℂ)
    (G : Matrix (Fin N) (Fin N) (InternalMatrix d))
    (H : Fin n → Matrix (Fin N) (Fin N) (InternalMatrix d)) (s : Fin n → ℂ) : ℂ :=
    W.scalarDiagonalCorrection P G*(∏j,s j)+
      ∑j,W.scalarInteractionDiagonalCorrection P σ G (H j)*excludedProduct s j

 def correctedScalarLoopExpression {d N n : ℕ} (P : Pencil k d) (ζ σ : ℂ)
    (S : Fin n → SingleResolventTraceData d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
    let G := P.physicalResolvent ζ X
    let H := fun j=>P.physicalResolvent (S j).z X
    let s := fun j=>(S j).matrixValue P X
    scalarLoopExpression β
      (quadraticDefect (d+1) (P.constant ζ) (varianceMap P.K) (physicalBlockMean (N:ℂ)⁻¹ G))
      (P.scalarTransposeContraction G) (fun j=>P.scalarInteraction β σ G (H j)) s+
      W.scalarLoopDiagonalExpression P σ G H s

 theorem correctedScalarLoopExpression_eq_shifted {d N n : ℕ}
    (P : Pencil k d) (ζ σ : ℂ) (S : Fin n → SingleResolventTraceData d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    W.correctedScalarLoopExpression P ζ σ S X=
      let G := P.physicalResolvent ζ X
      let H := fun j=>P.physicalResolvent (S j).z X
      let s := fun j=>(S j).matrixValue P X
      scalarLoopExpression β
        (quadraticDefect (d+1) (P.constant ζ) (varianceMap P.K) (physicalBlockMean (N:ℂ)⁻¹ G)+
          W.scalarDiagonalCorrection P G)
        (P.scalarTransposeContraction G)
        (fun j=>P.scalarInteraction β σ G (H j)+W.scalarInteractionDiagonalCorrection P σ G (H j)) s := by
  simp only [correctedScalarLoopExpression,scalarLoopDiagonalExpression,scalarLoopExpression,
    add_mul,Finset.sum_add_distrib]
  ring

end WignerInput
end PolynomialWigner
