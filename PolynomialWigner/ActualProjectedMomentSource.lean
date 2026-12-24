import PolynomialWigner.IntegratedSecondCumulant
import PolynomialWigner.ProjectedErrorScales

/-! Exact actual projected high-moment source and its entry-jet representation. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The fixed internal scalar functional used after solving the transposed
stability equation. -/
def internalLeftTraceFunctional {d : ℕ} (A : InternalMatrix d) : InternalMatrix d →L[ℂ] ℂ :=
  ((Matrix.traceLinearMap (Fin (d+1)) ℂ ℂ).comp (LinearMap.mulLeft ℂ A)).toContinuousLinearMap

@[simp] theorem internalLeftTraceFunctional_apply {d : ℕ} (A B : InternalMatrix d) :
    internalLeftTraceFunctional A B = Matrix.trace (A*B) := rfl

/-- Zeroth coefficient jets are the actual normalized physical coefficient. -/
theorem actualCoefficientDerivative_zero_eq {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (φ : InternalMatrix d →L[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ) :
    actualCoefficientDerivative P p hP T φ (0,0) z v =
      normalizedPhysicalTraceFunctional N φ (physicalEntryDirection P.K v.1 v.2*
        P.physicalTwoResolvent T.zs T.zt (hermitianMatricesFromEntries z) T.Ba) := by
  have he : replaceEntry v.1 (z v.1) (fun j : OtherEntry v.1 => z j) = z :=
    replaceEntry_original (fun j z => z j) v.1 z
  unfold actualCoefficientDerivative entryJetObservable
  rw [P.physicalCoefficientJet_supported]
  simp only [SupportedResolventWord.mixedRegular,Function.iterate_zero,Function.id_def,
    SupportedResolventWord.eval,he,normalizedPhysicalTraceFunctional_apply]

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The actual projected random-pencil defect, expressed in genuine entry
jets and their exact first product-rule correction. -/
def actualEntryDefectTuple {d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m : ℕ) (φ : InternalMatrix d →L[ℂ] ℂ) (z : EntryIndex k N → ℂ) : ℂ :=
  (∑ v : EntryIndex k N × Bool,
    ((entryCoordinate v.2 (z v.1) : ℂ)*actualEntryMomentDerivative P p hP T l m
      (normalizedPhysicalTraceFunctional N φ) v (0,0) z -
    W.entryCoordinateVariance N v*actualEntryMomentDerivative P p hP T l m
      (normalizedPhysicalTraceFunctional N φ) v (if v.2 then (0,1) else (1,0)) z)) +
    W.actualSecondCumulantTuple P p hP T l m φ z

/-- This jet expression is exactly the original random-pencil defect,
not a new formal channel standing in for it. -/
theorem actualEntryDefectTuple_original {d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m : ℕ) (φ : InternalMatrix d →L[ℂ] ℂ) (ω : Ω) :
    let X := fun r => W.X N r ω
    let Gs := P.physicalResolvent T.zs X
    let Gt := P.physicalResolvent T.zt X
    let Y := P.physicalTwoResolvent T.zs T.zt X T.Ba
    let U := fun v : EntryIndex k N × Bool => physicalEntryDirection P.K v.1 v.2
    W.actualEntryDefectTuple P p hP T l m φ (W.entryTuple N ω) =
      normalizedPhysicalTraceFunctional N φ (P.physicalRandomPart X*Y-
        ∑ v, W.entryCoordinateVariance N v • (U v*(Gs*U v*Y+Y*U v*Gt)))*
          actualHighMomentTest P T l m X := by
  dsimp only
  rw [W.projected_entry_defect_sum]
  unfold actualEntryDefectTuple actualSecondCumulantTuple
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [W.actualEntryMomentDerivative_zero,W.actualEntryMomentDerivative_first,
    actualCoefficientDerivative_zero_eq,W.hermitianMatricesFromEntries_entryTuple]
  dsimp only
  ring

/-- The exact source after separating the random-pencil defect. It has a
polynomial entry-jet representation on every tuple and equals the explicit
Dyson source whenever the actual deterministic stability equations hold. -/
def actualProjectedSourceTuple {d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m : ℕ) (φ : InternalMatrix d →L[ℂ] ℂ) (z : EntryIndex k N → ℂ) : ℂ :=
  T.matrixValue P (hermitianMatricesFromEntries z)*
    actualHighMomentTest P T l m (hermitianMatricesFromEntries z)-
    W.actualEntryDefectTuple P p hP T l m φ z

/-- Pointwise identification with the concrete projected Dyson source. -/
theorem actualProjectedSourceTuple_original {d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m : ℕ) (Ms Mt D : InternalMatrix d) (E : ℂ) (hN : 0 < N) (ω : Ω)
    (hDyson : Ms*(P.K₀-E•distinguished d-varianceMap P.K Ms) = 1)
    (hD : D-varianceMap P.K (Mt*D*Ms) = T.Bb) :
    let X := fun r => W.X N r ω
    let Gs := P.physicalResolvent T.zs X
    let Gt := P.physicalResolvent T.zt X
    let Y := P.physicalTwoResolvent T.zs T.zt X T.Ba
    let a := (N : ℂ)⁻¹
    W.actualProjectedSourceTuple P p hP T l m (internalLeftTraceFunctional (D*Ms)) (W.entryTuple N ω) =
      (Matrix.trace (D*Ms*T.Ba*physicalBlockMean a Gt)+
        Matrix.trace (D*Ms*projectedDysonError (varianceMap P.K) (distinguished d) Ms Mt
          (physicalBlockMean a Gs) (physicalBlockMean a Gt) (physicalBlockMean a Y)
          (physicalBlockMean a (W.actualCovarianceError P N Gs*Y+W.actualCovarianceError P N Y*Gt)) T.zs E))*
        actualHighMomentTest P T l m X := by
  have he := W.actual_projected_dyson_identity P p hP N hN Ms Mt T.Ba T.Bb D T.zs T.zt E
    (actualHighMomentTest P T l m (fun r => W.X N r ω)) T.hs ω hDyson hD
  dsimp only at he ⊢
  unfold actualProjectedSourceTuple
  rw [W.hermitianMatricesFromEntries_entryTuple,W.actualEntryDefectTuple_original]
  dsimp only
  change _ = _ at he
  have hd (V : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
      normalizedPhysicalTraceFunctional N (internalLeftTraceFunctional (D*Ms)) V =
        Matrix.trace (D*Ms*physicalBlockMean (N : ℂ)⁻¹ V) := by
    simp only [normalizedPhysicalTraceFunctional_apply,internalLeftTraceFunctional_apply,
      physicalBlockMean,mul_smul_comm,Matrix.trace_smul,smul_eq_mul]
  rw [hd]
  simp only [physicalBlockMean_sub] at *
  change (Matrix.trace (T.Bb*physicalBlockMean (N : ℂ)⁻¹
    (P.physicalTwoResolvent T.zs T.zt (fun r => W.X N r ω) T.Ba)))*_ - _ = _
  linear_combination he

end WignerInput
end PolynomialWigner
