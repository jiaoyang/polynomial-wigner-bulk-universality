import PolynomialWigner.RegularOutputControl

/-! The exact mesoscopic scales of the actual projected source terms. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The actual covariance source has the `sqrt Z/(N eta^(3/2))` scale from
its two Hilbert--Schmidt estimates, with every finite coefficient explicit. -/
theorem actualCovarianceSource_scale {d N : ℕ} (P : Pencil k d) (hN : 0 < N)
    (Gs Gt Y : Matrix (Fin N) (Fin N) (InternalMatrix d)) (φ : InternalMatrix d →L[ℂ] ℂ)
    (η Z CG CY V : ℝ) (hη : 0 < η) (_hZ : 0 ≤ Z) (_hCG : 0 ≤ CG) (hCY : 0 ≤ CY) (hV : 0 ≤ V)
    (hv : ∀ r i, W.diagonalVarianceProfile N r i ≤ V)
    (hs : Real.sqrt (physicalBlockEnergy Gs) ≤ CG*Real.sqrt N/Real.sqrt η)
    (ht : Real.sqrt (physicalBlockEnergy Gt) ≤ CG*Real.sqrt N/Real.sqrt η)
    (hy : Real.sqrt (physicalBlockEnergy Y) ≤ CY*Real.sqrt N/η*Real.sqrt Z) :
    ‖φ (physicalBlockMean (N : ℂ)⁻¹
      (W.actualCovarianceError P N Gs*Y+W.actualCovarianceError P N Y*Gt))‖ ≤
      (2*‖φ‖*(V+3)*(∑ r, ‖P.K r‖^2)*CG*CY)*Real.sqrt Z/
        ((N : ℝ)*η*Real.sqrt η) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hηsqrt : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hC : 0 ≤ ∑ r, ‖P.K r‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  apply (W.actualCovarianceSource_bound P Gs Gt Y φ V hV hv).trans
  calc
    _ ≤ (‖φ‖*((N : ℝ)⁻¹^2*(V+3)*(∑ r, ‖P.K r‖^2)))*
        (CY*Real.sqrt N/η*Real.sqrt Z)*(CG*Real.sqrt N/Real.sqrt η+CG*Real.sqrt N/Real.sqrt η) := by
      gcongr
    _ = _ := by
      have hsN := Real.sq_sqrt hNpos.le
      field_simp
      ring_nf
      rw [hsN]
      ring

/-- All four actual second-cumulant projected error terms now have their
scales. The first three use averaged one-resolvent errors and the regular
output bound, and the last uses the true covariance computation. -/
theorem actual_projected_error_scale {d N : ℕ} (P : Pencil k d) (hN : 0 < N)
    (Gs Gt Y : Matrix (Fin N) (Fin N) (InternalMatrix d)) (Ms Mt : InternalMatrix d)
    (z E : ℂ) (φ : InternalMatrix d →L[ℂ] ℂ)
    (η Z CG CY V ε A B : ℝ) (hη : 0 < η) (hZ : 0 ≤ Z)
    (hCG : 0 ≤ CG) (hCY : 0 ≤ CY) (hV : 0 ≤ V) (hε : 0 ≤ ε) (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hv : ∀ r i, W.diagonalVarianceProfile N r i ≤ V)
    (hs : Real.sqrt (physicalBlockEnergy Gs) ≤ CG*Real.sqrt N/Real.sqrt η)
    (ht : Real.sqrt (physicalBlockEnergy Gt) ≤ CG*Real.sqrt N/Real.sqrt η)
    (hy : Real.sqrt (physicalBlockEnergy Y) ≤ CY*Real.sqrt N/η*Real.sqrt Z)
    (hmean : ‖physicalBlockMean (N : ℂ)⁻¹ Y‖ ≤ A*(Z+B))
    (hds : ‖physicalBlockMean (N : ℂ)⁻¹ Gs-Ms‖ ≤ ε)
    (hdt : ‖physicalBlockMean (N : ℂ)⁻¹ Gt-Mt‖ ≤ ε) (hgap : ‖z-E‖ ≤ η) :
    let a := (N : ℂ)⁻¹
    let C := ∑ r, ‖P.K r‖^2
    ‖φ (projectedDysonError (varianceMap P.K) (distinguished d) Ms Mt
      (physicalBlockMean a Gs) (physicalBlockMean a Gt) (physicalBlockMean a Y)
      (physicalBlockMean a (W.actualCovarianceError P N Gs*Y+
        W.actualCovarianceError P N Y*Gt)) z E)‖ ≤
      ‖φ‖*(2*C*ε+η*‖distinguished d‖)*A*(Z+B) +
      (2*‖φ‖*(V+3)*C*CG*CY)*Real.sqrt Z/((N : ℝ)*η*Real.sqrt η) := by
  dsimp only
  have hC : 0 ≤ ∑ r, ‖P.K r‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  apply (projectedDysonError_scalar_bound (varianceMap P.K) (∑ r, ‖P.K r‖^2)
    hC (norm_varianceMap_le P.K) (distinguished d) Ms Mt _ _ _ _ z E φ).trans
  apply add_le_add _ (W.actualCovarianceSource_scale P hN Gs Gt Y φ η Z CG CY V
    hη hZ hCG hCY hV hv hs ht hy)
  calc
    _ ≤ ‖φ‖*((∑ r, ‖P.K r‖^2)*(ε+ε)+η*‖distinguished d‖)*(A*(Z+B)) := by
      gcongr
    _ = _ := by ring

end WignerInput
end PolynomialWigner
