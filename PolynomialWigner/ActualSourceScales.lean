import PolynomialWigner.SourcePolynomialGrowth
import PolynomialWigner.IntegratedWordChannels

/-! The actual projected Dyson source, with all three energy powers explicit. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The source coefficient for the full energy power. -/
def projectedSourceLeading {d : ℕ} (P : Pencil k d) (φ : InternalMatrix d →L[ℂ] ℂ)
    (η ε A : ℝ) : ℝ := ‖φ‖*(2*(∑ r, ‖P.K r‖^2)*ε+η*‖distinguished d‖)*A

/-- The genuine Dyson source has the three powers needed for absorption.
The hypotheses concern original one-resolvent errors and word energies. -/
theorem actualProjectedSourceTuple_scale {d N n : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : Fin n → TwoResolventTraceData d) (m : ℕ) (i : Fin n)
    (Ms Mt D : InternalMatrix d) (E : ℂ) (hN : 0 < N) (ω : Ω)
    (hDyson : Ms*(P.K₀-E•distinguished d-varianceMap P.K Ms) = 1)
    (hD : D-varianceMap P.K (Mt*D*Ms) = (T i).Bb)
    (η CG CY V ε A B : ℝ) (hη : 0 < η) (hCG : 0 ≤ CG) (hCY : 0 ≤ CY)
    (hV : 0 ≤ V) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : ∀ r j, W.diagonalVarianceProfile N r j ≤ V)
    (hs : Real.sqrt (physicalBlockEnergy (P.physicalResolvent (T i).zs (fun r => W.X N r ω))) ≤
      CG*Real.sqrt N/Real.sqrt η)
    (ht : Real.sqrt (physicalBlockEnergy (P.physicalResolvent (T i).zt (fun r => W.X N r ω))) ≤
      CG*Real.sqrt N/Real.sqrt η)
    (hy : Real.sqrt (physicalBlockEnergy (P.physicalTwoResolvent (T i).zs (T i).zt
        (fun r => W.X N r ω) (T i).Ba)) ≤ CY*Real.sqrt N/η*
      Real.sqrt (regularTraceSize (fun j => (T j).matrixValue P (fun r => W.X N r ω))))
    (hmean : ‖physicalBlockMean (N : ℂ)⁻¹ (P.physicalTwoResolvent (T i).zs (T i).zt
        (fun r => W.X N r ω) (T i).Ba)‖ ≤
      A*(regularTraceSize (fun j => (T j).matrixValue P (fun r => W.X N r ω))+B))
    (hds : ‖physicalBlockMean (N : ℂ)⁻¹ (P.physicalResolvent (T i).zs (fun r => W.X N r ω))-Ms‖ ≤ ε)
    (hdt : ‖physicalBlockMean (N : ℂ)⁻¹ (P.physicalResolvent (T i).zt (fun r => W.X N r ω))-Mt‖ ≤ ε)
    (hgap : ‖(T i).zs-E‖ ≤ η) :
    let Z := regularTraceSize (fun j => (T j).matrixValue P (fun r => W.X N r ω))
    let φ := internalLeftTraceFunctional (D*Ms)
    let a := projectedSourceLeading P φ η ε A
    let b := ‖φ‖*‖(T i).Ba‖*(‖Mt‖+ε)+a*B
    let c := 2*‖φ‖*(V+3)*(∑ r, ‖P.K r‖^2)*CG*CY
    ‖W.actualProjectedSourceTuple P p hP (T i) (List.ofFn T) m φ (W.entryTuple N ω)‖ ≤
      a*Z^(2*m+2)+b*Z^(2*m+1)+c*Z^((2*m+1 : ℕ)+(1/2 : ℝ))/((N : ℝ)*η*Real.sqrt η) := by
  let X := fun r => W.X N r ω
  let Gs := P.physicalResolvent (T i).zs X
  let Gt := P.physicalResolvent (T i).zt X
  let Y := P.physicalTwoResolvent (T i).zs (T i).zt X (T i).Ba
  let Z := regularTraceSize (fun j => (T j).matrixValue P X)
  let φ := internalLeftTraceFunctional (D*Ms)
  let a := projectedSourceLeading P φ η ε A
  let b₀ := ‖φ‖*‖(T i).Ba‖*(‖Mt‖+ε)
  let c := 2*‖φ‖*(V+3)*(∑ r, ‖P.K r‖^2)*CG*CY
  have hZ : 0 ≤ Z := zero_le_one.trans (one_le_regularTraceSize _)
  have ha : 0 ≤ a := by dsimp [a,projectedSourceLeading]; positivity
  have hb : 0 ≤ b₀ := by dsimp [b₀]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hGt : ‖physicalBlockMean (N : ℂ)⁻¹ Gt‖ ≤ ‖Mt‖+ε := by
    calc
      _ = ‖(physicalBlockMean (N : ℂ)⁻¹ Gt-Mt)+Mt‖ := by rw [sub_add_cancel]
      _ ≤ ‖physicalBlockMean (N : ℂ)⁻¹ Gt-Mt‖+‖Mt‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hbase : ‖Matrix.trace (D*Ms*(T i).Ba*physicalBlockMean (N : ℂ)⁻¹ Gt)‖ ≤ b₀ := by
    rw [show D*Ms*(T i).Ba*physicalBlockMean (N : ℂ)⁻¹ Gt =
      D*Ms*((T i).Ba*physicalBlockMean (N : ℂ)⁻¹ Gt) by simp only [mul_assoc]]
    change ‖φ ((T i).Ba*physicalBlockMean (N : ℂ)⁻¹ Gt)‖ ≤ _
    exact (φ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hGt (norm_nonneg _)))
      (norm_nonneg φ)).trans_eq (by dsimp [b₀]; ring))
  have herr := W.actual_projected_error_scale P hN Gs Gt Y Ms Mt (T i).zs E φ
    η Z CG CY V ε A B hη hZ hCG hCY hV hε hA hB hv hs ht hy hmean hds hdt hgap
  have htest : ‖actualHighMomentTest P (T i) (List.ofFn T) m X‖ ≤ Z^(2*m+1) := by
    rw [actualHighMomentTest_ofFn,Complex.ofReal_pow]
    exact norm_high_moment_test_le (fun j => (T j).matrixValue P X) m i
  dsimp only
  rw [W.actualProjectedSourceTuple_original P p hP (T i) (List.ofFn T) m Ms Mt D E hN ω hDyson hD]
  rw [norm_mul]
  apply (mul_le_mul ((norm_add_le _ _).trans (add_le_add hbase herr)) htest (norm_nonneg _)
    (add_nonneg hb (add_nonneg (mul_nonneg ha (add_nonneg hZ hB))
      (div_nonneg (mul_nonneg hc (Real.sqrt_nonneg _)) (by positivity))))).trans_eq
  change (b₀+(a*(Z+B)+c*Real.sqrt Z/((N : ℝ)*η*Real.sqrt η)))*Z^(2*m+1) =
    a*Z^(2*m+2)+(b₀+a*B)*Z^(2*m+1)+c*Z^((2*m+1 : ℕ)+(1/2 : ℝ))/((N : ℝ)*η*Real.sqrt η)
  rw [←sqrt_mul_nat_power_eq_rpow Z (lt_of_lt_of_le zero_lt_one (one_le_regularTraceSize _)) (2*m+1)]
  simp only [show 2*m+2=(2*m+1)+1 by omega,pow_succ]
  ring

end WignerInput
end PolynomialWigner
