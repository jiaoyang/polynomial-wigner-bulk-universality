import PolynomialWigner.ComplexFactorialConvergence

/-! The normalization remark following Theorem 1.3: dividing the article's
point coordinates by π changes intensity 1/π to unit intensity, and replaces
the microscopic scale Nπρ by Nρ. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner

/-- The point-coordinate dilation from the article's normalization to unit intensity. -/
def unitIntensityDilation (x : ℝ) : ℝ := x / Real.pi

theorem measurable_unitIntensityDilation : Measurable unitIntensityDilation :=
  measurable_id.div_const Real.pi

theorem unitIntensityDilation_preimage_Icc (a b : ℝ) :
    unitIntensityDilation ⁻¹' Set.Icc a b = Set.Icc (Real.pi*a) (Real.pi*b) := by
  ext x
  simp only [Set.mem_preimage,Set.mem_Icc,unitIntensityDilation]
  rw [le_div_iff₀ Real.pi_pos,div_le_iff₀ Real.pi_pos]
  simp only [mul_comm]

/-- This is the actual pushforward counting measure, not a redefined intensity. -/
theorem measure_unitIntensityDilation_Icc (ξ : LocalCountingMeasure) (a b : ℝ) :
    (ξ.measure.map unitIntensityDilation) (Set.Icc a b) =
      ξ.measure (Set.Icc (Real.pi*a) (Real.pi*b)) := by
  rw [Measure.map_apply measurable_unitIntensityDilation measurableSet_Icc,
    unitIntensityDilation_preimage_Icc]

/-- The dilated target process has mean count equal to interval length. -/
theorem TargetProcess.unitIntensityDilation_intensity (target : TargetProcess)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ ξ, ((ξ.measure.map unitIntensityDilation) (Set.Icc a b)).toReal ∂target.law) = b-a := by
  simp_rw [measure_unitIntensityDilation_Icc]
  rw [target.intensity _ _ (mul_le_mul_of_nonneg_left hab Real.pi_pos.le)]
  field_simp
  ring

/-- Local counting moments stay integrable under the same actual dilation. -/
theorem TargetProcess.unitIntensityDilation_count_moments (target : TargetProcess)
    (a b : ℝ) (q : ℕ) :
    Integrable (fun ξ => ((ξ.measure.map unitIntensityDilation) (Set.Icc a b)).toReal^q)
      target.law := by
  simp_rw [measure_unitIntensityDilation_Icc]
  exact target.count_moments_integrable _ _ q

/-- Dividing the article's coordinates by π gives the conventional Nρ coordinates. -/
theorem scaledParticles_unitIntensity {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E ρ : ℝ) (N : ℕ) (ω : Ω) (i : Fin N) :
    unitIntensityDilation (scaledParticles L E (Real.pi*ρ) N ω i) =
      scaledParticles L E ρ N ω i := by
  unfold unitIntensityDilation scaledParticles
  field_simp
  ring

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  TargetProcess.unitIntensityDilation_count_moments
  TargetProcess.unitIntensityDilation_intensity)
end BourgadeHuang
