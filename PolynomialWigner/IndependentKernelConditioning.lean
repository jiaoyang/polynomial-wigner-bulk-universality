import PolynomialWigner.IndependentComplexMoments

/-! Product-law freezing for nonnegative kernels. Tonelli avoids assuming
integrability of the random coefficient before proving a moment bound. -/
noncomputable section
open scoped ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The exact nonnegative freezing identity for independent random objects. -/
theorem lintegral_independent_kernel (X : Ω → S) (Y : Ω → T)
    (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ)
    (F : S × T → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω, F (X ω,Y ω) ∂μ) =
      ∫⁻ y, ∫⁻ ω, F (X ω,y) ∂μ ∂μ.map Y := by
  letI := isProbabilityMeasure_map (μ := μ) hX.aemeasurable
  letI := isProbabilityMeasure_map (μ := μ) hY.aemeasurable
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp h
  calc
    _ = ∫⁻ p, F p ∂μ.map (fun ω => (X ω,Y ω)) := (lintegral_map hF (hX.prodMk hY)).symm
    _ = ∫⁻ p, F p ∂(μ.map X).prod (μ.map Y) := by rw [hmap]
    _ = ∫⁻ y, ∫⁻ x, F (x,y) ∂μ.map X ∂μ.map Y := lintegral_prod_symm' _ hF
    _ = _ := by
      apply lintegral_congr
      intro y
      exact lintegral_map (hF.comp measurable_prodMk_right) hX

/-- Every bound valid after freezing the second object integrates to a
bound for the original dependent-looking expression. -/
theorem lintegral_independent_kernel_le (X : Ω → S) (Y : Ω → T)
    (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ)
    (F : S × T → ℝ≥0∞) (hF : Measurable F)
    (B : T → ℝ≥0∞) (hB : Measurable B)
    (hfrozen : ∀ y, (∫⁻ ω, F (X ω,y) ∂μ) ≤ B y) :
    (∫⁻ ω, F (X ω,Y ω) ∂μ) ≤ ∫⁻ ω, B (Y ω) ∂μ := by
  rw [lintegral_independent_kernel X Y hX hY h F hF]
  calc
    _ ≤ ∫⁻ y, B y ∂μ.map Y := lintegral_mono hfrozen
    _ = _ := lintegral_map hB hY

end PolynomialWigner
