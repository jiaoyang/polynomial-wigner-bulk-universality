import PolynomialWigner.CompactTensorContinuity
import PolynomialWigner.LoopEquations

/-! The distributional step stated after (4.58), before uniform integrability
is used to obtain convergence of expectations. -/
noncomputable section
open scoped Topology BoundedContinuousFunction
open MeasureTheory Filter
namespace PolynomialWigner

 theorem VagueLawConverges.continuous_observable {Ω X : Type*}
    [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure Ω} {Ξ : ℕ→Ω→LocalCountingMeasure} {ν : Measure LocalCountingMeasure}
    (hw : VagueLawConverges μ Ξ ν) (F : LocalCountingMeasure→X) (hc : Continuous F) :
    WeakLawConverges μ (fun N ω=>F (Ξ N ω)) (ν.map F) := by
  intro G
  have h := hw (G.compContinuous ⟨F,hc⟩)
  rw [integral_map hc.measurable.aemeasurable G.continuous.aestronglyMeasurable]
  exact h

 theorem VagueLawConverges.multiplicity_factorial_real {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Ξ : ℕ→Ω→LocalCountingMeasure} {ν : Measure LocalCountingMeasure}
    (hw : VagueLawConverges μ Ξ ν) {q : ℕ} (φ : (Fin q→ℝ)→ℝ)
    (hc : Continuous φ) (hs : HasCompactSupport φ) :
    WeakLawConverges μ (fun N ω=>multiplicityFactorialIntegral (Ξ N ω) φ hs)
      (ν.map (fun ξ=>multiplicityFactorialIntegral ξ φ hs)) :=
  VagueLawConverges.continuous_observable hw _ (continuous_multiplicityFactorialIntegral_real φ hc hs)

 theorem VagueLawConverges.multiplicity_factorial_complex {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Ξ : ℕ→Ω→LocalCountingMeasure} {ν : Measure LocalCountingMeasure}
    (hw : VagueLawConverges μ Ξ ν) {q : ℕ} (φ : (Fin q→ℝ)→ℂ)
    (hc : Continuous φ) (hs : HasCompactSupport φ) :
    WeakLawConverges μ (fun N ω=>multiplicityFactorialIntegral (Ξ N ω) φ hs)
      (ν.map (fun ξ=>multiplicityFactorialIntegral ξ φ hs)) :=
  VagueLawConverges.continuous_observable hw _ (continuous_multiplicityFactorialIntegral_complex φ hc hs)

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  VagueLawConverges.continuous_observable
  VagueLawConverges.multiplicity_factorial_complex
  VagueLawConverges.multiplicity_factorial_real)
end BourgadeHuang
