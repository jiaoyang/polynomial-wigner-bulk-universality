import PolynomialWigner.GeneralTensorContinuity

/-! The literal locally-finite-measure statement in the proof after (4.58).
The vague topology is the initial topology of compact continuous linear tests. -/
noncomputable section
open scoped Topology CompactlySupported
open MeasureTheory
namespace PolynomialWigner

structure LocallyFiniteRealMeasure where
  measure : Measure ℝ
  locallyFinite : IsLocallyFiniteMeasure measure

instance (ξ : LocallyFiniteRealMeasure) : IsLocallyFiniteMeasure ξ.measure := ξ.locallyFinite

instance : TopologicalSpace LocallyFiniteRealMeasure :=
  ⨅f : ℝ→C_c ℝ,TopologicalSpace.induced
    (fun ξ : LocallyFiniteRealMeasure=>∫x,f x ∂ξ.measure) inferInstance

 theorem LocallyFiniteRealMeasure.continuous_linearStatistic (f : ℝ→C_c ℝ) :
    Continuous (fun ξ : LocallyFiniteRealMeasure=>∫x,f x ∂ξ.measure) :=
  continuous_iInf_dom (i:=f) continuous_induced_dom

 theorem LocallyFiniteRealMeasure.continuous_tensorIntegral_real
    {ι : Type*} [Fintype ι] (φ : (ι→ℝ)→ℝ)
    (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Continuous (fun ξ : LocallyFiniteRealMeasure=>∫y,φ y ∂Measure.pi (fun _ : ι=>ξ.measure)) :=
  continuous_tensorIntegral_real_of_linear LocallyFiniteRealMeasure.measure
    LocallyFiniteRealMeasure.continuous_linearStatistic φ hc hs

 theorem LocallyFiniteRealMeasure.continuous_tensorIntegral_complex
    {ι : Type*} [Fintype ι] (φ : (ι→ℝ)→ℂ)
    (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Continuous (fun ξ : LocallyFiniteRealMeasure=>∫y,φ y ∂Measure.pi (fun _ : ι=>ξ.measure)) :=
  continuous_tensorIntegral_complex_of_linear LocallyFiniteRealMeasure.measure
    LocallyFiniteRealMeasure.continuous_linearStatistic φ hc hs

end PolynomialWigner
