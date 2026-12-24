import PolynomialWigner_Paper.Characterization
import BourgadeHuang.CountingEvaluation

noncomputable section
open scoped Topology ENNReal CompactlySupported BoundedContinuousFunction
open MeasureTheory Filter BourgadeHuang BourgadeHuang.RationalBulk
namespace PolynomialWigner.Paper45.Intensity
set_option maxHeartbeats 1600000
variable (q : ℚ) (hq : 0 < q)

def shift (t : ℝ) (ξ : LocalCountingMeasure) : LocalCountingMeasure where
  measure := ξ.measure.map (Homeomorph.addLeft t)
  locallyFinite := by
    suffices h : IsFiniteMeasureOnCompacts (ξ.measure.map (Homeomorph.addLeft t)) by infer_instance
    constructor
    intro K hK
    rw [Measure.map_apply (Homeomorph.addLeft t).continuous.measurable hK.measurableSet]
    exact ((Homeomorph.addLeft t).isCompact_preimage.mpr hK).measure_lt_top
  integer_compacts K hK := by
    rw [Measure.map_apply (Homeomorph.addLeft t).continuous.measurable hK.measurableSet]
    exact ξ.integer_compacts _ ((Homeomorph.addLeft t).isCompact_preimage.mpr hK)

theorem continuousShift (t : ℝ) : Continuous (shift t) := by
  apply continuous_iInf_rng.mpr
  intro f
  apply continuous_induced_rng.mpr
  let e := Homeomorph.addLeft t
  let g : ℝ →C_c ℝ := ⟨⟨f ∘ e,f.continuous.comp e.continuous⟩,
    f.hasCompactSupport.comp_homeomorph e⟩
  have he (ξ : LocalCountingMeasure) : (∫ x, f x ∂(shift t ξ).measure) =
      ∫ x, g x ∂ξ.measure :=
    integral_map e.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
  change Continuous fun ξ => ∫ x, f x ∂(shift t ξ).measure
  simp only [he]
  exact continuous_linearStatistic g

theorem shiftFinite {N : ℕ} (t : ℝ) (x : Fin N → ℝ) :
    shift t (finiteCountingConfiguration x) = finiteCountingConfiguration (fun i => t + x i) := by
  have he : (shift t (finiteCountingConfiguration x)).measure =
      (finiteCountingConfiguration (fun i => t + x i)).measure := by
    ext S hS
    change ((∑ i, Measure.dirac (x i)).map (Homeomorph.addLeft t)) S =
      (∑ i, Measure.dirac (t+x i)) S
    have hm := (Homeomorph.addLeft t).continuous.measurable
    rw [Measure.map_apply hm hS,Measure.finset_sum_apply,Measure.finset_sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Measure.map_apply hm hS,Measure.map_dirac hm]
    rfl
  generalize shift t (finiteCountingConfiguration x) = A at *
  generalize finiteCountingConfiguration (fun i => t + x i) = B at *
  cases A
  cases B
  congr

theorem translatedLoop {N n : ℕ} (β : ℝ) (t : ℝ) (x : Fin N → ℝ)
    {w : ℂ} {v : Fin n → ℂ} (hw : w.im ≠ 0) (hv : ∀ j, (v j).im ≠ 0) :
    BourgadeHuang.RationalBulk.loopIntegrand β (finiteAnchoredState (fun i => t+x i) 0) w v =
    BourgadeHuang.RationalBulk.loopIntegrand β (finiteAnchoredState x 0) (w-t) (fun j => v j-t) := by
  have hz : (w-t).im ≠ 0 := by simpa using hw
  have hi (j) : (v j-t).im ≠ 0 := by simpa using hv j
  rw [loopIntegrand_finite β _ hw hv, loopIntegrand_finite β _ hz (aux:=fun j => v j-t) hi]
  have he (a : ℝ) (z : ℂ) : ((t+a:ℝ):ℂ)-z = (a:ℂ)-(z-t) := by push_cast; ring
  simp only [microscopicResolvent,resolventDerivative,interaction,he]


end PolynomialWigner.Paper45.Intensity
