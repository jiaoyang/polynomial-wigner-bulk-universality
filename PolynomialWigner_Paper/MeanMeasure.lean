import PolynomialWigner_Paper.Stationary
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open scoped Topology ENNReal CompactlySupported BoundedContinuousFunction
open MeasureTheory Filter BourgadeHuang BourgadeHuang.RationalBulk
namespace PolynomialWigner.Paper45.Intensity
set_option maxHeartbeats 1600000
variable (q : ℚ) (hq : 0 < q)

def meanMeasure := (law q hq).bind LocalCountingMeasure.measure

def config (s : AnchoredCountingState) := s.val.1

theorem configMeas : Measurable config := measurable_fst.comp measurable_subtype_coe

theorem anchorMoment :
    Integrable (fun s : AnchoredCountingState => ‖s.val.2‖^1) (anchored q hq) := by
  obtain ⟨a,ha,h⟩ := sineBetaAnchoredLaw_exponentialSquare q hq
  have hm : Measurable (fun s : AnchoredCountingState => ‖s.val.2‖^1) :=
    (measurable_snd.comp measurable_subtype_coe).norm.pow_const _
  apply ((integrable_const (1:ℝ)).add (h.const_mul a⁻¹)).mono' hm.aestronglyMeasurable
  filter_upwards [] with s
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖s.val.2‖^1),pow_one]
  have h1 : ‖s.val.2‖^2 ≤ a⁻¹ * Real.exp (a*‖s.val.2‖^2) := by
    rw [←div_eq_inv_mul,le_div_iff₀ ha]
    linarith [Real.add_one_le_exp (a*‖s.val.2‖^2)]
  dsimp
  nlinarith [sq_nonneg (‖s.val.2‖-1)]

theorem meanApply {B : Set ℝ} (hm : MeasurableSet B) :
    meanMeasure q hq B = ∫⁻ s, s.val.1.measure B ∂anchored q hq := by
  rw [meanMeasure,Measure.bind_apply hm LocalCountingMeasure.measurable_measure.aemeasurable]
  change (∫⁻ ξ, ξ.measure B ∂(anchored q hq).map config) = _
  exact lintegral_map ((Measure.measurable_coe hm).comp LocalCountingMeasure.measurable_measure) configMeas

instance meanCompact : IsFiniteMeasureOnCompacts (meanMeasure q hq) := by
  constructor
  intro K hk
  have hi := integrable_compact_count_pow_of_anchor_moment (anchored q hq) hk 1 (anchorMoment q hq)
  simp only [pow_one] at hi
  have ht := (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun s => ENNReal.toReal_nonneg))).mp hi.2
  rw [meanApply q hq hk.measurableSet]
  simpa only [ENNReal.ofReal_toReal (hk.measure_lt_top.ne)] using ht

instance meanInv : (meanMeasure q hq).IsAddLeftInvariant := by
  constructor
  intro t
  ext B hb
  have hm : Measurable (fun x : ℝ => t + x) := measurable_const.add measurable_id
  have he : Measurable fun ξ : LocalCountingMeasure => ξ.measure B :=
    (Measure.measurable_coe hb).comp LocalCountingMeasure.measurable_measure
  rw [Measure.map_apply hm hb,meanMeasure,Measure.bind_apply (hm hb)
    LocalCountingMeasure.measurable_measure.aemeasurable,Measure.bind_apply hb
    LocalCountingMeasure.measurable_measure.aemeasurable]
  conv_rhs => rw [←stationary q hq t,lintegral_map he (continuousShift t).measurable]
  apply lintegral_congr
  intro ξ
  exact (Measure.map_apply hm hb).symm

def factor := (meanMeasure q hq).addHaarScalarFactor (volume : Measure ℝ)

theorem factorEq : meanMeasure q hq = factor q hq • (volume : Measure ℝ) :=
  Measure.isAddLeftInvariant_eq_smul _ _

#print axioms factorEq
end PolynomialWigner.Paper45.Intensity
