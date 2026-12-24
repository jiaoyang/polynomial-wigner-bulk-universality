import PolynomialWigner.CoordinateBlockLinearity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! Genuine block conditional averaging contracts every integral norm moment. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
set_option maxHeartbeats 800000
variable {ι B : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace B]
    (ν : ι → Measure B) [∀ i, IsProbabilityMeasure (ν i)]

theorem norm_integral_nat_pow_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : ℕ) {F : Ω → E} (hF : Integrable F μ)
    (hFq : Integrable (fun x => ‖F x‖^q) μ) :
    ‖∫ x, F x ∂μ‖^q ≤ ∫ x, ‖F x‖^q ∂μ := by
  calc
    _ ≤ (∫ x, ‖F x‖ ∂μ)^q := pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) _
    _ ≤ _ := (convexOn_pow q).map_integral_le (by fun_prop) isClosed_Ici
      (Filter.Eventually.of_forall (fun x => norm_nonneg (F x))) hF.norm hFq

theorem norm_blockAverage_pow_le_ae (S : Finset ι) (q : ℕ) {F : (ι → B) → ℂ}
    (hF : Integrable F (Measure.pi ν))
    (hFq : Integrable (fun x => ‖F x‖^q) (Measure.pi ν)) :
    ∀ᵐ x ∂Measure.pi ν,
      ‖blockAverage ν S F x‖^q ≤ blockAverage ν S (fun y => ‖F y‖^q) x := by
  filter_upwards [(integrable_coordinateMix ν S hF).prod_right_ae,
    (integrable_coordinateMix ν S hFq).prod_right_ae] with x hx hxq
  exact norm_integral_nat_pow_le (Measure.pi ν) q hx hxq

theorem blockAverage_integrable_norm_pow (S : Finset ι) (q : ℕ) {F : (ι → B) → ℂ}
    (hF : Integrable F (Measure.pi ν))
    (hFq : Integrable (fun x => ‖F x‖^q) (Measure.pi ν)) :
    Integrable (fun x => ‖blockAverage ν S F x‖^q) (Measure.pi ν) := by
  apply (blockAverage_integrable ν S hFq).mono'
    ((blockAverage_integrable ν S hF).aestronglyMeasurable.norm.pow q)
  filter_upwards [norm_blockAverage_pow_le_ae ν S q hF hFq] with x hx
  simpa only [Pi.pow_apply, Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hx

theorem integral_norm_blockAverage_pow_le (S : Finset ι) (q : ℕ) {F : (ι → B) → ℂ}
    (hF : Integrable F (Measure.pi ν))
    (hFq : Integrable (fun x => ‖F x‖^q) (Measure.pi ν)) :
    (∫ x, ‖blockAverage ν S F x‖^q ∂Measure.pi ν) ≤ ∫ x, ‖F x‖^q ∂Measure.pi ν := by
  calc
    _ ≤ ∫ x, blockAverage ν S (fun y => ‖F y‖^q) x ∂Measure.pi ν :=
      integral_mono_ae (blockAverage_integrable_norm_pow ν S q hF hFq)
        (blockAverage_integrable ν S hFq) (norm_blockAverage_pow_le_ae ν S q hF hFq)
    _ = _ := integral_blockAverage ν S hFq

theorem blockCentered_integrable (S : Finset ι) {F : (ι → B) → ℂ}
    (hF : Integrable F (Measure.pi ν)) : Integrable (blockCentered ν S F) (Measure.pi ν) :=
  hF.sub (blockAverage_integrable ν S hF)

theorem norm_blockCentered_pow_le (S : Finset ι) (q : ℕ) (hq : 0<q)
    (F : (ι → B) → ℂ) (x : ι → B) :
    ‖blockCentered ν S F x‖^q ≤
      2^(q-1)*(‖F x‖^q+‖blockAverage ν S F x‖^q) := by
  calc
    _ ≤ (‖F x‖+‖blockAverage ν S F x‖)^q :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
    _ ≤ _ := add_pow_le (norm_nonneg _) (norm_nonneg _) q

theorem blockCentered_integrable_norm_pow (S : Finset ι) (q : ℕ) (hq : 0<q)
    {F : (ι → B) → ℂ} (hF : Integrable F (Measure.pi ν))
    (hFq : Integrable (fun x => ‖F x‖^q) (Measure.pi ν)) :
    Integrable (fun x => ‖blockCentered ν S F x‖^q) (Measure.pi ν) := by
  apply ((hFq.add (blockAverage_integrable_norm_pow ν S q hF hFq)).const_mul
    (2^(q-1):ℝ)).mono' ((blockCentered_integrable ν S hF).aestronglyMeasurable.norm.pow q)
  filter_upwards [] with x
  simpa only [Pi.pow_apply, Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using
    norm_blockCentered_pow_le ν S q hq F x

theorem integral_norm_blockCentered_pow_le (S : Finset ι) (q : ℕ) (hq : 0<q)
    {F : (ι → B) → ℂ} (hF : Integrable F (Measure.pi ν))
    (hFq : Integrable (fun x => ‖F x‖^q) (Measure.pi ν)) :
    (∫ x, ‖blockCentered ν S F x‖^q ∂Measure.pi ν) ≤
      2^q * ∫ x, ‖F x‖^q ∂Measure.pi ν := by
  have hi := blockAverage_integrable_norm_pow ν S q hF hFq
  calc
    _ ≤ ∫ x, 2^(q-1)*(‖F x‖^q+‖blockAverage ν S F x‖^q) ∂Measure.pi ν :=
      integral_mono (blockCentered_integrable_norm_pow ν S q hq hF hFq)
        ((hFq.add hi).const_mul _) (norm_blockCentered_pow_le ν S q hq F)
    _ = 2^(q-1)*((∫ x, ‖F x‖^q ∂Measure.pi ν)+
        ∫ x, ‖blockAverage ν S F x‖^q ∂Measure.pi ν) := by
      rw [integral_const_mul, integral_add hFq hi]
    _ ≤ 2^(q-1)*((∫ x, ‖F x‖^q ∂Measure.pi ν)+∫ x, ‖F x‖^q ∂Measure.pi ν) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (integral_norm_blockAverage_pow_le ν S q hF hFq) _)
        (pow_nonneg (by norm_num) _)
    _ = _ := by
      have hp : (2:ℝ)^(q-1)*2=2^q := by
        rw [← pow_succ]
        congr 1
        omega
      calc
        _ = ((2:ℝ)^(q-1)*2)*(∫ x, ‖F x‖^q ∂Measure.pi ν) := by ring
        _ = _ := by rw [hp]

end PolynomialWigner
