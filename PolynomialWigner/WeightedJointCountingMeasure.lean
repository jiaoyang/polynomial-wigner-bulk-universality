import PolynomialWigner.MeanCountingMeasure
import PolynomialWigner.TensorStieltjesInversion
import Mathlib.MeasureTheory.Integral.Pi

/-! Actual finite joint moment measures of the anchored counting state. Every
coordinate is weighted by (1+x²)⁻¹; all orders are finite by the genuine anchor
moments. No independence between the coordinates is assumed. -/
noncomputable section
open scoped BigOperators Topology ENNReal
open MeasureTheory Filter Set
namespace PolynomialWigner

lemma measurable_measure_pi_family {Ω ι X : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace X] (K : Ω → ι → Measure X)
    [∀s i,IsFiniteMeasure (K s i)] (hK : ∀i,Measurable (fun s => K s i)) :
    Measurable (fun s => Measure.pi (K s)) := by
  classical
  apply Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨A,hA,rfl⟩
    have hm : ∀i,MeasurableSet (A i) := by simpa only [Set.mem_univ_pi] using hA
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ (fun i _ => (Measure.measurable_coe (hm i)).comp (hK i))
  · simp only [Measure.pi_univ]
    exact Finset.measurable_prod _ (fun i _ => (Measure.measurable_coe MeasurableSet.univ).comp (hK i))

lemma measurable_withDensity_family {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (K : Ω → Measure X) (hK : Measurable K) (w : X → ℝ≥0∞) (hw : Measurable w) :
    Measurable (fun s => (K s).withDensity w) := by
  apply Measure.measurable_measure.mpr
  intro A hA
  simp_rw [withDensity_apply _ hA,← lintegral_indicator hA]
  exact (Measure.measurable_lintegral (hw.indicator hA)).comp hK

def weightedCountingStateMeasure (s : AnchoredCountingState) : Measure ℝ :=
  s.val.1.measure.withDensity (fun x => ENNReal.ofReal (nevanlinnaWeight x))

instance weightedCountingStateMeasure_finite (s : AnchoredCountingState) :
    IsFiniteMeasure (weightedCountingStateMeasure s) :=
  isFiniteMeasure_withDensity s.integrable_weight.lintegral_lt_top.ne

theorem measurable_weightedCountingStateMeasure : Measurable weightedCountingStateMeasure :=
  measurable_withDensity_family _ measurable_anchored_counting_measure _
    continuous_nevanlinnaWeight.measurable.ennreal_ofReal

theorem weightedCountingStateMeasure_univ_le (s : AnchoredCountingState) :
    weightedCountingStateMeasure s Set.univ ≤ ENNReal.ofReal ‖s.val.2‖ := by
  rw [weightedCountingStateMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal s.integrable_weight
      (Eventually.of_forall nevanlinnaWeight_nonneg)]
  exact ENNReal.ofReal_le_ofReal (s.integral_weight_le_im.trans (Complex.im_le_norm _))

/-- The product is formed inside each sample and only then averaged. -/
def weightedJointCountingMeasure (ν : Measure AnchoredCountingState) (q : ℕ) : Measure (Fin q → ℝ) :=
  ν.bind (fun s => Measure.pi (fun _ : Fin q => weightedCountingStateMeasure s))

theorem measurable_weightedCountingStateMeasure_pi (q : ℕ) :
    Measurable (fun s => Measure.pi (fun _ : Fin q => weightedCountingStateMeasure s)) :=
  measurable_measure_pi_family _ (fun _ => measurable_weightedCountingStateMeasure)

theorem isFiniteMeasure_weightedJointCountingMeasure
    (ν : Measure AnchoredCountingState) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (q : ℕ) : IsFiniteMeasure (weightedJointCountingMeasure ν q) := by
  have hi : Integrable (fun s : AnchoredCountingState => (1+‖s.val.2‖)^q) ν := by
    simpa using integrable_anchor_polynomial_exp ν ha he (by norm_num : (0:ℝ)≤1) q 0
  constructor
  rw [weightedJointCountingMeasure,Measure.bind_apply MeasurableSet.univ
    (measurable_weightedCountingStateMeasure_pi q).aemeasurable]
  apply lt_of_le_of_lt (lintegral_mono (fun s => ?_)) hi.lintegral_lt_top
  rw [Measure.pi_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity : 0≤1+‖s.val.2‖)]
  exact pow_le_pow_left' ((weightedCountingStateMeasure_univ_le s).trans
    (ENNReal.ofReal_le_ofReal (by linarith))) q

/-- The Stieltjes transform of the actual finite joint measure is the actual
mixed moment of the weighted sample transforms. -/
theorem weightedJointCountingMeasure_stieltjes {q : ℕ}
    (ν : Measure AnchoredCountingState) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (z : Fin q → ℂ) (hz : ∀j,(z j).im≠0) :
    tensorStieltjesTransform (weightedJointCountingMeasure ν q) z =
      ∫s,∏j,(∫t,((t:ℂ)-z j)⁻¹ ∂weightedCountingStateMeasure s) ∂ν := by
  letI := isFiniteMeasure_weightedJointCountingMeasure ν ha he q
  have hf : Measurable (fun t : Fin q → ℝ => ∏j,((t j:ℂ)-z j)⁻¹) := by fun_prop
  have h := integral_bind_complex ν
    (fun s => Measure.pi (fun _ : Fin q => weightedCountingStateMeasure s))
    (measurable_weightedCountingStateMeasure_pi q) _ hf
    (integrable_tensorStieltjes (weightedJointCountingMeasure ν q) hz)
    (fun s => by
      letI : IsFiniteMeasure (Measure.pi (fun _ : Fin q => weightedCountingStateMeasure s)) := by
        constructor
        rw [Measure.pi_univ]
        exact ENNReal.prod_lt_top (fun _ _ => measure_lt_top (weightedCountingStateMeasure s) _)
      exact integrable_tensorStieltjes (q := q) (Measure.pi (fun _ : Fin q => weightedCountingStateMeasure s)) hz)
  change (∫t,∏j,((t j:ℂ)-z j)⁻¹ ∂weightedJointCountingMeasure ν q) = _
  rw [weightedJointCountingMeasure,h.2]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  letI : MeasureSpace ℝ := ⟨weightedCountingStateMeasure s⟩
  letI : IsFiniteMeasure (volume : Measure ℝ) := weightedCountingStateMeasure_finite s
  exact integral_fintype_prod_eq_prod (Fin q) (fun j (t : ℝ) => ((t:ℂ)-z j)⁻¹)

end PolynomialWigner
