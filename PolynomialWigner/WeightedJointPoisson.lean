import PolynomialWigner.WeightedTensorPoissonInversion
import PolynomialWigner.HierarchyNoLinearPart
import PolynomialWigner.SeparatedMixedDerivatives

/-! The weighted tensor inversion is linked to the actual joint moments of
one sample's counting measure, and hence to genuine Nevanlinna expectations. -/
noncomputable section
open scoped BigOperators Topology ENNReal
open MeasureTheory Filter
namespace PolynomialWigner

lemma weighted_poissonKernel_bounded {c : ℝ} (hc : 0<c) (x t : ℝ) :
    poissonKernel c (t-x)/nevanlinnaWeight t ≤
      (1+2*x^2)*(c*Real.pi⁻¹)+2/(Real.pi*c) :=
  (poissonKernel_div_weight_le hc x t).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (poissonKernel_le hc.le _) (by positivity)) _)

lemma integrable_weightedTensorPoisson {q : ℕ} (μ : Measure (Fin q→ℝ))
    [IsFiniteMeasure μ] {c : ℝ} (hc : 0<c) (x : Fin q→ℝ) :
    Integrable (fun t=>weightedTensorPoissonKernel c t x) μ := by
  apply (integrable_const (∏j,((1+2*(x j)^2)*(c*Real.pi⁻¹)+2/(Real.pi*c)))).mono'
  · exact ((continuous_weightedTensorPoissonKernel c).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro t
    rw [weightedTensorPoissonKernel,norm_prod]
    apply Finset.prod_le_prod (fun j _=>norm_nonneg _)
    intro j _
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg
      (poissonKernel_nonneg hc.le _) (nevanlinnaWeight_nonneg _))]
    exact weighted_poissonKernel_bounded hc _ _

lemma weightedCountingStateMeasure_poisson (s : AnchoredCountingState) {c : ℝ}
    (hc : 0<c) (x : ℝ) :
    (∫t,poissonKernel c (t-x)/nevanlinnaWeight t ∂weightedCountingStateMeasure s) =
      ∫t,poissonKernel c (t-x) ∂s.val.1.measure := by
  rw [weightedCountingStateMeasure,integral_withDensity_eq_integral_toReal_smul
    continuous_nevanlinnaWeight.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [ENNReal.toReal_ofReal (nevanlinnaWeight_nonneg t),smul_eq_mul]
  have hw : nevanlinnaWeight t≠0 := by dsimp [nevanlinnaWeight]; positivity
  exact mul_div_cancel₀ _ hw

/-- Finite weighted joint measures give exactly the original joint particle
Poisson moments, without assuming independent particle locations. -/
theorem weightedJointCountingMeasure_poisson {q : ℕ}
    (ν : Measure AnchoredCountingState) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    {c : ℝ} (hc : 0<c) (x : Fin q→ℝ) :
    (∫t,weightedTensorPoissonKernel c t x ∂weightedJointCountingMeasure ν q) =
      ∫s,∏j,(∫t,poissonKernel c (t-x j) ∂s.val.1.measure) ∂ν := by
  letI := isFiniteMeasure_weightedJointCountingMeasure ν ha he q
  have hm : Measurable (fun t=>weightedTensorPoissonKernel c t x) :=
    ((continuous_weightedTensorPoissonKernel c).comp
      (continuous_const.prodMk continuous_id)).measurable
  have h := integral_bind_real ν
    (fun s=>Measure.pi (fun _ : Fin q=>weightedCountingStateMeasure s))
    (measurable_weightedCountingStateMeasure_pi q) _ hm
    (integrable_weightedTensorPoisson (weightedJointCountingMeasure ν q) hc x)
    (fun s=>by
      letI : IsFiniteMeasure (Measure.pi (fun _ : Fin q=>weightedCountingStateMeasure s)) := by
        constructor
        rw [Measure.pi_univ]
        exact ENNReal.prod_lt_top (fun _ _=>measure_lt_top (weightedCountingStateMeasure s) _)
      exact integrable_weightedTensorPoisson _ hc x)
  rw [weightedJointCountingMeasure,h.2]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  letI : MeasureSpace ℝ := ⟨weightedCountingStateMeasure s⟩
  letI : IsFiniteMeasure (volume : Measure ℝ) := weightedCountingStateMeasure_finite s
  dsimp only [weightedTensorPoissonKernel]
  calc
    _ = ∏j,(∫t : ℝ,poissonKernel c (t-x j)/nevanlinnaWeight t ∂weightedCountingStateMeasure s) :=
      integral_fintype_prod_eq_prod (Fin q) (fun j (t : ℝ)=>poissonKernel c (t-x j)/nevanlinnaWeight t)
    _ = _ := Finset.prod_congr rfl (fun j _=>weightedCountingStateMeasure_poisson s hc _)

theorem weightedJointCountingMeasure_nevanlinna {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    {c : ℝ} (hc : 0<c) (x : Fin q→ℝ) :
    (∫t,weightedTensorPoissonKernel c t x ∂weightedJointCountingMeasure ν q) =
      ∫s,∏j,(anchoredNevanlinna s ((x j:ℂ)+(c⁻¹:ℝ)*Complex.I)).im/Real.pi ∂ν := by
  rw [weightedJointCountingMeasure_poisson ν ha he hc x]
  apply integral_congr_ae
  filter_upwards [anchoredNevanlinna_im_eq_poisson_ae ν hh ha he] with s hs
  exact Finset.prod_congr rfl (fun j _=>(hs c hc (x j)).symm)

end PolynomialWigner
