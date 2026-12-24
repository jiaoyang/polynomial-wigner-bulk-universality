import PolynomialWigner.PoissonPairApproximation
import PolynomialWigner.WeightedPoissonApproximation

/-! A uniform finite-measure envelope for the diagonal Poisson-square recovery.
The weights make the argument apply to locally finite counting measures. -/
noncomputable section
open scoped Topology CompactlySupported ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
set_option maxHeartbeats 1200000

def weightedPoissonKernel (c x a : ℝ) : ℝ :=
  poissonKernel c (a-x)/nevanlinnaWeight a

theorem weightedPoissonKernel_nonneg {c : ℝ} (hc : 0≤c) (x a : ℝ) :
    0≤weightedPoissonKernel c x a :=
  div_nonneg (poissonKernel_nonneg hc _) (nevanlinnaWeight_nonneg _)

theorem continuous_weightedPoissonKernel (c : ℝ) :
    Continuous (fun p:ℝ×ℝ=>weightedPoissonKernel c p.1 p.2) := by
  unfold weightedPoissonKernel
  exact ((continuous_poissonKernel c).comp (continuous_snd.sub continuous_fst)).div
    (continuous_nevanlinnaWeight.comp continuous_snd) (fun p=>by dsimp [nevanlinnaWeight]; positivity)

theorem weightedPoissonKernel_bound {c x a : ℝ} (hc : 0<c) :
    weightedPoissonKernel c x a ≤ (1+2*x^2)*(c*Real.pi⁻¹)+2/(Real.pi*c) := by
  exact (poissonKernel_div_weight_le hc x a).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (poissonKernel_le hc.le _) (by positivity)) _)

theorem weightedPoissonKernel_bound_on_compact (f : ℝ →C_c ℝ) :
    ∃B:ℝ,0≤B ∧ ∀c:ℝ,1≤c → ∀x a:ℝ,f x≠0 → weightedPoissonKernel c x a≤B*c := by
  obtain ⟨R,hR⟩ := f.hasCompactSupport.isBounded.exists_norm_le
  refine ⟨(3+2*R^2)/Real.pi,by positivity,?_⟩
  intro c hc x a hx
  have hc0 : 0<c := lt_of_lt_of_le zero_lt_one hc
  have hxR : |x|≤R := by simpa only [Real.norm_eq_abs] using hR x (subset_tsupport f hx)
  have hx2 : x^2≤R^2 := by nlinarith [(abs_le.mp hxR).1,(abs_le.mp hxR).2]
  have hc1 : 2/(Real.pi*c)≤2/Real.pi :=
    div_le_div_of_nonneg_left (by norm_num) Real.pi_pos (by nlinarith [Real.pi_pos])
  have hc2 : 2/Real.pi≤(2/Real.pi)*c := le_mul_of_one_le_right (by positivity) hc
  calc
    _ ≤ (1+2*x^2)*(c*Real.pi⁻¹)+2/(Real.pi*c) := weightedPoissonKernel_bound hc0
    _ ≤ (1+2*R^2)*(c*Real.pi⁻¹)+(2/Real.pi)*c := by
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (hc1.trans hc2)
    _ = _ := by ring

theorem integrable_weightedPoissonKernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    {c : ℝ} (hc : 0<c) (x : ℝ) : Integrable (weightedPoissonKernel c x) μ := by
  apply (integrable_const ((1+2*x^2)*(c*Real.pi⁻¹)+2/(Real.pi*c))).mono'
  · exact ((continuous_weightedPoissonKernel c).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall (fun a=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (weightedPoissonKernel_nonneg hc.le _ _)]
      exact weightedPoissonKernel_bound hc)

def weightedPoissonPairIntegral (f : ℝ →C_c ℝ) (c a b : ℝ) : ℝ :=
  poissonPairIntegral f c a b/(nevanlinnaWeight a*nevanlinnaWeight b)

theorem weightedPoissonPairIntegral_eq (f : ℝ →C_c ℝ) (c a b : ℝ) :
    weightedPoissonPairIntegral f c a b =
      c⁻¹*∫x,weightedPoissonKernel c x a*weightedPoissonKernel c x b*f x := by
  unfold weightedPoissonPairIntegral poissonPairIntegral weightedPoissonKernel
  rw [show c⁻¹*(∫x,poissonKernel c (a-x)*poissonKernel c (b-x)*f x)/
      (nevanlinnaWeight a*nevanlinnaWeight b)=
      c⁻¹*((∫x,poissonKernel c (a-x)*poissonKernel c (b-x)*f x)/
      (nevanlinnaWeight a*nevanlinnaWeight b)) by ring,← integral_div]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x=>by dsimp only; ring)

theorem integrable_weightedPoissonPair (f : ℝ →C_c ℝ) (c a b : ℝ) :
    Integrable (fun x=>weightedPoissonKernel c x a*weightedPoissonKernel c x b*f x) := by
  convert (integrable_poissonPair f c a b).div_const (nevanlinnaWeight a*nevanlinnaWeight b) using 1
  ext x
  unfold weightedPoissonKernel
  ring

theorem exists_weightedPoissonPairIntegral_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀c:ℝ,1≤c → ∀a b:ℝ,‖weightedPoissonPairIntegral f c a b‖≤C := by
  let g : ℝ →C_c ℝ := ⟨⟨fun x=>‖f x‖,f.continuous.norm⟩,f.hasCompactSupport.norm⟩
  obtain ⟨B,hB,hb⟩ := weightedPoissonKernel_bound_on_compact f
  obtain ⟨C,hC,hc⟩ := exists_weighted_poisson_convolution_bound g
  refine ⟨B*C,mul_nonneg hB hC,?_⟩
  intro c hc1 a b
  have hc0 : 0<c := lt_of_lt_of_le zero_lt_one hc1
  have hib : Integrable (fun x=>weightedPoissonKernel c x b*‖f x‖) := by
    convert (integrable_poissonKernel_mul g hc0 b).div_const (nevanlinnaWeight b) using 1
    ext x
    dsimp [g,weightedPoissonKernel]
    ring
  have hbint : (∫x,weightedPoissonKernel c x b*‖f x‖)≤C := by
    have h := hc c hc1 b
    have hw : 0<nevanlinnaWeight b := by dsimp [nevanlinnaWeight]; positivity
    change ‖∫x,poissonKernel c (b-x)*‖f x‖‖/nevanlinnaWeight b≤C at h
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun x=>
      mul_nonneg (poissonKernel_nonneg hc0.le _) (norm_nonneg _))] at h
    convert h using 1
    rw [← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x=>by dsimp [weightedPoissonKernel,g]; ring)
  rw [weightedPoissonPairIntegral_eq,norm_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc0)]
  calc
    _ ≤ c⁻¹*(∫x,‖weightedPoissonKernel c x a*weightedPoissonKernel c x b*f x‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ c⁻¹*(∫x,(B*c)*(weightedPoissonKernel c x b*‖f x‖)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply integral_mono (integrable_weightedPoissonPair f c a b).norm (hib.const_mul _)
      intro x
      dsimp only
      by_cases hx : f x=0
      · simp [hx]
      · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
          (weightedPoissonKernel_nonneg hc0.le _ _) (weightedPoissonKernel_nonneg hc0.le _ _))]
        nlinarith [mul_le_mul_of_nonneg_right (hb c hc1 x a hx)
          (mul_nonneg (weightedPoissonKernel_nonneg hc0.le x b) (norm_nonneg (f x)))]
    _ = B*(∫x,weightedPoissonKernel c x b*‖f x‖) := by rw [integral_const_mul]; field_simp; ring
    _ ≤ B*C := mul_le_mul_of_nonneg_left hbint hB

theorem tendsto_weightedPoissonPairIntegral (f : ℝ →C_c ℝ) (a b : ℝ) :
    Tendsto (fun c:ℝ=>weightedPoissonPairIntegral f c a b) atTop
      (𝓝 ((2*Real.pi)⁻¹*(if a=b then f a/(nevanlinnaWeight a*nevanlinnaWeight b) else 0))) := by
  have h := (tendsto_poissonPairIntegral f a b).div_const (nevanlinnaWeight a*nevanlinnaWeight b)
  convert h using 1
  by_cases hab : a=b <;> simp [hab,div_eq_mul_inv,mul_assoc]

end PolynomialWigner
