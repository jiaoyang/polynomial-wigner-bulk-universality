import PolynomialWigner.PoissonApproximation

/-! The squared Cauchy kernel is a genuine approximate identity. Its exact
mass π/2 is proved by an antiderivative, not assumed as a normalization. -/
noncomputable section
open scoped Topology CompactlySupported
open MeasureTheory Filter Bornology
namespace PolynomialWigner
set_option maxHeartbeats 800000

theorem integrable_inv_one_add_sq_squared :
    Integrable (fun x : ℝ => ((1+x^2)⁻¹)^2) := by
  apply integrable_inv_one_add_sq.mono'
    ((continuous_const.add (continuous_id.pow 2)).inv₀ (fun x=>by positivity) |>.pow 2 |>.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h0 : 0≤(1+x^2)⁻¹ := by positivity
  have h1 : (1+x^2)⁻¹≤1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  change ((1+x^2)⁻¹)^2≤(1+x^2)⁻¹
  nlinarith

theorem tendsto_self_div_one_add_sq :
    Tendsto (fun x : ℝ=>x/(1+x^2)) (cobounded ℝ) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := cauchyDensity_decay.const_mul Real.pi
  convert h using 1
  · funext x
    simp only [norm_div,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<1+x^2),
      Module.finrank_self,pow_one,cauchyDensity]
    field_simp
    ring
  · simp

theorem hasDerivAt_squareCauchyPrimitive (x : ℝ) :
    HasDerivAt (fun t : ℝ=>(Real.arctan t+t/(1+t^2))/2) (((1+x^2)⁻¹)^2) x := by
  have hx : 1+x^2≠0 := by positivity
  have h := ((Real.hasDerivAt_arctan' x).add
    ((hasDerivAt_id x).div ((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2)) hx)).div_const 2
  convert h using 1 <;> field_simp <;> ring

theorem integral_inv_one_add_sq_squared :
    (∫x : ℝ,((1+x^2)⁻¹)^2)=Real.pi/2 := by
  have ht := tendsto_self_div_one_add_sq
  rw [Metric.cobounded_eq_cocompact] at ht
  have htop : Tendsto (fun t : ℝ=>(Real.arctan t+t/(1+t^2))/2) atTop (𝓝 (Real.pi/4)) := by
    convert ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).add
      (ht.mono_left atTop_le_cocompact)).div_const 2 using 1 <;> ring
  have hbot : Tendsto (fun t : ℝ=>(Real.arctan t+t/(1+t^2))/2) atBot (𝓝 (-Real.pi/4)) := by
    convert ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).add
      (ht.mono_left atBot_le_cocompact)).div_const 2 using 1 <;> ring
  have h := integral_of_hasDerivAt_of_tendsto hasDerivAt_squareCauchyPrimitive
    integrable_inv_one_add_sq_squared hbot htop
  linarith

def squaredCauchyDensity (x : ℝ) : ℝ := (2/Real.pi)*((1+x^2)⁻¹)^2

def squaredPoissonKernel (c x : ℝ) : ℝ := c*squaredCauchyDensity (c*x)

theorem squaredCauchyDensity_nonneg (x : ℝ) : 0≤squaredCauchyDensity x := by
  unfold squaredCauchyDensity
  positivity

theorem continuous_squaredCauchyDensity : Continuous squaredCauchyDensity := by
  exact continuous_const.mul
    (((continuous_const.add (continuous_id.pow 2)).inv₀ (fun x=>by positivity)).pow 2)

theorem integrable_squaredCauchyDensity : Integrable squaredCauchyDensity :=
  integrable_inv_one_add_sq_squared.const_mul _

theorem integral_squaredCauchyDensity : (∫x,squaredCauchyDensity x)=1 := by
  simp only [squaredCauchyDensity,integral_const_mul,integral_inv_one_add_sq_squared]
  field_simp

theorem squaredCauchyDensity_decay :
    Tendsto (fun x : ℝ=>‖x‖^Module.finrank ℝ ℝ*squaredCauchyDensity x)
      (cobounded ℝ) (𝓝 0) := by
  have ht := cauchyDensity_decay.const_mul 2
  apply squeeze_zero' (Eventually.of_forall (fun x=>
    mul_nonneg (pow_nonneg (norm_nonneg x) _) (squaredCauchyDensity_nonneg x))) ?_ (by simpa using ht)
  apply Eventually.of_forall
  intro x
  simp only [Module.finrank_self,pow_one,squaredCauchyDensity,cauchyDensity]
  have h0 : 0≤(1+x^2)⁻¹ := by positivity
  have h1 : (1+x^2)⁻¹≤1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  have hs : ((1+x^2)⁻¹)^2≤(1+x^2)⁻¹ := by nlinarith
  calc
    _ ≤ ‖x‖*((2/Real.pi)*(1+x^2)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) (norm_nonneg _)
    _ = _ := by rw [Real.norm_eq_abs]; ring

theorem tendsto_squaredPoissonKernel_integral (f : ℝ →C_c ℝ) (a : ℝ) :
    Tendsto (fun c : ℝ=>∫x,squaredPoissonKernel c (a-x)*f x) atTop (𝓝 (f a)) := by
  simpa only [Module.finrank_self,pow_one,smul_eq_mul,squaredPoissonKernel] using
    tendsto_integral_comp_smul_smul_of_integrable' squaredCauchyDensity_nonneg
      integral_squaredCauchyDensity squaredCauchyDensity_decay
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
      f.continuous.continuousAt (x₀:=a)

end PolynomialWigner
