import PolynomialWigner.CoordinateBlockMoments
import PolynomialWigner.EntryCumulant

/-! Actual bounded entry truncation, centering, and tail estimates. These
lemmas keep the original moment constants separate from growing trace orders. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner

def truncateEntry (R : ℝ) (z : ℂ) : ℂ := if ‖z‖≤R then z else 0

theorem measurable_truncateEntry (R : ℝ) : Measurable (truncateEntry R) :=
  measurable_id.ite (isClosed_le continuous_norm continuous_const).measurableSet measurable_const

theorem norm_truncateEntry_le_norm (R : ℝ) (z : ℂ) : ‖truncateEntry R z‖≤‖z‖ := by
  unfold truncateEntry
  split_ifs <;> simp

theorem norm_truncateEntry_le {R : ℝ} (hR : 0≤R) (z : ℂ) : ‖truncateEntry R z‖≤R := by
  unfold truncateEntry
  split_ifs with h
  · exact h
  · simpa using hR

@[simp] theorem truncateEntry_star (R : ℝ) (z : ℂ) :
    truncateEntry R (star z)=star (truncateEntry R z) := by
  simp only [truncateEntry,norm_star]
  split_ifs <;> simp

theorem integrable_truncateEntry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f μ) (R : ℝ) :
    Integrable (fun x=>truncateEntry R (f x)) μ := by
  apply hf.mono
    ((measurable_truncateEntry R).comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  exact Eventually.of_forall (fun x=>norm_truncateEntry_le_norm R (f x))

theorem integrable_norm_truncateEntry_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} (hf : Measurable f) (q : ℕ)
    (hq : Integrable (fun x=>‖f x‖^q) μ) (R : ℝ) :
    Integrable (fun x=>‖truncateEntry R (f x)‖^q) μ := by
  apply hq.mono' (((measurable_truncateEntry R).comp hf).norm.pow_const q).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_truncateEntry_le_norm R (f x)) q

def centeredTruncateEntry {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (R : ℝ) (f : Ω → ℂ) (x : Ω) : ℂ :=
  truncateEntry R (f x)-∫y,truncateEntry R (f y) ∂μ

theorem measurable_centeredTruncateEntry {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (R : ℝ) {f : Ω → ℂ} (hf : Measurable f) :
    Measurable (centeredTruncateEntry μ R f) :=
  ((measurable_truncateEntry R).comp hf).sub measurable_const

theorem integrable_centeredTruncateEntry {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ}
    (hf : Integrable f μ) (R : ℝ) : Integrable (centeredTruncateEntry μ R f) μ :=
  (integrable_truncateEntry hf R).sub (integrable_const _)

theorem integral_centeredTruncateEntry {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ}
    (hf : Integrable f μ) (R : ℝ) : ∫x,centeredTruncateEntry μ R f x ∂μ = 0 := by
  simp only [centeredTruncateEntry]
  rw [integral_sub (integrable_truncateEntry hf R) (integrable_const _)]
  simp

theorem norm_centeredTruncateEntry_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {R : ℝ} (hR : 0≤R)
    (f : Ω → ℂ) (x : Ω) : ‖centeredTruncateEntry μ R f x‖≤2*R := by
  have hi : ‖∫y,truncateEntry R (f y) ∂μ‖≤R := by
    simpa using norm_integral_le_of_norm_le_const (μ:=μ)
      (Eventually.of_forall (fun y=>norm_truncateEntry_le hR (f y)))
  exact (norm_sub_le _ _).trans (by linarith [norm_truncateEntry_le hR (f x)])

theorem integrable_norm_centeredTruncateEntry_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ}
    (hf : Measurable f) {R : ℝ} (hR : 0≤R) (q : ℕ) :
    Integrable (fun x=>‖centeredTruncateEntry μ R f x‖^q) μ := by
  apply (integrable_const ((2*R)^q)).mono'
    ((measurable_centeredTruncateEntry μ R hf).norm.pow_const q).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_centeredTruncateEntry_le μ hR f x) q

/-- Centering costs only a factor four in the variance, uniformly in cutoff. -/
theorem integral_norm_centeredTruncateEntry_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ}
    (hf : Measurable f) (hi : Integrable f μ)
    (h2 : Integrable (fun x=>‖f x‖^2) μ) {R : ℝ} (hR : 0≤R) :
    (∫x,‖centeredTruncateEntry μ R f x‖^2 ∂μ) ≤ 4*∫x,‖f x‖^2 ∂μ := by
  have ht := integrable_truncateEntry hi R
  have ht2 := integrable_norm_truncateEntry_pow hf 2 h2 R
  have hj := norm_integral_nat_pow_le μ 2 ht ht2
  have hmean : (∫x,‖truncateEntry R (f x)‖^2 ∂μ)≤∫x,‖f x‖^2 ∂μ :=
    integral_mono ht2 h2 (fun x=>pow_le_pow_left₀ (norm_nonneg _)
      (norm_truncateEntry_le_norm R (f x)) 2)
  calc
    _ ≤ ∫x,2*(‖truncateEntry R (f x)‖^2+‖∫y,truncateEntry R (f y) ∂μ‖^2) ∂μ := by
      apply integral_mono (integrable_norm_centeredTruncateEntry_pow hf hR 2)
        ((ht2.add (integrable_const _)).const_mul 2)
      intro x
      dsimp only [Pi.add_apply]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
        (by nlinarith [sq_nonneg (‖truncateEntry R (f x)‖-‖∫y,truncateEntry R (f y) ∂μ‖)])
    _ = 2*((∫x,‖truncateEntry R (f x)‖^2 ∂μ)+‖∫y,truncateEntry R (f y) ∂μ‖^2) := by
      rw [integral_const_mul,integral_add ht2 (integrable_const _)]
      simp
    _ ≤ _ := by linarith

/-- Growing moments use the fixed second-moment bound and the deterministic cutoff. -/
theorem integral_norm_centeredTruncateEntry_pow_add_two_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ}
    (hf : Measurable f) (hi : Integrable f μ)
    (h2 : Integrable (fun x=>‖f x‖^2) μ) {R : ℝ} (hR : 0≤R) (p : ℕ) :
    (∫x,‖centeredTruncateEntry μ R f x‖^(p+2) ∂μ) ≤
      (2*R)^p*(4*∫x,‖f x‖^2 ∂μ) := by
  calc
    _ ≤ ∫x,(2*R)^p*‖centeredTruncateEntry μ R f x‖^2 ∂μ := by
      apply integral_mono (integrable_norm_centeredTruncateEntry_pow hf hR (p+2))
        ((integrable_norm_centeredTruncateEntry_pow hf hR 2).const_mul _)
      intro x
      dsimp only
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_centeredTruncateEntry_le μ hR f x) p) (sq_nonneg _)
    _ = (2*R)^p*(∫x,‖centeredTruncateEntry μ R f x‖^2 ∂μ) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_norm_centeredTruncateEntry_sq_le hf hi h2 hR)
      (pow_nonneg (by positivity) _)

/-- A high original moment controls the deterministic bias introduced by truncation. -/
theorem norm_integral_truncateEntry_le_tail_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} (hi : Integrable f μ) (hc : ∫x,f x ∂μ=0)
    (p : ℕ) (hp : Integrable (fun x=>‖f x‖^(p+1)) μ) {R : ℝ} (hR : 0<R) :
    ‖∫x,truncateEntry R (f x) ∂μ‖≤(∫x,‖f x‖^(p+1) ∂μ)/R^p := by
  have he : (∫x,truncateEntry R (f x) ∂μ) = -(∫x,f x-truncateEntry R (f x) ∂μ) := by
    rw [integral_sub hi (integrable_truncateEntry hi R),hc]
    simp
  rw [he,norm_neg]
  calc
    _ ≤ ∫x,‖f x‖^(p+1)/R^p ∂μ := by
      apply norm_integral_le_of_norm_le (hp.div_const _)
      filter_upwards [] with x
      unfold truncateEntry
      split_ifs with hx
      · simp only [sub_self,norm_zero]
        positivity
      · rw [sub_zero,le_div_iff₀ (pow_pos hR p),pow_succ]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hR.le (le_of_not_ge hx) p) (norm_nonneg (f x))
    _ = _ := by simp only [div_eq_mul_inv,integral_mul_const]

end PolynomialWigner
