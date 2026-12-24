import PolynomialWigner.SpectralWindowDenominators
import PolynomialWigner.MicroscopicReciprocalFamily

/-! Normalized microscopic denominator families used by both scalar
contractions. All higher absolute sums follow from the first reciprocal sum. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner

def normalizedSpectralWeight {N : ℕ} (x : Fin N → ℝ) (E σ : ℝ) (w : ℂ) (q : ℕ) (i : Fin N) : ℂ :=
  ((N:ℂ)⁻¹*((x i:ℂ)-spectralParameter N E σ w)⁻¹)^q

 theorem normalizedSpectralWeight_sum_one {N : ℕ} (x : Fin N → ℝ) (E σ : ℝ) (w : ℂ) :
    (∑i,‖normalizedSpectralWeight x E σ w 1 i‖)=
      normalizedReciprocalSum x (spectralParameter N E σ w) := by
  simp only [normalizedSpectralWeight,pow_one,norm_mul,norm_inv,Complex.norm_natCast,
    ←Finset.mul_sum,normalizedReciprocalSum]

 theorem normalizedSpectralWeight_uniform_bound {Ω : Type*}
    (x : (N : ℕ) → Ω → Fin N → ℝ) (E σ m : ℝ) (hσ : 0<σ) (hm : 0<m)
    (w : ℕ → ℂ) (hw : ∀ᶠ N in atTop,m≤|(w N).im|) :
    ∀ᶠ N in atTop,∀ω i,‖normalizedSpectralWeight (x N ω) E σ (w N) 1 i‖≤σ/m := by
  filter_upwards [hw,eventually_ge_atTop 1] with N hwN hN
  intro ω i
  have hh := normalized_microscopic_reciprocal_bound (x N ω) E σ (by omega) hσ.ne' (w N)
    (abs_pos.mp (hm.trans_le hwN)) i
  simp only [abs_of_pos hσ] at hh
  simpa only [normalizedSpectralWeight,pow_one] using hh.trans (div_le_div_of_nonneg_left hσ.le hm hwN)

 theorem normalizedSpectralWeight_sum_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : (N : ℕ) → Ω → Fin N → ℝ) (E σ m : ℝ) (hσ : 0<σ) (hm : 0<m)
    (w : ℕ → ℂ) (hw : ∀ᶠ N in atTop,m≤|(w N).im|)
    (hrecip : StochasticallyDominated μ
      (fun N ω=>normalizedReciprocalSum (x N ω) (spectralParameter N E σ (w N))) (fun _=>1)) (q : ℕ) :
    StochasticallyDominated μ (fun N ω=>∑i,‖normalizedSpectralWeight (x N ω) E σ (w N) (q+1) i‖)
      (fun _=>1) := by
  apply (hrecip.const_mul ((σ/m)^q)).mono _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [normalizedSpectralWeight_uniform_bound x E σ m hσ hm w hw] with N hN
  intro ω
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (mul_nonneg (by positivity)
    (show 0≤normalizedReciprocalSum (x N ω) (spectralParameter N E σ (w N)) by
      unfold normalizedReciprocalSum; positivity))]
  have hh := sum_norm_power_le_sum_norm
    (normalizedSpectralWeight (x N ω) E σ (w N) 1) (σ/m) (by positivity) (hN ω) q
  rw [normalizedSpectralWeight_sum_one] at hh
  simpa only [normalizedSpectralWeight,pow_one] using hh

 theorem normalizedSpectralWeight_first_tail {Ω : Type*}
    (x : (N : ℕ) → Ω → Fin N → ℝ) (E σ R : ℝ) (hσ : 0<σ) (hR : 0≤R)
    (w : ℕ → ℂ) (hw : ∀ᶠ N in atTop,‖w N‖≤R) :
    ∀ᶠ N : ℕ in atTop,∀ω i,(N:ℝ)^(-(2:ℝ)/3) < |x N ω i-E| →
      ‖normalizedSpectralWeight (x N ω) E σ (w N) 1 i‖≤4*(N:ℝ)^(-(1:ℝ)/3) := by
  filter_upwards [microscopic_parameters_comparison_geometry E σ R hσ hR w hw,
    eventually_ge_atTop 1] with N hgeo hN
  intro ω i hi
  have hh := normalized_reciprocal_mesoscopic_window_tail N 1 (by omega) (x N ω i) E
    (spectralParameter N E σ (w N)) hi hgeo.1
  simp only [pow_one] at hh
  simpa only [normalizedSpectralWeight,pow_one] using hh.trans (by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg N) (-(1:ℝ)/3)])

 theorem normalizedSpectralWeight_second_tail {Ω : Type*}
    (x : (N : ℕ) → Ω → Fin N → ℝ) (E σ R : ℝ) (hσ : 0<σ) (hR : 0≤R)
    (w : ℕ → ℂ) (hw : ∀ᶠ N in atTop,‖w N‖≤R) :
    ∀ᶠ N : ℕ in atTop,∀ω i,(N:ℝ)^(-(2:ℝ)/3) < |x N ω i-E| →
      ‖normalizedSpectralWeight (x N ω) E σ (w N) 2 i‖≤4*(N:ℝ)^(-(1:ℝ)/3) := by
  filter_upwards [microscopic_parameters_comparison_geometry E σ R hσ hR w hw,
    eventually_ge_atTop 1] with N hgeo hN
  intro ω i hi
  exact normalized_reciprocal_sq_mesoscopic_window_tail N hN (x N ω i) E
    (spectralParameter N E σ (w N)) hi hgeo.1

end PolynomialWigner
