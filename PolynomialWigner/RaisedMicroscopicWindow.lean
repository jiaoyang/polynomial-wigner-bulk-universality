import PolynomialWigner.CompactMicroscopicContractions
import PolynomialWigner.SmallHeightMicroscopicEntries

/-! Every sufficiently small raised microscopic height lies in the proved ordinary-law strip. -/
noncomputable section
open Filter MeasureTheory
namespace PolynomialWigner
set_option maxHeartbeats 1000000

theorem eventually_guarded_raised_window (E σ a δ : ℝ)
    (hσ : 0<σ) (ha : 0<a) (hδ : 0<δ) (hδ1 : δ<1)
    (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) :
    ∀ᶠ N : ℕ in atTop,∀w∈K,
      |(guardedSpectralParameter N E σ w).re-E|≤a ∧
      (N:ℝ)^(δ/2-1)≤|(guardedSpectralParameter N E σ w).im| * (N:ℝ)^δ ∧
      |(guardedSpectralParameter N E σ w).im| * (N:ℝ)^δ≤1 := by
  obtain ⟨R,m,hR,hm,hgeom⟩ := compact_offReal_parameter_geometry K hK hoff
  filter_upwards [eventually_constant_le_nat_rpow (R/(a*σ)) 1 (by norm_num),
    eventually_constant_le_nat_rpow (σ/m) (δ/2) (half_pos hδ),
    eventually_constant_le_nat_rpow (R/σ) (1-δ) (by linarith),
    eventually_ge_atTop 1] with N hnreal hnlow hnup hN
  intro w hw
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hnσ : 0<(N:ℝ)*σ := mul_pos hNp hσ
  rw [guardedSpectralParameter_eq N E σ w (by omega) hσ.ne' (hoff w hw)]
  obtain ⟨hwR,hwm⟩ := hgeom w hw
  have himR : |w.im|≤R := (Complex.abs_im_le_norm w).trans hwR
  have he : |(spectralParameter N E σ w).im| * (N:ℝ)^δ=
      (|w.im|/σ)*(N:ℝ)^(δ-1) := by
    rw [spectralParameter_im,abs_div,abs_of_pos hnσ,Real.rpow_sub hNp,Real.rpow_one]
    field_simp [hσ.ne',hNp.ne']
    <;> simp [mul_comm]
  refine ⟨?_,?_,?_⟩
  · have hn : R≤(N:ℝ)*(a*σ) := by
      apply (div_le_iff₀ (mul_pos ha hσ)).mp
      simpa only [Real.rpow_one] using hnreal
    calc
      _ ≤ ‖spectralParameter N E σ w-(E:ℂ)‖ := by
        simpa only [Complex.sub_re,Complex.ofReal_re] using
          Complex.abs_re_le_norm (spectralParameter N E σ w-(E:ℂ))
      _ = ‖w‖/((N:ℝ)*σ) := by rw [spectralParameter_norm_sub,abs_of_pos hσ]
      _ ≤ R/((N:ℝ)*σ) := div_le_div_of_nonneg_right hwR hnσ.le
      _ ≤ a := (div_le_iff₀ hnσ).mpr (by nlinarith)
  · rw [he]
    have hgain : 1≤(m/σ)*(N:ℝ)^(δ/2) := by
      have hh := (div_le_iff₀ hm).mp hnlow
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hσ).mpr
      nlinarith
    calc
      (N:ℝ)^(δ/2-1) ≤ ((m/σ)*(N:ℝ)^(δ/2))*(N:ℝ)^(δ/2-1) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hNp.le _) hgain
      _ = (m/σ)*(N:ℝ)^(δ-1) := by
        rw [mul_assoc,←Real.rpow_add hNp]
        congr 2
        ring
      _ ≤ (|w.im|/σ)*(N:ℝ)^(δ-1) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hwm hσ.le)
          (Real.rpow_nonneg hNp.le _)
  · rw [he]
    calc
      _ ≤ (R/σ)*(N:ℝ)^(δ-1) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right himR hσ.le)
          (Real.rpow_nonneg hNp.le _)
      _ ≤ (N:ℝ)^(1-δ)*(N:ℝ)^(δ-1) :=
        mul_le_mul_of_nonneg_right hnup (Real.rpow_nonneg hNp.le _)
      _ = 1 := by rw [←Real.rpow_add hNp]; simp

end PolynomialWigner
