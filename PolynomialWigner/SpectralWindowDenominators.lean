import PolynomialWigner.MesoscopicCounting
import PolynomialWigner.ContractionNormalization

/-! Pointwise denominator bounds for the normalized finite sums in
Proposition 4.7. These estimates require no spectral-label union bound. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- Outside a window, moving the spectral parameter by half the window width
leaves at least half the original real denominator. -/
theorem reciprocal_spectral_window_tail (a E t : ℝ) (z : ℂ)
    (ht : 0<t) (ha : t< |a-E|) (hz : ‖z-(E:ℂ)‖≤t/2) :
    ‖((a:ℂ)-z)⁻¹‖≤2/t := by
  have hden : t/2≤‖(a:ℂ)-z‖ := (by linarith : t/2≤|a-E|/2).trans
    (half_distance_le_spectral_denominator a E z (hz.trans (by linarith)))
  rw [norm_inv]
  calc
    _ ≤ (t/2)⁻¹ := inv_anti₀ (by positivity) hden
    _ = _ := by field_simp

/-- Imaginary displacement gives a uniform reciprocal bound at every label. -/
theorem reciprocal_spectral_im_bound (a : ℝ) (z : ℂ) (hz : z.im≠0) :
    ‖((a:ℂ)-z)⁻¹‖≤|z.im|⁻¹ := by
  have hd : |z.im|≤‖(a:ℂ)-z‖ := by
    simpa using Complex.abs_im_le_norm ((a:ℂ)-z)
  rw [norm_inv]
  exact inv_anti₀ (abs_pos.mpr hz) hd

/-- The exterior bound for any positive or zero power of a normalized
reciprocal, covering both denominator types in the interaction channel. -/
theorem normalized_reciprocal_spectral_window_tail (N q : ℕ)
    (a E t : ℝ) (z : ℂ) (ht : 0<t) (ha : t< |a-E|)
    (hz : ‖z-(E:ℂ)‖≤t/2) :
    ‖((N:ℂ)⁻¹*((a:ℂ)-z)⁻¹)^q‖≤(2*(N:ℝ)⁻¹/t)^q := by
  rw [norm_pow,norm_mul,norm_inv,Complex.norm_natCast]
  apply pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (norm_nonneg _))
  calc
    _ ≤ (N:ℝ)⁻¹*(2/t) := mul_le_mul_of_nonneg_left
      (reciprocal_spectral_window_tail a E t z ht ha hz) (by positivity)
    _ = _ := by ring

/-- At the physical microscopic parameter the normalized denominator is
uniformly bounded by the fixed density divided by the imaginary gap. -/
theorem normalized_microscopic_reciprocal_bound {N : ℕ}
    (eigenvalue : Fin N → ℝ) (E σ : ℝ) (hN : N≠0) (hσ : σ≠0)
    (w : ℂ) (hw : w.im≠0) (i : Fin N) :
    ‖(N:ℂ)⁻¹*((eigenvalue i:ℂ)-spectralParameter N E σ w)⁻¹‖≤|σ|/|w.im| := by
  have he : (N:ℂ)⁻¹*((eigenvalue i:ℂ)-spectralParameter N E σ w)⁻¹=
      (σ:ℂ)*(((rescaledParticles eigenvalue E σ i:ℝ):ℂ)-w)⁻¹ := by
    rw [rescaled_reciprocal eigenvalue E σ hN hσ,mul_inv]
    rw [show (σ:ℂ)*((N:ℂ)⁻¹*(σ:ℂ)⁻¹*((eigenvalue i:ℂ)-spectralParameter N E σ w)⁻¹)=
        ((σ:ℂ)*(σ:ℂ)⁻¹)*((N:ℂ)⁻¹*((eigenvalue i:ℂ)-spectralParameter N E σ w)⁻¹) by ring,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ),one_mul]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left
    (reciprocal_spectral_im_bound (rescaledParticles eigenvalue E σ i) w hw) (abs_nonneg σ)).trans_eq
      (by rw [div_eq_mul_inv])

/-- At the mesoscopic window used in the article, every normalized exterior
reciprocal gains the factor N⁻¹/³. -/
theorem normalized_reciprocal_mesoscopic_window_tail (N q : ℕ) (hN : N≠0)
    (a E : ℝ) (z : ℂ) (ha : (N:ℝ)^(-(2:ℝ)/3)< |a-E|)
    (hz : ‖z-(E:ℂ)‖≤(N:ℝ)^(-(2:ℝ)/3)/2) :
    ‖((N:ℂ)⁻¹*((a:ℂ)-z)⁻¹)^q‖≤(2*(N:ℝ)^(-(1:ℝ)/3))^q := by
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have he : 2*(N:ℝ)⁻¹/(N:ℝ)^(-(2:ℝ)/3)=2*(N:ℝ)^(-(1:ℝ)/3) := by
    rw [div_eq_mul_inv,←Real.rpow_neg_one,←Real.rpow_neg hn.le, mul_assoc,
      ←Real.rpow_add hn]
    norm_num
  simpa only [he] using normalized_reciprocal_spectral_window_tail N q a E
    ((N:ℝ)^(-(2:ℝ)/3)) z (Real.rpow_pos_of_pos hn _) ha hz

/-- The squared normalized tail is also bounded at the common N⁻¹/³
scale used to combine the two interaction denominators. -/
theorem normalized_reciprocal_sq_mesoscopic_window_tail (N : ℕ) (hN : 1≤N)
    (a E : ℝ) (z : ℂ) (ha : (N:ℝ)^(-(2:ℝ)/3)< |a-E|)
    (hz : ‖z-(E:ℂ)‖≤(N:ℝ)^(-(2:ℝ)/3)/2) :
    ‖((N:ℂ)⁻¹*((a:ℂ)-z)⁻¹)^2‖≤4*(N:ℝ)^(-(1:ℝ)/3) := by
  have hn : 1≤(N:ℝ) := by exact_mod_cast hN
  have hs : (N:ℝ)^(-(1:ℝ)/3)≤1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (show -(1:ℝ)/3≤0 by norm_num)
  have hp := Real.rpow_nonneg (Nat.cast_nonneg N) (-(1:ℝ)/3)
  apply (normalized_reciprocal_mesoscopic_window_tail N 2 (by omega) a E z ha hz).trans
  nlinarith

/-- An absolute reciprocal sum also controls every higher power when each
normalized reciprocal has a fixed bound. -/
theorem sum_norm_power_le_sum_norm {ι : Type*} [Fintype ι]
    (f : ι → ℂ) (M : ℝ) (hM : 0≤M) (hf : ∀i,‖f i‖≤M) (q : ℕ) :
    (∑i,‖f i^(q+1)‖)≤M^q*(∑i,‖f i‖) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_pow,pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf i) q) (norm_nonneg _)

end PolynomialWigner
