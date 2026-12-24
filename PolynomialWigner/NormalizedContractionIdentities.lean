import PolynomialWigner.NormalizedSpectralWeights
import PolynomialWigner.OverlapWindowContractions

/-! Exact normalization of the spectral covariance kernels. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {N : ℕ}

 theorem normalized_weightedSpectralKernel (c : Fin N → Fin N → ℂ)
    (x : Fin N → ℝ) (E σ : ℝ) (w z : ℂ) (q : ℕ) :
    weightedSpectralKernel c (normalizedSpectralWeight x E σ w 1) (normalizedSpectralWeight x E σ z q)=
      (N:ℂ)⁻¹^(q+1)*∑i,∑j,
        (((x i:ℂ)-spectralParameter N E σ w)⁻¹*(((x j:ℂ)-spectralParameter N E σ z)⁻¹)^q)*c i j := by
  simp only [weightedSpectralKernel,normalizedSpectralWeight,pow_one,mul_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

 theorem normalized_spectral_diagonal (x : Fin N → ℝ) (E σ : ℝ) (w z : ℂ) (q : ℕ) :
    (∑i,normalizedSpectralWeight x E σ w 1 i*normalizedSpectralWeight x E σ z q i)=
      (N:ℂ)⁻¹^(q+1)*∑i,((x i:ℂ)-spectralParameter N E σ w)⁻¹*
        (((x i:ℂ)-spectralParameter N E σ z)⁻¹)^q := by
  simp only [normalizedSpectralWeight,pow_one,mul_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

 theorem normalized_spectral_abs_sum (x : Fin N → ℝ) (E σ : ℝ) (w : ℂ) (q : ℕ) :
    (∑i,‖normalizedSpectralWeight x E σ w q i‖)=
      (N:ℝ)⁻¹^q*∑i,‖((x i:ℂ)-spectralParameter N E σ w)⁻¹‖^q := by
  simp only [normalizedSpectralWeight,norm_pow,norm_mul,norm_inv,Complex.norm_natCast,mul_pow,←Finset.mul_sum]

 theorem interaction_normalization_factor (β : Beta) (σ : ℝ) :
    (2/(β.value*(N:ℂ)^3*(σ:ℂ)))=(2/(β.value*(σ:ℂ)))*(N:ℂ)⁻¹^3 := by
  simp only [div_eq_mul_inv,mul_inv,inv_pow]
  ring

 theorem norm_interaction_normalization_factor (β : Beta) (σ : ℝ) :
    ‖(2/(β.value*(N:ℂ)^3*(σ:ℂ)))‖=‖(2/(β.value*(σ:ℂ)))‖*(N:ℝ)⁻¹^3 := by
  rw [interaction_normalization_factor,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]

 theorem normalized_transpose_main (x : Fin N → ℝ) (E σ : ℝ)
    (hN : N≠0) (hσ : σ≠0) (c w : ℂ) :
    (c/(σ:ℂ)^2)*(∑i,normalizedSpectralWeight x E σ w 1 i*normalizedSpectralWeight x E σ w 1 i)=
      c*resolventDerivative (rescaledParticles x E σ) w := by
  rw [normalized_spectral_diagonal]
  simp only [pow_one]
  have he : (∑i,((x i:ℂ)-spectralParameter N E σ w)⁻¹*((x i:ℂ)-spectralParameter N E σ w)⁻¹)=
      ∑i,(((x i:ℂ)-spectralParameter N E σ w)⁻¹)^2 := by simp only [pow_two]
  rw [he]
  simpa only [show 1+1=2 by rfl,mul_left_comm,mul_assoc] using transpose_contraction_normalization x E σ hN hσ c w

 theorem normalized_interaction_main (β : Beta) (x : Fin N → ℝ) (E σ : ℝ)
    (hN : N≠0) (hσ : σ≠0) (c w z : ℂ) :
    (2/(β.value*(σ:ℂ)))*((c/(σ:ℂ)^2)*
      (∑i,normalizedSpectralWeight x E σ w 1 i*normalizedSpectralWeight x E σ z 2 i))=
      (2/β.value)*c*interaction (rescaledParticles x E σ) w z := by
  rw [normalized_spectral_diagonal]
  rw [←interaction_contraction_normalization β x E σ hN hσ c w z,interaction_normalization_factor]
  ring

end PolynomialWigner
