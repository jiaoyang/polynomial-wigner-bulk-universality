import PolynomialWigner.LoopEquations

/-! The deterministic normalization identities (4.46) and (4.49), valid
also at repeated spectral parameters and across half-planes. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {N : ℕ}

 theorem rescaled_reciprocal (eigenvalue : Fin N → ℝ) (E σ : ℝ)
    (hN : N≠0) (hσ : σ≠0) (w : ℂ) (i : Fin N) :
    (((rescaledParticles eigenvalue E σ i : ℝ):ℂ)-w)⁻¹=
      ((N:ℂ)*(σ:ℂ))⁻¹*((eigenvalue i:ℂ)-spectralParameter N E σ w)⁻¹ := by
  have hNc : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr hN
  have hσc : (σ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hσ
  have he : (((rescaledParticles eigenvalue E σ i : ℝ):ℂ)-w)=
      ((N:ℂ)*(σ:ℂ))*((eigenvalue i:ℂ)-spectralParameter N E σ w) := by
    simp only [rescaledParticles,spectralParameter,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast]
    field_simp [hNc,hσc]
    ring
  rw [he,mul_inv]

 theorem transpose_contraction_normalization (eigenvalue : Fin N → ℝ) (E σ : ℝ)
    (hN : N≠0) (hσ : σ≠0) (c w : ℂ) :
    (N:ℂ)⁻¹^2*(c/(σ:ℂ)^2)*(∑i,(((eigenvalue i:ℂ)-spectralParameter N E σ w)⁻¹)^2)=
      c*resolventDerivative (rescaledParticles eigenvalue E σ) w := by
  unfold resolventDerivative
  simp_rw [rescaled_reciprocal eigenvalue E σ hN hσ,mul_pow]
  simp only [←Finset.mul_sum,mul_inv,div_eq_mul_inv,inv_pow]
  ring

 theorem interaction_contraction_normalization (β : Beta)
    (eigenvalue : Fin N → ℝ) (E σ : ℝ) (hN : N≠0) (hσ : σ≠0) (c w v : ℂ) :
    (2/(β.value*(N:ℂ)^3*(σ:ℂ)))*(c/(σ:ℂ)^2)*
      (∑i,((eigenvalue i:ℂ)-spectralParameter N E σ w)⁻¹*
        (((eigenvalue i:ℂ)-spectralParameter N E σ v)⁻¹)^2)=
      (2/β.value)*c*interaction (rescaledParticles eigenvalue E σ) w v := by
  unfold interaction
  simp_rw [rescaled_reciprocal eigenvalue E σ hN hσ,mul_pow]
  have he (i : Fin N) :
      (((N:ℂ)*(σ:ℂ))⁻¹*((eigenvalue i:ℂ)-spectralParameter N E σ w)⁻¹)*
      (((N:ℂ)*(σ:ℂ))⁻¹^2*(((eigenvalue i:ℂ)-spectralParameter N E σ v)⁻¹)^2)=
      ((N:ℂ)*(σ:ℂ))⁻¹^3*(((eigenvalue i:ℂ)-spectralParameter N E σ w)⁻¹*
        (((eigenvalue i:ℂ)-spectralParameter N E σ v)⁻¹)^2) := by ring
  simp_rw [he]
  rw [←Finset.mul_sum]
  simp only [div_eq_mul_inv,mul_inv,inv_pow,mul_pow]
  ring

 theorem interaction_contraction_deriv_kernel (β : Beta)
    (eigenvalue : Fin N → ℝ) (E σ : ℝ) (hN : N≠0) (hσ : σ≠0) (c w v : ℂ) (hv : v.im≠0) :
    (2/(β.value*(N:ℂ)^3*(σ:ℂ)))*(c/(σ:ℂ)^2)*
      (∑i,((eigenvalue i:ℂ)-spectralParameter N E σ w)⁻¹*
        (((eigenvalue i:ℂ)-spectralParameter N E σ v)⁻¹)^2)=
      (2/β.value)*c*deriv (resolventKernel (rescaledParticles eigenvalue E σ) w) v := by
  rw [deriv_resolventKernel _ _ hv]
  exact interaction_contraction_normalization β eigenvalue E σ hN hσ c w v

end PolynomialWigner
