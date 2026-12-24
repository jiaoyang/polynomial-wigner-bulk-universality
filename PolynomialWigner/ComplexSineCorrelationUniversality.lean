import PolynomialWigner.ComplexBulkUniversality
import PolynomialWigner.UnitarySineCorrelationUniversality

/-! Literal sine-determinant expectations and universality for complex compact tests. -/
noncomputable section
open scoped Topology
open MeasureTheory Filter
namespace PolynomialWigner
universe u
variable {k : ℕ}

theorem unitaryGaussianTarget_complexFactorialExpectation {q : ℕ}
    (φ : C((Fin q→ℝ),ℂ)) (hφ : HasCompactSupport φ) :
    unitaryGaussianTarget.complexFactorialExpectation q φ =
      ∫x : Fin q→ℝ,φ x*((Matrix.det (fun i j=>sineKernel (x i) (x j)) : ℝ) : ℂ) := by
  have hd : Continuous (fun x : Fin q→ℝ => Matrix.det (fun i j=>sineKernel (x i) (x j))) := by
    have he : (sineCorrelationDensity : (Fin q→ℝ)→ℝ) =
        (fun x=>Matrix.det (fun i j=>sineKernel (x i) (x j))) :=
      funext sineCorrelationDensity_eq_det
    rw [←he]
    exact continuous_sineCorrelationDensity q
  have hi : Integrable (fun x : Fin q→ℝ => φ x*((Matrix.det (fun i j=>sineKernel (x i) (x j)) : ℝ) : ℂ)) :=
    (φ.continuous.mul (Complex.continuous_ofReal.comp hd)).integrable_of_hasCompactSupport hφ.mul_right
  apply Complex.ext
  · rw [TargetProcess.complexFactorialExpectation_re _ φ hφ]
    have hr := unitaryGaussianTarget_factorialExpectation
        (⟨fun x=>(φ x).re,Complex.continuous_re.comp φ.continuous⟩ : C((Fin q→ℝ),ℝ))
        (hφ.comp_left (g:=Complex.re) rfl)
    change unitaryGaussianTarget.factorialExpectation q (fun x=>(φ x).re) = _ at hr
    rw [hr]
    have h := integral_re hi
    simpa only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero] using h
  · rw [TargetProcess.complexFactorialExpectation_im _ φ hφ]
    have hr := unitaryGaussianTarget_factorialExpectation
        (⟨fun x=>(φ x).im,Complex.continuous_im.comp φ.continuous⟩ : C((Fin q→ℝ),ℝ))
        (hφ.comp_left (g:=Complex.im) rfl)
    change unitaryGaussianTarget.factorialExpectation q (fun x=>(φ x).im) = _ at hr
    rw [hr]
    have h := integral_im hi
    simpa only [RCLike.im_to_complex,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_add] using h

theorem noncomposite_unitary_complex_sine_universality
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p)
    (hncmp : Noncomposite p) :
    ∃T : Set ℝ,T.Finite ∧ ∀E∉T,0<fockSpectralDensity p hp E →
      ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : WignerInput k .two Ω μ),
      VagueLawConverges μ
        (canonicalScaledProcess (canonicalSpectralRealization W p hp)
          E (Real.pi*fockSpectralDensity p hp E)).configuration unitaryGaussianTarget.law ∧
      ∀(q : ℕ) (φ : (Fin q→ℝ)→ℂ),Continuous φ → HasCompactSupport φ →
        Tendsto (fun N=>∫ω,complexFactorialStatistic
          (scaledParticles (canonicalSpectralRealization W p hp)
            E (Real.pi*fockSpectralDensity p hp E) N ω) φ ∂μ)
          atTop (𝓝 (∫x : Fin q→ℝ,φ x*((Matrix.det (fun i j=>sineKernel (x i) (x j)) : ℝ) : ℂ))) := by
  obtain ⟨T,hT,h⟩ := noncomposite_unitary_universality.{u} p hp hnc hncmp
  refine ⟨T,hT,?_⟩
  intro E hE hρ Ω _ μ _ W
  obtain ⟨hv,hc⟩ := h E hE hρ Ω μ W
  refine ⟨hv,?_⟩
  intro q φ hφ hs
  have ht := hc.complex q φ hφ hs
  have heq := unitaryGaussianTarget_complexFactorialExpectation
    (⟨φ,hφ⟩ : C((Fin q→ℝ),ℂ)) hs
  exact heq ▸ ht

end PolynomialWigner
