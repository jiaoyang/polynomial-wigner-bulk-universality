import PolynomialWigner.ScalarHierarchyExpectation
import PolynomialWigner.LoopRoughMoments

/-! Proposition 4.8's expectation step requires only rough moments of the
actual scalar equation. Rough loop-error moments follow automatically. -/
noncomputable section
open Filter MeasureTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem approximateHierarchy_of_scalar_reduction_moments [IsProbabilityMeasure μ]
    (β : Beta) (x : (N : ℕ) → Ω → Fin N → ℝ) (center : ℝ)
    (hx : ∀ N i,Measurable (fun ω=>x N ω i)) (c₀ : ℂ) (hc₀ : c₀≠0)
    (F : (n : ℕ) → ℕ → ℂ → (Fin n → ℂ) → Ω → ℂ)
    (hscalar : ∀ n (K : Set ℂ),IsCompact K → (∀z∈K,z.im≠0) →
      ∀ p : ℕ → K × (Fin n → K),∀c : ℝ,0<c → c<1/6 →
        ∀ᶠ N in atTop,Integrable (F n N (p N).1 (fun j=>(p N).2 j)) μ ∧
          ‖∫ω,F n N (p N).1 (fun j=>(p N).2 j) ω ∂μ‖≤(N:ℝ)^(-c))
    (herror : ∀ n (K : Set ℂ),IsCompact K → (∀z∈K,z.im≠0) →
      ∀ p : ℕ → K × (Fin n → K),StochasticallyDominated μ
        (fun N ω=>‖F n N (p N).1 (fun j=>(p N).2 j) ω-
          c₀*loopIntegrand β (x N ω) center (p N).1 (fun j=>(p N).2 j)‖)
        (fun N=>(N:ℝ)^(-(1/6:ℝ))))
    (hrough : ∀ n (K : Set ℂ),IsCompact K → (∀z∈K,z.im≠0) →
      ∀ p : ℕ → K × (Fin n → K),∃b C : ℝ,0≤C ∧ ∀ᶠ N in atTop,
        let G := F n N (p N).1 (fun j=>(p N).2 j)
        Measurable G ∧ Integrable (fun ω=>‖G ω‖^2) μ ∧
          (∫ω,‖G ω‖^2 ∂μ)≤C*(N:ℝ)^b) :
    ApproximateHierarchy μ β x center := by
  apply approximateHierarchy_of_scalar_reduction β x center hx c₀ hc₀ F hscalar herror
  intro n K hK hoff p
  obtain ⟨b,C,hC,hF⟩ := hrough n K hK hoff p
  obtain ⟨D,hD,hL⟩ := compact_loopIntegrand_rough_second_moment (μ:=μ) β x hx center K hK hoff p
  refine ⟨max b (2*(n+3):ℕ),2*C+2*‖c₀‖^2*D,by positivity,?_⟩
  apply rough_second_moment_sub _ _ c₀ b (2*(n+3):ℕ) C D hC hD hF
  simpa only [Real.rpow_natCast] using hL

end PolynomialWigner
