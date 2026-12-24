import PolynomialWigner.ScalarHierarchyReduction
import PolynomialWigner.UniformStochasticExpectation
import PolynomialWigner.Integrability

/-! Passage from the scalar cumulant identity and microscopic contraction
errors to the uniform approximate hierarchy of Proposition 4.8. -/
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An error in the scalar equation controls the expected loop polynomial,
with division only by its fixed nonzero regular-energy coefficient. -/
theorem norm_integral_of_scalar_reduction {F L : Ω → ℂ} {c : ℂ}
    (hc : c≠0) (hF : Integrable F μ) (hL : Integrable L μ)
    {u v : ℝ} (hu : ‖∫ ω,F ω ∂μ‖≤u)
    (hv : ‖∫ ω,F ω-c*L ω ∂μ‖≤v) :
    ‖∫ ω,L ω ∂μ‖≤‖c‖⁻¹*(u+v) := by
  have he : (∫ ω,F ω-c*L ω ∂μ)=(∫ ω,F ω ∂μ)-c*(∫ ω,L ω ∂μ) := by
    rw [integral_sub hF (hL.const_mul c),integral_const_mul]
  have hid : (∫ ω,L ω ∂μ)=c⁻¹*((∫ ω,F ω ∂μ)-(∫ ω,F ω-c*L ω ∂μ)) := by
    rw [he]
    field_simp
  rw [hid,norm_mul,norm_inv]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add hu hv)) (inv_nonneg.mpr (norm_nonneg _))

/-- Uniform expectation reduction. The scalar residual estimate and the
stochastic error estimate are supplied for every deterministic parameter
sequence. A rough polynomial second moment suffices; its constants need not
be uniform in the sequence. -/
theorem approximateHierarchy_of_scalar_reduction [IsProbabilityMeasure μ]
    (β : Beta) (x : (N : ℕ) → Ω → Fin N → ℝ) (center : ℝ)
    (hx : ∀ N i, Measurable (fun ω => x N ω i)) (c₀ : ℂ) (hc₀ : c₀≠0)
    (F : (n : ℕ) → ℕ → ℂ → (Fin n → ℂ) → Ω → ℂ)
    (hscalar : ∀ n (K : Set ℂ), IsCompact K → (∀ z∈K,z.im≠0) →
      ∀ p : ℕ → K × (Fin n → K), ∀ c : ℝ, 0<c → c<1/6 →
        ∀ᶠ N in atTop, Integrable (F n N (p N).1 (fun j => (p N).2 j)) μ ∧
          ‖∫ ω,F n N (p N).1 (fun j => (p N).2 j) ω ∂μ‖≤(N:ℝ)^(-c))
    (herror : ∀ n (K : Set ℂ), IsCompact K → (∀ z∈K,z.im≠0) →
      ∀ p : ℕ → K × (Fin n → K), StochasticallyDominated μ
        (fun N ω => ‖F n N (p N).1 (fun j => (p N).2 j) ω-
          c₀*loopIntegrand β (x N ω) center (p N).1 (fun j => (p N).2 j)‖)
        (fun N => (N:ℝ)^(-(1/6:ℝ))))
    (hrough : ∀ n (K : Set ℂ), IsCompact K → (∀ z∈K,z.im≠0) →
      ∀ p : ℕ → K × (Fin n → K), ∃ b C : ℝ, 0≤C ∧ ∀ᶠ N in atTop,
        let E := fun ω => F n N (p N).1 (fun j => (p N).2 j) ω-
          c₀*loopIntegrand β (x N ω) center (p N).1 (fun j => (p N).2 j)
        Measurable E ∧ Integrable (fun ω => ‖E ω‖^2) μ ∧
          (∫ ω,‖E ω‖^2 ∂μ)≤C*(N:ℝ)^b) :
    ApproximateHierarchy μ β x center := by
  classical
  intro n K hK hKoff c hc hc6
  refine ⟨2*‖c₀‖⁻¹,by positivity,?_⟩
  by_cases hKn : K.Nonempty
  · letI : Nonempty K := ⟨⟨hKn.choose,hKn.choose_spec⟩⟩
    have hseq (p : ℕ → K × (Fin n → K)) : ∀ᶠ N in atTop,
        ‖∫ ω,loopIntegrand β (x N ω) center (p N).1 (fun j => (p N).2 j) ∂μ‖≤
          (2*‖c₀‖⁻¹)*(N:ℝ)^(-c) := by
      obtain ⟨b,C,hC,hroughp⟩ := hrough n K hK hKoff p
      have he := (herror n K hK hKoff p).norm_integral_rate_one hC hroughp hc6
      filter_upwards [hscalar n K hK hKoff p c hc hc6,he] with N hF hE
      have hL := integrable_loopIntegrand (μ:=μ) (hx N) β center
        (hKoff _ (p N).1.property) (fun j => ((p N).2 j:ℂ))
        (fun j => hKoff _ ((p N).2 j).property)
      calc
        _ ≤ ‖c₀‖⁻¹*((N:ℝ)^(-c)+(N:ℝ)^(-c)) :=
          norm_integral_of_scalar_reduction hc₀ hF.1 hL hF.2 hE.2
        _ = _ := by ring
    have hu := eventually_forall_of_all_sequences
      (fun N (p : K × (Fin n → K)) =>
        ‖∫ ω,loopIntegrand β (x N ω) center p.1 (fun j => p.2 j) ∂μ‖≤
          (2*‖c₀‖⁻¹)*(N:ℝ)^(-c)) hseq
    filter_upwards [hu] with N hN
    intro w hw aux haux
    exact hN (⟨w,hw⟩,fun j => ⟨aux j,haux j⟩)
  · exact Eventually.of_forall (fun N w hw => False.elim (hKn ⟨w,hw⟩))

end PolynomialWigner
