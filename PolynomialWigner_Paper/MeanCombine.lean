import PolynomialWigner_Paper.MeanCorrection
import PolynomialWigner_Paper.MeanRest

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable (W : WignerInput k β Ω μ) [IsProbabilityMeasure μ]

theorem constantTail {G : ℕ → Set Ω} (hG : HighProbability μ G)
    {b : ℝ} (hb : 0 ≤ b) (s : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ F : Ω → ℂ, Measurable F →
      (∀ ω, ‖F ω‖ ≤ b * scaledEntryEnvelope N (W.entryTuple N ω)^s) →
      ∀ u : ℝ, 0 ≤ u → (∀ ω ∈ G N, ‖F ω‖ ≤ u) →
      Integrable F μ ∧ ‖∫ ω, F ω ∂μ‖ ≤ u + (N:ℝ)⁻¹ := by
  filter_upwards [uniformTail W hG hb s 1] with N h
  intro F hf hg u hu h'
  exact ⟨scaledMono W hf.aestronglyMeasurable hg,by
    simpa using h F hf hg (fun _ => u) (integrable_const _) (fun _ => hu) h'⟩

omit [IsProbabilityMeasure μ] in
theorem combineScalar {x R L H η : ℝ} (_hr : 0 ≤ R) (hl : 0 ≤ L)
    (hh : 0 ≤ H) (hx : 1 ≤ x) (ht : Rates N η (threeRates N η))
    (a b c : ℂ)
    (ha : ‖a‖ ≤ R*x^2*threeRates N η + (N:ℝ)⁻¹)
    (hb : ‖b‖ ≤ L*x*threeRates N η + (N:ℝ)⁻¹)
    (hc : ‖c-b‖ ≤ H*gainRate N η*(1+1)+2*(N:ℝ)⁻¹) :
    ‖a+c‖ ≤ (R+L+2*H+4)*x^2*threeRates N η := by
  have hx' : x ≤ x^2 := by nlinarith
  have ht' := le_mul_of_one_le_left ht.pos (hx.trans hx')
  have h1 := mul_le_mul_of_nonneg_left (ht.gain.trans ht') hh
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' hl) ht.pos
  have h3 := ht.inv.trans ht'
  have h4 := (norm_add_le (c-b) b)
  rw [sub_add_cancel] at h4
  apply (norm_add_le _ _).trans
  linarith only [h1,h2,h3,h4,ha,hb,hc]

theorem combineMean {x R L H : ℝ} {A T U B : InternalMatrix d}
    (hr : 0 ≤ R) (hl : 0 ≤ L) (hh : 0 ≤ H) (hx : 1 ≤ x)
    (ht : Rates N (height z w) (threeRates N (height z w)))
    (hy : Integrable (Yobs W P N z w A B) μ)
    (ha : Integrable (rest W P N z w A T U B) μ ∧
      ‖∫ ω, rest W P N z w A T U B ω ∂μ‖ ≤ R*x^2*threeRates N (height z w) + (N:ℝ)⁻¹)
    (hb : ‖leadMean W P N z w A B 0 0‖ ≤ L*x*threeRates N (height z w) + (N:ℝ)⁻¹)
    (hc : ‖weightedMean W P N z w A B 0 0 - leadMean W P N z w A B 0 0‖ ≤
      H * gainRate N (height z w) *
        (moment W P N z w A B (0+0) + psi N (height z w) ^ (0+0)) + 2*((N:ℝ)^1)⁻¹) :
    let f := fun ω => trace (error W P N z w A T ω * U)
    Integrable f μ ∧ ‖∫ ω, f ω ∂μ‖ ≤ (R+L+2*H+4)*x^2*threeRates N (height z w) := by
  intro f
  have he : f = fun ω => rest W P N z w A T U B ω + Yobs W P N z w A B ω := by
    funext ω
    exact (sub_add_cancel _ _).symm
  rw [he,integral_add ha.1 hy]
  refine ⟨ha.1.add hy,combineScalar hr hl hh hx ht _ _ _ ha.2 hb ?_⟩
  simpa [weightedMean,powers,moment] using hc

#print axioms combineMean
end PolynomialWigner.Paper45
