import PolynomialWigner.RandomQuadraticHighMoments
import PolynomialWigner.RandomSchurFluctuation

/-! Actual high-moment concentration of the random minor Schur source.
No local-law event is assumed; its random coefficient scale is retained. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner
local instance schurHighMatrixMeasurableSpace {m n R : Type*} [MeasurableSpace R] :
    MeasurableSpace (Matrix m n R) := inferInstanceAs (MeasurableSpace (m → n → R))
namespace WignerInput
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- The random Hilbert--Schmidt coefficient energy of one Schur source entry. -/
def minorSelfEnergyCoefficientEnergy (L : Pencil k d) (z : ℂ) (i : Fin (N+1))
    (α γ : Fin (d+1)) (ω : Ω) : ℝ :=
  coefficientSquareSum (L.minorQuadraticCoefficient
    (L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i)) α γ)

/-- The actual minor Schur fluctuation at its realized quadratic-form scale. -/
def normalizedMinorSelfEnergyFluctuation (L : Pencil k d) (z : ℂ) (i : Fin (N+1))
    (α γ : Fin (d+1)) (ω : Ω) : ℂ :=
  ((N+1 : ℕ) : ℂ) * W.minorSelfEnergyFluctuation L z i ω α γ /
    (Real.sqrt (W.minorSelfEnergyCoefficientEnergy L z i α γ ω) : ℂ)

theorem normalizedMinorSelfEnergyFluctuation_eq_kernel (L : Pencil k d) (z : ℂ)
    (i : Fin (N+1)) (α γ : Fin (d+1)) (ω : Ω) :
    W.normalizedMinorSelfEnergyFluctuation L z i α γ ω =
      normalizedQuadraticKernel (N+1) (((N+1 : ℕ) : ℝ)⁻¹)
        (fun a => W.offDiagonalRow i a ω)
        (L.minorQuadraticCoefficient
          (L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i)) α γ) := by
  simp only [normalizedMinorSelfEnergyFluctuation,minorSelfEnergyCoefficientEnergy,
    normalizedQuadraticKernel,W.minorSelfEnergyFluctuation_entry]

/-- Uniform all-order moments of the actual normalized Schur source,
including integrability and every spectral parameter. -/
theorem normalizedMinorSelfEnergyFluctuation_high_moment (q : ℕ) (L : Pencil k d)
    (z : ℂ) (i : Fin (N+1)) (α γ : Fin (d+1)) :
    Integrable (fun ω => ‖W.normalizedMinorSelfEnergyFluctuation L z i α γ ω‖ ^ (q+q)) μ ∧
      (∫ ω, ‖W.normalizedMinorSelfEnergyFluctuation L z i α γ ω‖ ^ (q+q) ∂μ) ≤
        W.quadraticHighMomentConstant q := by
  let A := fun ω => L.minorQuadraticCoefficient
    (L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i)) α γ
  have hA : Measurable A := (L.measurable_minorQuadraticCoefficient α γ).comp
    ((L.measurable_physicalResolvent z).comp (W.measurable_actual_inputMinor i))
  have hiA : IndepFun (fun ω a => W.offDiagonalRow i a ω) A μ :=
    (W.independent_row_minor_resolvent L z i).comp measurable_id
      (L.measurable_minorQuadraticCoefficient α γ)
  simpa only [W.normalizedMinorSelfEnergyFluctuation_eq_kernel] using
    W.independent_random_row_normalized_quadratic_high_moment q i A hA hiA

/-- Arbitrarily high polynomial tail decay for the actual normalized Schur
source, with a constant uniform in N, the row, and the spectral parameter. -/
theorem normalizedMinorSelfEnergyFluctuation_tail (q : ℕ) (L : Pencil k d)
    (z : ℂ) (i : Fin (N+1)) (α γ : Fin (d+1)) {t : ℝ} (ht : 0 < t) :
    μ {ω | t < ‖W.normalizedMinorSelfEnergyFluctuation L z i α γ ω‖} ≤
      ENNReal.ofReal (W.quadraticHighMomentConstant q / t ^ (q+q)) := by
  have h := W.normalizedMinorSelfEnergyFluctuation_high_moment q L z i α γ
  have ht' := measure_abs_gt_le_moment (μ := μ)
    (fun ω => ‖W.normalizedMinorSelfEnergyFluctuation L z i α γ ω‖) (q+q) ht
    (by simpa only [abs_of_nonneg (norm_nonneg _)] using h.1)
  simp only [abs_of_nonneg (norm_nonneg _)] at ht'
  exact ht'.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right h.2 (pow_nonneg ht.le _)))

/-- The actual minor Schur source obeys stochastic domination with its
realized quadratic coefficient scale. The spectral parameter and row may vary
arbitrarily with N. -/
theorem normalizedMinorSelfEnergyFluctuation_stochasticallyDominated
    (L : Pencil k d) (z : ℕ → ℂ) (i : (N : ℕ) → Fin (N+1))
    (α γ : ℕ → Fin (d+1)) :
    StochasticallyDominated μ
      (fun N ω => ‖W.normalizedMinorSelfEnergyFluctuation L (z N) (i N) (α N) (γ N) ω‖)
      (fun _ => 1) := by
  apply stochasticallyDominated_of_even_moments _ _ (Filter.Eventually.of_forall (fun _ => zero_lt_one))
  intro q
  refine ⟨W.quadraticHighMomentConstant q,W.quadraticHighMomentConstant_nonneg q,?_⟩
  exact Filter.Eventually.of_forall (fun N => by
    simpa only [div_one,abs_of_nonneg (norm_nonneg _),two_mul] using
      W.normalizedMinorSelfEnergyFluctuation_high_moment q L (z N) (i N) (α N) (γ N))

end WignerInput
end PolynomialWigner
