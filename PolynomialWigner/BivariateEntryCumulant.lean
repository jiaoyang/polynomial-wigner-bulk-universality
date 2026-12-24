import PolynomialWigner.BivariateCumulant
import PolynomialWigner.EntryCumulant

/-! Joint cumulant estimates for the multiplicity-index two-coordinate expansion. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner

theorem norm_bivariate_coordinate_product_le (p : ℕ × ℕ) (c d : Bool) (z : ℂ) :
    ‖(entryCoordinate c z : ℂ) ^ p.1 * (entryCoordinate d z : ℂ) ^ p.2‖ ≤
      ‖z‖ ^ (p.1+p.2) := by
  rw [norm_mul, norm_pow, norm_pow, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_entryCoordinate_le c z) _)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_entryCoordinate_le d z) _)
    (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The actual complex-valued scalar coordinate function of a Wigner entry. -/
def complexEntryCoordinate (c : Bool) (N : ℕ) (r : Fin k) (i j : Fin N) (ω : Ω) : ℂ :=
  (entryCoordinate c (W.X N r ω i j) : ℂ)

theorem complexEntryCoordinate_measurable (c : Bool) (N : ℕ) (r : Fin k) (i j : Fin N) :
    Measurable (W.complexEntryCoordinate c N r i j) :=
  Complex.measurable_ofReal.comp ((measurable_entryCoordinate c).comp (W.measurable_entry N r i j))

/-- Arbitrary mixed coordinate moments are integrable even when the two
coordinates belong to the same dependent entry block. -/
theorem bivariate_coordinate_integrable (p : ℕ × ℕ) (c d : Bool)
    (N : ℕ) (r : Fin k) (i j : Fin N) :
    Integrable (fun ω => (W.complexEntryCoordinate c N r i j ω) ^ p.1 *
      (W.complexEntryCoordinate d N r i j ω) ^ p.2) μ := by
  apply (W.moment_integrable N r i j (p.1+p.2)).mono'
  · exact (((W.complexEntryCoordinate_measurable c N r i j).pow_const p.1).mul
      ((W.complexEntryCoordinate_measurable d N r i j).pow_const p.2)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun ω => norm_bivariate_coordinate_product_le p c d _)

theorem distinguished_bivariate_coordinate_integrable (p : ℕ × ℕ) (c₀ c d : Bool)
    (N : ℕ) (r : Fin k) (i j : Fin N) :
    Integrable (fun ω => W.complexEntryCoordinate c₀ N r i j ω *
      ((W.complexEntryCoordinate c N r i j ω) ^ p.1 *
        (W.complexEntryCoordinate d N r i j ω) ^ p.2)) μ := by
  apply (W.moment_integrable N r i j (p.1+p.2+1)).mono'
  · exact ((W.complexEntryCoordinate_measurable c₀ N r i j).mul
      (((W.complexEntryCoordinate_measurable c N r i j).pow_const p.1).mul
        ((W.complexEntryCoordinate_measurable d N r i j).pow_const p.2))).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro ω
    rw [norm_mul, pow_succ, mul_comm (_ ^ (p.1+p.2))]
    exact mul_le_mul (norm_entryCoordinate_le c₀ _) (norm_bivariate_coordinate_product_le p c d _)
      (norm_nonneg _) (norm_nonneg _)

/-- The dimension-uniform joint-cumulant estimate for the two-coordinate
smooth expansion. The exponent is exactly its total cumulant order. -/
theorem bivariate_coordinate_cumulant_bound (p : ℕ × ℕ) (c₀ c d : Bool)
    (N : ℕ) (hN : 0 < N) (r : Fin k) (i j : Fin N) :
    ‖bivariateCumulant
      (bivariateMoment μ (W.complexEntryCoordinate c N r i j) (W.complexEntryCoordinate d N r i j))
      (distinguishedBivariateMoment μ (W.complexEntryCoordinate c₀ N r i j)
        (W.complexEntryCoordinate c N r i j) (W.complexEntryCoordinate d N r i j)) p‖ ≤
      (Real.sqrt N)⁻¹ ^ (p.1+p.2+1) *
        bivariateCumulantMajorant (fun q => W.entryMomentConstant (q.1+q.2))
          (fun q => W.entryMomentConstant (q.1+q.2+1)) p := by
  apply norm_bivariateCumulant_le_scaled
  · intro q
    apply (norm_integral_le_of_norm_le (W.moment_integrable N r i j (q.1+q.2))
      (Filter.Eventually.of_forall (fun ω => norm_bivariate_coordinate_product_le q c d _))).trans
    exact W.scaled_entry_moment_le (q.1+q.2) N hN r i j
  · intro q
    apply (norm_integral_le_of_norm_le (W.moment_integrable N r i j (q.1+q.2+1)) ?_).trans
    · exact W.scaled_entry_moment_le (q.1+q.2+1) N hN r i j
    · apply Filter.Eventually.of_forall
      intro ω
      rw [norm_mul, pow_succ, mul_comm (_ ^ (q.1+q.2))]
      exact mul_le_mul (norm_entryCoordinate_le c₀ _) (norm_bivariate_coordinate_product_le q c d _)
        (norm_nonneg _) (norm_nonneg _)

end WignerInput
end PolynomialWigner
