import PolynomialWigner_Paper.IntensityFactor

noncomputable section
open scoped ENNReal
open MeasureTheory BourgadeHuang BourgadeHuang.RationalBulk
namespace PolynomialWigner.Paper45
open Intensity
set_option maxHeartbeats 1600000
variable (q : ℚ) (hq : 0 < q)

/-- The intensity measure, allowing unbounded Borel sets. -/
theorem sineMeanMeasure :
    meanMeasure q hq = (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℝ) := by
  have h := (eq_inv_of_mul_eq_one_left (factorValue q hq))
  have he : (factor q hq : ℝ≥0∞) = (ENNReal.ofReal Real.pi)⁻¹ := by
    rw [←ENNReal.ofReal_coe_nnreal,h,ENNReal.ofReal_inv_of_pos Real.pi_pos]
  rw [factorEq,←he]
  rfl

/-- Normalization in Theorem 6.2, including sets of zero length. -/
theorem sineIntensity (a b : ℝ) (hab : a ≤ b) :
    ∫ ξ, (ξ.measure (Set.Icc a b)).toReal ∂(sineBetaLaw q hq : Measure LocalCountingMeasure) =
      (b-a)/Real.pi := by
  have hk : IsCompact (Set.Icc a b) := isCompact_Icc
  have hm := LocalCountingMeasure.measurable_compact_count hk
  have he : (∫⁻ ξ, ξ.measure (Set.Icc a b) ∂law q hq) = meanMeasure q hq (Set.Icc a b) :=
    (Measure.bind_apply hk.measurableSet LocalCountingMeasure.measurable_measure.aemeasurable).symm
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => ENNReal.toReal_nonneg))
    hm.aestronglyMeasurable]
  simp only [ENNReal.ofReal_toReal hk.measure_lt_top.ne]
  rw [he,sineMeanMeasure,Measure.smul_apply,smul_eq_mul,Real.volume_Icc,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal Real.pi_pos.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab),div_eq_mul_inv,mul_comm]

theorem characterizationWithIntensity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → AnchoredCountingState) (hX : ∀ N, Measurable (X N))
    (hm : ∀ N q : ℕ, Integrable (fun ω => ‖(X N ω).val.2‖ ^ q) μ)
    (h : BH.UniformLoops μ (q : ℝ) X) :
    VagueLawConverges μ (fun N ω => (X N ω).val.1)
      (sineBetaLaw q hq : Measure LocalCountingMeasure) ∧
    ∀ a b : ℝ, a ≤ b →
      ∫ ξ, (ξ.measure (Set.Icc a b)).toReal ∂(sineBetaLaw q hq : Measure LocalCountingMeasure) =
        (b-a)/Real.pi :=
  ⟨characterizationUniform q hq μ X hX hm h,sineIntensity q hq⟩

#print axioms characterizationWithIntensity
end PolynomialWigner.Paper45
