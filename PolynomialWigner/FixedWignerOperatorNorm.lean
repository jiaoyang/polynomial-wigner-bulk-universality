import PolynomialWigner.WignerTruncatedMoments
import PolynomialWigner.GaussianComparisonDimension
import PolynomialWigner.FixedWignerNormTransfer

/-! The original Wigner assumptions imply a deterministic, dimension-independent
operator cutoff with overwhelming probability.  The growing-order source is
proved by actual truncation, independent-copy symmetrization and Gaussian walk
comparison, and the final transfer uses the original matrices. -/
noncomputable section
open scoped Matrix.L2OpNorm ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem exists_growing_truncated_operator_moment_constant :
    ∃C:ℝ,0<C ∧ ∀ᶠN in atTop,∀r:Fin k,∀m:ℕ,m≤Nat.sqrt N →
      Integrable (fun ω=>‖W.truncatedMatrix N r (quarterEntryCutoff N) ω‖^(2*m)) μ ∧
      (∫ω,‖W.truncatedMatrix N r (quarterEntryCutoff N) ω‖^(2*m) ∂μ)≤(N:ℝ)*C^m := by
  let C₂ := W.entryMomentConstant 2
  have hC₂ : 0≤C₂ := W.entryMomentConstant_nonneg 2
  refine ⟨(16*(C₂+3))*(6400*Real.exp 1),by positivity,?_⟩
  have hlarge : ∀ᶠN:ℕ in atTop,C₂≤Real.sqrt (N:ℝ) := by
    simpa only [←Real.sqrt_eq_rpow] using
      eventually_constant_le_nat_rpow C₂ (1/2) (by norm_num)
  filter_upwards [hlarge,eventually_ge_atTop 1] with N hCN hN
  intro r m hm
  have hNpos : 0<N := by omega
  have hs : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hNpos)
  obtain ⟨hI,hM⟩ := W.truncatedMatrix_moment_gaussian_comparison N hNpos r
    (quarterEntryCutoff_pos hNpos) m (gaussianComparisonDimension C₂ N)
    (gaussianComparisonDimension_gt C₂ hm)
    (by rw [dimension_mul_quarterEntryCutoff_sq hNpos]; exact (div_le_one hs).mpr hCN)
    (gaussianComparisonDimension_scale hNpos hm)
  refine ⟨hI,hM.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (gaussianComparisonDimension_moment_constant hC₂ hN) m)
    (Nat.cast_nonneg N)

/-- A single fixed radius works for every polynomial probability exponent. -/
 theorem exists_fixed_l2ActionBound_overwhelming :
    ∃R:ℝ,0<R ∧ ∀D:ℝ,0<D → ∀ᶠN in atTop,
      μ {ω | ∃r:Fin k,¬L2ActionBound (W.X N r ω) R}≤ENNReal.ofReal ((N:ℝ)^(-D)) :=
  W.exists_fixed_operator_cutoff_probability_of_truncation_moments
    W.exists_growing_truncated_operator_moment_constant

/-- The same fixed cutoff in the concrete Euclidean operator norm. -/
 theorem exists_fixed_operatorNorm_overwhelming :
    ∃R:ℝ,0<R ∧ ∀D:ℝ,0<D → ∀ᶠN in atTop,
      μ {ω | ∃r:Fin k,R<‖W.X N r ω‖}≤ENNReal.ofReal ((N:ℝ)^(-D)) := by
  obtain ⟨R,hR,ht⟩ := W.exists_fixed_l2ActionBound_overwhelming
  refine ⟨R,hR,fun D hD=>?_⟩
  filter_upwards [ht D hD] with N hN
  apply (measure_mono ?_).trans hN
  rintro ω ⟨r,hr⟩
  refine ⟨r,fun h=>?_⟩
  exact (not_lt_of_ge (opNorm_le_of_l2ActionBound _ hR.le h)) hr

end WignerInput
end PolynomialWigner
