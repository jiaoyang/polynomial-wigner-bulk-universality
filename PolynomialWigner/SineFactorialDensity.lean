import PolynomialWigner.FactorialDensityAssembly
import PolynomialWigner.SineDensityBounds

/-! Full identification of every factorial moment density of the actual β=2
hierarchy law with the determinant of sin(x-y)/(π(x-y)), including the diagonal
normalization 1/π. -/
noncomputable section
open scoped BigOperators Topology ENNReal CompactlySupported
open MeasureTheory Filter
namespace PolynomialWigner

def sineKernel (x y : ℝ) : ℝ :=
  if x=y then Real.pi⁻¹ else Real.sin (x-y)/(Real.pi*(x-y))

lemma complexSineKernel_eq_sineKernel (x y : ℝ) :
    complexSineKernel x y=(sineKernel x y:ℂ) := by
  classical
  by_cases h : x=y
  · subst y
    simp [sineKernel]
  · simpa only [sineKernel,if_neg h] using complexSineKernel_real_of_ne h

lemma sineCorrelationDensity_eq_det {q : ℕ} (x : Fin q→ℝ) :
    sineCorrelationDensity x=Matrix.det (fun i j=>sineKernel (x i) (x j)) := by
  unfold sineCorrelationDensity
  simp_rw [complexSineKernel_eq_sineKernel]
  have h := Complex.ofRealHom.map_det (fun i j=>sineKernel (x i) (x j))
  exact congrArg Complex.re h.symm

/-- The exact hierarchy determines the literal sine-kernel factorial density
for every compact continuous test in every order. -/
theorem expected_factorial_sine_density {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (φ : C_c((Fin q→ℝ),ℝ)) :
    Integrable (fun s=>factorialIntegral φ s.val.1) ν ∧
      (∫s,factorialIntegral φ s.val.1 ∂ν)=
        ∫x : Fin q→ℝ,φ x*Matrix.det (fun i j=>sineKernel (x i) (x j)) := by
  letI : IsFiniteMeasure ((volume : Measure (Fin q→ℝ)).withDensity
      (fun x=>ENNReal.ofReal (tensorNevanlinnaWeight x*sineCorrelationDensity x))) :=
    weightedSineCorrelationMeasure_finite q
  have h := expected_factorial_of_tensor_density ν ha he (@sineCorrelationDensity q)
    (continuous_sineCorrelationDensity q).measurable sineCorrelationDensity_nonneg
    sineCorrelationDensity_eq_zero_of_not_injective
    (fun f hsep=>jointCounting_tensor_sine_density ν hh ha he f hsep) φ
  simpa only [sineCorrelationDensity_eq_det] using h

/-- An unbundled compact test version, matching the article's factorial-moment
formulation. -/
theorem expected_factorial_sine_density_of_compactSupport {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (φ : C((Fin q→ℝ),ℝ)) (hφ : HasCompactSupport φ) :
    Integrable (fun s=>factorialIntegral φ s.val.1) ν ∧
      (∫s,factorialIntegral φ s.val.1 ∂ν)=
        ∫x : Fin q→ℝ,φ x*Matrix.det (fun i j=>sineKernel (x i) (x j)) :=
  expected_factorial_sine_density ν hh ha he ⟨φ,hφ⟩

/-- In particular, the reference obtained from genuine GUE matrices has these
factorial densities; it was not defined by assigning a determinantal formula. -/
theorem gaussian_bulk_reference_sine_density {q : ℕ} (φ : C_c((Fin q→ℝ),ℝ)) :
    Integrable (fun s=>factorialIntegral φ s.val.1)
      ((gaussianBulkReference .two).law : Measure AnchoredCountingState) ∧
    (∫s,factorialIntegral φ s.val.1 ∂((gaussianBulkReference .two).law : Measure AnchoredCountingState)) =
      ∫x : Fin q→ℝ,φ x*Matrix.det (fun i j=>sineKernel (x i) (x j)) := by
  obtain ⟨a,ha,he⟩ := (gaussianBulkReference .two).exponentialSquare
  exact expected_factorial_sine_density _ (gaussianBulkReference .two).hierarchy ha he φ

end PolynomialWigner
