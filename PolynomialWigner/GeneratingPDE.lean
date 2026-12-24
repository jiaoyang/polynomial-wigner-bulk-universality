import PolynomialWigner.LoopEquations

/-!
# The analytic finite-source generating equation

The exact reconstructed hierarchy yields an actual differential identity for
entire source transforms. The second source derivative and all derivative /
interaction insertions are genuine integrals, not formal series coefficients.
-/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner

def finiteResolventSource {m : ℕ} (v c : Fin m → ℂ) (s : AnchoredCountingState) : ℂ :=
  ∑ i, c i * anchoredNevanlinna s (v i)

def sourceGeneratingFunction {m : ℕ} (ν : Measure AnchoredCountingState)
    (v c : Fin m → ℂ) (w : ℂ) : ℂ → ℂ :=
  anchoredExponentialTransform ν (fun _ => 1) (finiteResolventSource v c)
    (fun s => anchoredNevanlinna s w)

theorem continuous_finiteResolventSource {m : ℕ} {v : Fin m → ℂ} (c : Fin m → ℂ)
    (hv : ∀ i, (v i).im ≠ 0) : Continuous (finiteResolventSource v c) :=
  continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_anchoredNevanlinna (hv i)))

theorem anchoredGrowth_finiteResolventSource {m : ℕ} {v : Fin m → ℂ} (c : Fin m → ℂ)
    (hv : ∀ i, (v i).im ≠ 0) : AnchoredGrowth (finiteResolventSource v c) 1 :=
  AnchoredGrowth.finset_sum _ _ (fun i _ => AnchoredGrowth.const_mul _ (anchoredGrowth_nevanlinna (hv i)))

/-- Source generating functions are entire along every additional source direction. -/
theorem analyticAt_sourceGeneratingFunction
    (ν : Measure AnchoredCountingState) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a * ‖s.val.2‖ ^ 2)) ν)
    {m : ℕ} {v : Fin m → ℂ} (c : Fin m → ℂ) {w : ℂ}
    (hw : w.im ≠ 0) (hv : ∀ i, (v i).im ≠ 0) (u : ℂ) :
    AnalyticAt ℂ (sourceGeneratingFunction ν v c w) u :=
  analyticAt_anchoredExponentialTransform ν ha he _ _ _ continuous_const
    (continuous_finiteResolventSource c hv) (continuous_anchoredNevanlinna hw)
    (AnchoredGrowth.const 1) (anchoredGrowth_finiteResolventSource c hv) (anchoredGrowth_nevanlinna hw) u

/-- The true second source derivative inserts the square of the chosen resolvent. -/
theorem second_deriv_sourceGeneratingFunction
    (ν : Measure AnchoredCountingState) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a * ‖s.val.2‖ ^ 2)) ν)
    {m : ℕ} {v : Fin m → ℂ} (c : Fin m → ℂ) {w : ℂ}
    (hw : w.im ≠ 0) (hv : ∀ i, (v i).im ≠ 0) :
    deriv (deriv (sourceGeneratingFunction ν v c w)) 0 =
      ∫ s, anchoredNevanlinna s w ^ 2 * Complex.exp (finiteResolventSource v c s) ∂ν := by
  have hh := (hasDerivAt_deriv_anchoredExponentialTransform ν ha he (fun _ => 1)
    (finiteResolventSource v c) (fun s => anchoredNevanlinna s w) continuous_const
    (continuous_finiteResolventSource c hv) (continuous_anchoredNevanlinna hw)
    (AnchoredGrowth.const 1) (anchoredGrowth_finiteResolventSource c hv) (anchoredGrowth_nevanlinna hw) 0).deriv
  simpa only [sourceGeneratingFunction, anchoredExponentialTransform, one_mul, zero_mul, add_zero] using hh

/-- The full finite-source loop PDE, derived from the actual limiting hierarchy.
The derivative insertion is `s'`; the interaction is the analytically extended
differentiated divided difference, including repeated parameters. -/
theorem source_generating_PDE
    (ν : Measure AnchoredCountingState) (β : Beta) (hh : ExactAnchoredHierarchy ν β)
    {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a * ‖s.val.2‖ ^ 2)) ν)
    {m : ℕ} {w : ℂ} {v : Fin m → ℂ} (hw : w.im ≠ 0) (hv : ∀ i, (v i).im ≠ 0)
    (c : Fin m → ℂ) :
    ((2 - β.value) / β.value) *
        (∫ s, anchoredDerivative s w * Complex.exp (finiteResolventSource v c s) ∂ν) +
      deriv (deriv (sourceGeneratingFunction ν v c w)) 0 + sourceGeneratingFunction ν v c w 0 +
      ∑ i, c i * ((2 / β.value) *
        (∫ s, anchoredInteraction s w (v i) * Complex.exp (finiteResolventSource v c s) ∂ν)) = 0 := by
  let Y := finiteResolventSource v c
  have hY := continuous_finiteResolventSource c hv
  have hYg := anchoredGrowth_finiteResolventSource c hv
  have hD := integrable_growth_mul_exp ν ha he (fun s => anchoredDerivative s w) Y
    (continuous_anchoredDerivative hw) hY (anchoredGrowth_derivative hw) hYg
  have hSg : AnchoredGrowth (fun s => anchoredNevanlinna s w ^ 2) 2 := by
    simpa only [← pow_two] using (anchoredGrowth_nevanlinna hw).mul (anchoredGrowth_nevanlinna hw)
  have hS := integrable_growth_mul_exp ν ha he (fun s => anchoredNevanlinna s w ^ 2) Y
    ((continuous_anchoredNevanlinna hw).pow 2) hY hSg hYg
  have hOne : Integrable (fun s => Complex.exp (Y s)) ν := by
    simpa only [one_mul] using integrable_growth_mul_exp ν ha he (fun _ => 1) Y
      continuous_const hY (AnchoredGrowth.const 1) hYg
  have hI (i : Fin m) := integrable_growth_mul_exp ν ha he (fun s => anchoredInteraction s w (v i)) Y
    (continuous_anchoredInteraction hw (hv i)) hY (anchoredGrowth_interaction hw (hv i)) hYg
  have hG := integrable_finset_sum Finset.univ (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) =>
    ((hI i).const_mul (2 / β.value)).const_mul (c i))
  have hA : Integrable (fun s => ((2 - β.value) / β.value) *
      (anchoredDerivative s w * Complex.exp (Y s))) ν := hD.const_mul _
  have hAS : Integrable (fun s => ((2 - β.value) / β.value) *
      (anchoredDerivative s w * Complex.exp (Y s)) +
      anchoredNevanlinna s w ^ 2 * Complex.exp (Y s)) ν := hA.add hS
  have hASO : Integrable (fun s => ((2 - β.value) / β.value) *
      (anchoredDerivative s w * Complex.exp (Y s)) +
      anchoredNevanlinna s w ^ 2 * Complex.exp (Y s) + Complex.exp (Y s)) ν := hAS.add hOne
  have hzero := (multivariate_exponential_tilted_loop_identity ν β hh ha he hw hv c).2
  have hcalc : (∫ s, (anchoredLoopHead β s w +
      ∑ i, c i * ((2 / β.value) * anchoredInteraction s w (v i))) * Complex.exp (Y s) ∂ν) =
      ((2 - β.value) / β.value) * (∫ s, anchoredDerivative s w * Complex.exp (Y s) ∂ν) +
        (∫ s, anchoredNevanlinna s w ^ 2 * Complex.exp (Y s) ∂ν) + (∫ s, Complex.exp (Y s) ∂ν) +
        ∑ i, c i * ((2 / β.value) * (∫ s, anchoredInteraction s w (v i) * Complex.exp (Y s) ∂ν)) := by
    have hfun : (fun s => (anchoredLoopHead β s w +
        ∑ i, c i * ((2 / β.value) * anchoredInteraction s w (v i))) * Complex.exp (Y s)) =
        (fun s => (((2 - β.value) / β.value) * (anchoredDerivative s w * Complex.exp (Y s)) +
          anchoredNevanlinna s w ^ 2 * Complex.exp (Y s) + Complex.exp (Y s)) +
          ∑ i, c i * ((2 / β.value) * (anchoredInteraction s w (v i) * Complex.exp (Y s)))) := by
      funext s
      simp only [anchoredLoopHead, add_mul, Finset.sum_mul, one_mul, mul_assoc]
    rw [hfun, integral_add hASO hG,
      integral_add hAS hOne, integral_add hA hS, integral_const_mul,
      integral_finset_sum _ (fun i _ => ((hI i).const_mul (2 / β.value)).const_mul (c i))]
    simp only [integral_const_mul]
  rw [second_deriv_sourceGeneratingFunction ν ha he c hw hv]
  change _ + _ + (∫ s, 1 * Complex.exp (Y s + 0 * anchoredNevanlinna s w) ∂ν) + _ = 0
  simp only [zero_mul, add_zero, one_mul]
  rw [← hcalc]
  exact hzero

end PolynomialWigner
