import PolynomialWigner.WignerTraceConcentration
import PolynomialWigner.WignerFockMoments
import PolynomialWigner.TraceConcentrationTools

/-! Actual normalized polynomial traces converge overwhelmingly to their
concrete Fock vacuum expectations. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- The actual normalized trace of a polynomial in the original matrices. -/
def normalizedPolynomialTrace (p : NCPolynomial k) (N : ℕ) (ω : Ω) : ℂ :=
  (N:ℂ)⁻¹*Matrix.trace (evalMatrix p (fun r=>W.X N r ω))

def normalizedPolynomialTraceMean (p : NCPolynomial k) (N : ℕ) : ℂ :=
  (N:ℂ)⁻¹*(∫ω,Matrix.trace (evalMatrix p (fun r=>W.X N r ω)) ∂μ)

/-- Every word trace fluctuates at most on the N^(-1/2) scale. -/
theorem normalized_wordTrace_centered_stochasticallyDominated (w : List (Fin k)) :
    StochasticallyDominated μ
      (fun N ω=>‖(N:ℂ)⁻¹*(Matrix.trace ((w.map (fun r=>W.X N r ω)).prod)-
        ∫x,Matrix.trace ((w.map (fun r=>W.X N r x)).prod) ∂μ)‖) traceFluctuationScale := by
  apply traceFluctuation_stochasticallyDominated
  · exact fun N q=>W.normalized_wordTrace_centered_even_integrable w q N
  · exact W.normalized_wordTrace_centered_even_moment w

lemma normalizedPolynomialTrace_centered_eq_sum (p : NCPolynomial k) (N : ℕ) (ω : Ω) :
    W.normalizedPolynomialTrace p N ω-W.normalizedPolynomialTraceMean p N=
      ∑w∈(freeCoefficients p).support,freeCoefficients p w*
        ((N:ℂ)⁻¹*(Matrix.trace ((w.map (fun r=>W.X N r ω)).prod)-
          ∫x,Matrix.trace ((w.map (fun r=>W.X N r x)).prod) ∂μ)) := by
  classical
  simp only [normalizedPolynomialTrace,normalizedPolynomialTraceMean]
  simp_rw [evalMatrix_eq_sum_coefficients,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul]
    rw [←mul_sub,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  · intro w _
    have hi := W.coloredTrace_integrable (N:=N) w.get
    have hi' : Integrable (fun ω=>Matrix.trace ((w.map (fun r=>W.X N r ω)).prod)) μ := by
      have he (ω : Ω) := matrixWordProduct_list_get w (fun r=>W.X N r ω)
      simpa only [he,List.ofFn_get] using hi
    exact hi'.const_mul _

/-- A fixed finite polynomial inherits the proved word fluctuation scale. -/
theorem normalizedPolynomialTrace_centered_stochasticallyDominated (p : NCPolynomial k) :
    StochasticallyDominated μ
      (fun N ω=>‖W.normalizedPolynomialTrace p N ω-W.normalizedPolynomialTraceMean p N‖)
      traceFluctuationScale := by
  simp_rw [W.normalizedPolynomialTrace_centered_eq_sum]
  apply stochasticallyDominated_complex_finset_sum_scale _ _ _ traceFluctuationScale_pos
  intro w hw
  have h := (W.normalized_wordTrace_centered_stochasticallyDominated w).const_mul ‖freeCoefficients p w‖
  simpa only [norm_mul] using h

/-- Fixed-tolerance concentration around the actual free-polynomial moment.
The mean convergence is the proved Wigner/Fock moment theorem. -/
theorem eventually_normalizedPolynomialTrace_close (p : NCPolynomial k)
    {ε D : ℝ} (hε : 0<ε) (hD : 0<D) :
    ∀ᶠ N : ℕ in atTop,μ {ω|ε<‖W.normalizedPolynomialTrace p N ω-
      Fock.expectation (evalStarAlgebra p Fock.semicircular)‖}≤
        ENNReal.ofReal ((N:ℝ)^(-D)) := by
  exact eventually_measure_norm_sub_limit_gt
    (W.normalizedPolynomialTrace_centered_stochasticallyDominated p)
    (W.tendsto_normalized_integral_polynomialTrace p) hε hD

end WignerInput
end PolynomialWigner
