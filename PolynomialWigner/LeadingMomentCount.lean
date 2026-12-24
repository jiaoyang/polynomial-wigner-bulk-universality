import PolynomialWigner.PairedWalkExpectation

/-! Quantitative reduction of every even mixed Wigner moment to the exact
finite count of color-matched leading tree walks. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner

/-- The surviving leading diagrams, retaining the concrete N vertex labels. -/
def matchedLeadingWalks {k m : ℕ} (N : ℕ) (c : Fin (2*m) → Fin k) :
    Finset (Fin (2*m+1) → Fin N) := by
  classical
  exact Finset.univ.filter (fun w=>SingletonFreeWalk w ∧
    (wordSupport w).card=m+1 ∧ w 0=w (Fin.last (2*m)) ∧
    ∀a∈wordSupport (WignerInput.coloredWalkEntryLabel c w),
      2≤wordMultiplicity (WignerInput.coloredWalkEntryLabel c w) a)

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- The full leading expectation is an exact cardinality times N^-m. -/
theorem sum_leading_coloredWalkIntegral_eq_count {N m : ℕ} (hN : 0<N)
    (c : Fin (2*m) → Fin k) :
    (∑w∈Finset.univ.filter (fun w : Fin (2*m+1) → Fin N=>
      SingletonFreeWalk w ∧ (wordSupport w).card=m+1),W.coloredTraceWalkIntegral c w)=
      ((matchedLeadingWalks N c).card:ℂ)*((N:ℂ)⁻¹)^m := by
  classical
  rw [← nsmul_eq_mul,← Finset.sum_const]
  unfold matchedLeadingWalks
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hg : SingletonFreeWalk w
  · by_cases hv : (wordSupport w).card=m+1
    · simp only [hg,hv,true_and,↓reduceIte]
      unfold coloredTraceWalkIntegral
      by_cases hc : w 0=w (Fin.last (2*m))
      · simp only [hc,true_and,↓reduceIte]
        exact W.integral_leading_coloredWalkWeight hN c w hg hv hc
      · simp only [hc,false_and,↓reduceIte]
    · simp only [hv,hg,false_and,true_and,↓reduceIte]
  · simp only [hg,false_and,↓reduceIte]

/-- Uniform-moment assumptions alone give the explicit O(N^-1) error from
the exact normalized tree-walk count, for arbitrary colors and both β. -/
theorem norm_normalized_coloredTrace_sub_matching_count_le {N m : ℕ} (hN : 0<N)
    (c : Fin (2*m) → Fin k) :
    ‖(N:ℂ)⁻¹*(∫ω, Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) ω)) ∂μ)-
      ((matchedLeadingWalks N c).card:ℂ)/(N:ℂ)^(m+1)‖≤
      ((m:ℝ)^(2*m+1)*W.entryMomentBase (2*m)^(2*m))*(N:ℝ)⁻¹ := by
  have h := W.norm_normalized_coloredTrace_sub_leading_le hN c
  rw [W.sum_leading_coloredWalkIntegral_eq_count hN c] at h
  convert h using 1
  congr 2
  simp only [div_eq_mul_inv,← inv_pow,pow_succ]
  ring

end WignerInput
end PolynomialWigner
