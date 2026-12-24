import PolynomialWigner.WignerPairingLimit
import PolynomialWigner.NoncrossingPairingFock
import PolynomialWigner.OperatorPolynomialLinearization

/-! Asymptotic freeness in expected normalized trace, proved for the actual
Wigner matrices and the concrete Fock semicircular family. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter Topology
namespace PolynomialWigner
theorem matrixWordProduct_list_get {k N : ℕ} (w : List (Fin k))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    matrixWordProduct (fun j=>X (w.get j))=(w.map X).prod := by
  change (List.ofFn (X ∘ w.get)).prod=_
  rw [← List.map_ofFn,List.ofFn_get]

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- Every mixed word has its concrete free semicircular limiting moment. -/
theorem tendsto_normalized_integral_coloredTrace {n : ℕ} (c : Fin n → Fin k) :
    Tendsto (fun N : ℕ=>(N:ℂ)⁻¹*
      (∫ω,Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) ω)) ∂μ))
      atTop (nhds (Fock.wordMoment (List.ofFn c))) := by
  rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
  · have hn : n=2*m := by omega
    clear hm
    subst n
    have h := W.tendsto_normalized_integral_coloredTrace_pairing c
    have hf := NoncrossingPairing.card_compatible_eq_wordMoment c
    simp only [← Nat.card_eq_fintype_card] at h hf
    rw [hf] at h
    exact h
  · have hn : n=2*m+1 := by omega
    clear hm
    subst n
    exact W.tendsto_normalized_integral_coloredTrace_odd c

/-- The equivalent ordered-list formulation, convenient for polynomials. -/
theorem tendsto_normalized_integral_wordTrace (w : List (Fin k)) :
    Tendsto (fun N : ℕ=>(N:ℂ)⁻¹*(∫ω,Matrix.trace ((w.map (fun r=>W.X N r ω)).prod) ∂μ))
      atTop (nhds (Fock.wordMoment w)) := by
  have he (N : ℕ) (ω : Ω) := matrixWordProduct_list_get w (fun r=>W.X N r ω)
  simpa only [he,List.ofFn_get] using
    W.tendsto_normalized_integral_coloredTrace w.get

/-- The normalized trace of every fixed evaluated polynomial is integrable. -/
theorem polynomialTrace_integrable (p : NCPolynomial k) (N : ℕ) :
    Integrable (fun ω=>Matrix.trace (evalMatrix p (fun r=>W.X N r ω))) μ := by
  classical
  simp_rw [evalMatrix_eq_sum_coefficients,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
  apply integrable_finset_sum
  intro w _
  have hi := W.coloredTrace_integrable (N:=N) w.get
  have hi' : Integrable (fun ω=>Matrix.trace ((w.map (fun r=>W.X N r ω)).prod)) μ := by
    have he (ω : Ω) := matrixWordProduct_list_get w (fun r=>W.X N r ω)
    simpa only [he,List.ofFn_get] using hi
  exact hi'.const_mul _

/-- Actual polynomial expected traces converge to vacuum expectation, with no
assumed limiting moment law or freeness hypothesis. -/
theorem tendsto_normalized_integral_polynomialTrace (p : NCPolynomial k) :
    Tendsto (fun N : ℕ=>(N:ℂ)⁻¹*(∫ω,Matrix.trace (evalMatrix p (fun r=>W.X N r ω)) ∂μ))
      atTop (nhds (Fock.expectation (evalStarAlgebra p Fock.semicircular))) := by
  classical
  have he (N : ℕ) : (N:ℂ)⁻¹*(∫ω,Matrix.trace (evalMatrix p (fun r=>W.X N r ω)) ∂μ)=
      ∑w∈(freeCoefficients p).support,freeCoefficients p w*
        ((N:ℂ)⁻¹*(∫ω,Matrix.trace ((w.map (fun r=>W.X N r ω)).prod) ∂μ)) := by
    simp_rw [evalMatrix_eq_sum_coefficients,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
    rw [integral_finset_sum]
    · simp_rw [integral_const_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      ring
    · intro w _
      have hi := W.coloredTrace_integrable (N:=N) w.get
      have hi' : Integrable (fun ω=>Matrix.trace ((w.map (fun r=>W.X N r ω)).prod)) μ := by
        have he (ω : Ω) := matrixWordProduct_list_get w (fun r=>W.X N r ω)
        simpa only [he,List.ofFn_get] using hi
      exact hi'.const_mul _
  simp_rw [he]
  rw [evalStarAlgebra_eq_sum_coefficients,map_sum]
  simp only [map_smul,smul_eq_mul]
  apply tendsto_finset_sum
  intro w _
  exact (W.tendsto_normalized_integral_wordTrace w).const_mul _

end WignerInput
end PolynomialWigner
