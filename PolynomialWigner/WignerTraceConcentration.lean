import PolynomialWigner.CenteredTraceMomentBound
import PolynomialWigner.TraceMomentScaling
import PolynomialWigner.WignerFockMoments

/-! All-order normalized polynomial-word trace concentration, proved directly
from Wigner entry moments and independence. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem normalized_coloredTrace_centered_even_moment_le {N n : ℕ} (hN : 0<N)
    (c : Fin n→Fin k) (q : ℕ) :
    (∫ω,‖(N:ℂ)⁻¹*(Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) ω))-
      ∫x,Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) x)) ∂μ)‖^(2*q) ∂μ)≤
      ((q*(n+1):ℝ)^(2*q*(n+1))*2^(2*q)*W.entryMomentBase (2*q*n)^(2*q*n))*((N:ℝ)⁻¹)^q := by
  conv_lhs => simp only [norm_mul,norm_inv,Complex.norm_natCast,mul_pow]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (W.centered_trace_even_moment_le hN c q)
    (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)).trans_eq
      (centeredTrace_scaling_identity N q n hN (W.entryMomentBase (2*q*n)))

/-- Every centered normalized word trace has O(N^-q) absolute 2q moment.
The constant depends only on the fixed word, q, and the original entry moments. -/
theorem normalized_wordTrace_centered_even_moment (w : List (Fin k)) (q : ℕ) :
    ∃C:ℝ,0≤C ∧ ∀N : ℕ,0<N→
      (∫ω,‖(N:ℂ)⁻¹*(Matrix.trace ((w.map (fun r=>W.X N r ω)).prod)-
        ∫x,Matrix.trace ((w.map (fun r=>W.X N r x)).prod) ∂μ)‖^(2*q) ∂μ)≤C*((N:ℝ)⁻¹)^q := by
  let n := w.length
  refine ⟨(q*(n+1):ℝ)^(2*q*(n+1))*2^(2*q)*W.entryMomentBase (2*q*n)^(2*q*n),?_,?_⟩
  · have hb : 0≤W.entryMomentBase (2*q*n) := zero_le_one.trans (W.entryMomentBase_ge_one _)
    positivity
  · intro N hN
    have he (ω : Ω) := matrixWordProduct_list_get w (fun r=>W.X N r ω)
    simpa only [he] using W.normalized_coloredTrace_centered_even_moment_le hN w.get q

 theorem normalized_wordTrace_centered_even_integrable (w : List (Fin k)) (q N : ℕ) :
    Integrable (fun ω=>‖(N:ℂ)⁻¹*(Matrix.trace ((w.map (fun r=>W.X N r ω)).prod)-
      ∫x,Matrix.trace ((w.map (fun r=>W.X N r x)).prod) ∂μ)‖^(2*q)) μ := by
  have he (ω : Ω) := matrixWordProduct_list_get w (fun r=>W.X N r ω)
  have hi := (W.centered_trace_even_pow_integrable (N:=N) w.get q).const_mul (((N:ℝ)⁻¹)^(2*q))
  simpa only [he,norm_mul,norm_inv,Complex.norm_natCast,mul_pow] using hi

end WignerInput
end PolynomialWigner
