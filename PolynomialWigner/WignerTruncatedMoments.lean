import PolynomialWigner.WignerSymmetrization
import PolynomialWigner.ShrinkingEntryCutoff

/-! A single deterministic constant controls the original centered truncated
Wigner operator moments for every order up to the square root of dimension. -/
noncomputable section
open scoped BigOperators Matrix.L2OpNorm
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner
set_option maxHeartbeats 800000

local instance wignerTruncatedMomentsMatrixMeasurableSpace (N : ℕ) :
    MeasurableSpace (Matrix (Fin N) (Fin N) ℂ) :=
  inferInstanceAs (MeasurableSpace (Fin N→Fin N→ℂ))
local instance wignerTruncatedMomentsMatrixBorelSpace (N : ℕ) :
    BorelSpace (Matrix (Fin N) (Fin N) ℂ) :=
  inferInstanceAs (BorelSpace (Fin N→Fin N→ℂ))

 theorem integrable_trace_upper {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : UpperEntryIndex N→Ω→ℂ) (hX : ∀i,Measurable (X i)) (hi : iIndepFun X μ)
    (n : ℕ) (hInt : ∀i p,p≤n→Integrable (fun ω=>‖X i ω‖^p) μ) :
    Integrable (fun ω=>Matrix.trace ((upperEntryMatrix (fun i=>X i ω))^n)) μ := by
  classical
  simp_rw [matrix_trace_pow_eq_walk_sum]
  apply integrable_finset_sum
  intro w _
  by_cases hc : w 0=w (Fin.last n)
  · simp only [hc,↓reduceIte,matrixWalkWeight_upperEntryMatrix]
    exact integrable_mixedWord X hX hi hInt _ _
  · simp only [hc,↓reduceIte]
    exact integrable_zero _ _ _

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

theorem truncatedMatrix_moment_gaussian_comparison (N : ℕ) (hN : 0<N) (r : Fin k)
    {R : ℝ} (hR : 0<R) (m d : ℕ) (hd : m<d)
    (ha1 : W.entryMomentConstant 2/((N:ℝ)*R^2)≤1)
    (hscale : (N:ℝ)*(W.entryMomentConstant 2/((N:ℝ)*R^2))≤(d-m:ℕ)) :
    Integrable (fun ω=>‖W.truncatedMatrix N r R ω‖^(2*m)) μ ∧
      (∫ω,‖W.truncatedMatrix N r R ω‖^(2*m) ∂μ)≤
        (N:ℝ)*((4*R)^2*d*(6400*Real.exp 1))^m := by
  have hIntT := integrable_bounded_norm_pow (μ := μ) (W.measurable_truncatedMatrix N r R)
    (by positivity : 0≤(N:ℝ)*(2*R)) (W.norm_truncatedMatrix_le N r hR.le) (2*m)
  refine ⟨hIntT,?_⟩
  let X : UpperEntryIndex N→(Ω×Ω)→ℂ :=
    fun a x=>W.symmetrizedTruncatedMatrix N r R x a.val.1 a.val.2
  have hX (a : UpperEntryIndex N) : Measurable (X a) :=
    ((W.truncatedMatrix_measurable N r R a.val.1 a.val.2).comp measurable_fst).sub
      ((W.truncatedMatrix_measurable N r R a.val.1 a.val.2).comp measurable_snd)
  have hi : iIndepFun X (μ.prod μ) := W.symmetrizedTruncatedMatrix_upper_independent N r R
  have hInt (a : UpperEntryIndex N) (p : ℕ) (_ : p≤2*m) :
      Integrable (fun x=>‖X a x‖^p) (μ.prod μ) :=
    integrable_bounded_norm_pow (hX a) (by positivity : 0≤4*R)
      (fun x=>W.norm_symmetrizedTruncatedMatrix_entry_le N r hR.le x a.val.1 a.val.2) p
  have he (x : Ω×Ω) : upperEntryMatrix (fun a=>X a x)=W.symmetrizedTruncatedMatrix N r R x :=
    upperEntryMatrix_eq_of_hermitian _ (W.symmetrizedTruncatedMatrix_hermitian N r R x)
  have htrace : Integrable (fun x=>Matrix.trace ((W.symmetrizedTruncatedMatrix N r R x)^(2*m)))
      (μ.prod μ) := by
    simpa only [he] using integrable_trace_upper X hX hi (2*m) hInt
  have hIntS := integrable_bounded_norm_pow (μ := μ.prod μ) (W.measurable_symmetrizedTruncatedMatrix N r R)
    (by positivity : 0≤(N:ℝ)*(4*R)) (W.norm_symmetrizedTruncatedMatrix_le N r hR.le) (2*m)
  have ha : 0≤W.entryMomentConstant 2/((N:ℝ)*R^2) :=
    div_nonneg (W.entryMomentConstant_nonneg 2) (by positivity)
  have hc := norm_integral_trace_upper_gaussian_comparison X hX hi m d hd
    (4*R) (W.entryMomentConstant 2/((N:ℝ)*R^2)) (by positivity) ha ha1 hscale
    (fun a p hp _=>W.symmetrizedTruncatedMatrix_moment_bound N hN r hR a.val.1 a.val.2 p hp)
    hInt (fun a p q hp=>integral_symmetrized_mixed_power_zero_of_odd μ
      (fun ω=>W.truncatedMatrix N r R ω a.val.1 a.val.2) p q hp)
  simp only [he] at hc
  calc
    _ ≤ ∫x,‖W.symmetrizedTruncatedMatrix N r R x‖^(2*m) ∂μ.prod μ :=
      W.truncatedMatrix_symmetrization N r hR.le _
    _ ≤ ∫x,(Matrix.trace ((W.symmetrizedTruncatedMatrix N r R x)^(2*m))).re ∂μ.prod μ :=
      integral_mono hIntS htrace.re (fun x=>hermitian_opNorm_even_pow_le_trace hN _
        (W.symmetrizedTruncatedMatrix_hermitian N r R x) m)
    _ ≤ ‖∫x,Matrix.trace ((W.symmetrizedTruncatedMatrix N r R x)^(2*m)) ∂μ.prod μ‖ := by
      have hr := integral_re htrace
      change (∫x,(Matrix.trace ((W.symmetrizedTruncatedMatrix N r R x)^(2*m))).re ∂μ.prod μ)=
        (∫x,Matrix.trace ((W.symmetrizedTruncatedMatrix N r R x)^(2*m)) ∂μ.prod μ).re at hr
      rw [hr]
      exact Complex.re_le_norm _
    _ ≤ _ := hc

end WignerInput
end PolynomialWigner
