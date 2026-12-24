import PolynomialWigner.LoopEquations
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! All-order mixed differentiation under the actual anchored expectation.
The measurable common power-series coefficients provide both integrability
and interchange, including arbitrary independent coordinate directions. -/
noncomputable section
open scoped Topology BigOperators NNReal ENNReal
open MeasureTheory Filter
namespace PolynomialWigner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem HasAnchoredPowerSeries.integral_iteratedFDeriv_apply
    {f : AnchoredCountingState → E → ℂ} {x : E}
    (hf : HasAnchoredPowerSeries f x) (ν : Measure AnchoredCountingState)
    {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (n : ℕ) (v : Fin n → E) :
    Integrable (fun s => iteratedFDeriv ℂ n (f s) x v) ν ∧
    iteratedFDeriv ℂ n (fun z => ∫s,f s z ∂ν) x v =
      ∫s,iteratedFDeriv ℂ n (f s) x v ∂ν := by
  classical
  obtain ⟨r,hr,p,L,_,hpm,hp,hpb⟩ := hf
  have hi : Integrable (fun s : AnchoredCountingState => Real.exp (L*‖s.val.2‖)) ν := by
    simpa using integrable_anchor_polynomial_exp ν ha he (by norm_num : (0:ℝ)≤1) 0 L
  have hic (m : ℕ) : Integrable (fun s => p s m) ν :=
    (hi.div_const _).mono' (hpm m).aestronglyMeasurable
      (Eventually.of_forall (fun s => hpb s m))
  have his (σ : Equiv.Perm (Fin n)) :
      Integrable (fun s => p s n (fun i => v (σ i))) ν :=
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ
      (fun i => v (σ i))).integrable_comp (hic n)
  have heq (s : AnchoredCountingState) :=
    (hp s).iteratedFDeriv_eq_sum_of_completeSpace v
  have hint := hasFPowerSeriesOnBall_integral f p x r hr hp hic
    (fun s => Real.exp (L*‖s.val.2‖)) hi (fun _ => Real.exp_nonneg _) hpb
  constructor
  · simp_rw [heq]
    exact integrable_finset_sum _ (fun σ _ => his σ)
  · rw [hint.iteratedFDeriv_eq_sum_of_completeSpace v]
    simp only [integralFormalMultilinearSeries]
    simp_rw [ContinuousMultilinearMap.integral_apply (hic n)]
    rw [← integral_finset_sum _ (fun σ _ => his σ)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun s => (heq s).symm)

/-- Actual mixed derivatives of the joint characteristic-ratio expectation
are the integrals of the corresponding genuine derivatives of each sample. -/
theorem expectedEntireCharacteristicRatios_mixed_derivative {q : ℕ}
    (ν : Measure AnchoredCountingState) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (u v : Fin q → ℂ) (hv : ∀j,(v j).im≠0)
    (n : ℕ) (w : Fin n → ((Fin q → ℂ) × (Fin q → ℂ))) :
    Integrable (fun s => iteratedFDeriv ℂ n
      (fun p => entireCharacteristicRatios s p.1 p.2) (u,v) w) ν ∧
    iteratedFDeriv ℂ n (fun p => expectedEntireCharacteristicRatios ν p.1 p.2) (u,v) w =
      ∫s,iteratedFDeriv ℂ n (fun p => entireCharacteristicRatios s p.1 p.2) (u,v) w ∂ν :=
  HasAnchoredPowerSeries.integral_iteratedFDeriv_apply (hasAnchoredPowerSeries_entireRatios_joint u v hv) ν ha he n w

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  HasAnchoredPowerSeries.integral_iteratedFDeriv_apply)
end BourgadeHuang
