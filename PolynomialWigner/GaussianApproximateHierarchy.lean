import PolynomialWigner.GaussianLoopMoments

/-! Exact Gaussian finite loop equations imply the full approximate hierarchy at rate N⁻¹. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace PolynomialWigner
set_option maxHeartbeats 1000000

theorem gaussian_loop_residual_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (β : Beta)
    (x : (N : ℕ) → Ω → Fin N → ℝ) (center : ℝ)
    (hx : ∀ N i, Measurable (fun ω => x N ω i))
    (h : GaussianFiniteLoopIdentity μ β x center) (n : ℕ) (K : Set ℂ)
    (hK : IsCompact K) (hKoff : ∀ w ∈ K, w.im≠0) :
    ∃ B : ℝ, 0≤B ∧ ∀ N, 0<N → ∀ w ∈ K, ∀ aux : Fin n → ℂ,
      (∀ a, aux a∈K) →
      ‖∫ ω, loopIntegrand β (x N ω) center w aux ∂μ‖ ≤ B/(N:ℝ) := by
  obtain ⟨C,hC⟩ := uniform_resolvent_moments_of_gaussian_loop μ β x center hx h K hK hKoff (n+1)
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_id : ContinuousOn (id : ℂ → ℂ) K)
  refine ⟨max R 0*((n+1:ℕ):ℝ)*max C 0, by positivity, ?_⟩
  intro N hN w hw aux ha
  let v : Fin (n+1) → ℂ := Fin.cons w aux
  have hv : ∀ j, v j∈K := Fin.cases hw ha
  have hi := finite_product_integral_bound (Nat.succ_pos n) μ
    (fun j ω => ‖microscopicResolvent (x N ω) center (v j)‖)
    (fun j => (measurable_microscopicResolvent (hx N) center (hKoff _ (hv j))).norm)
    (fun _ _ => norm_nonneg _)
    (fun j => integrable_microscopicResolvent_norm_pow (hx N) center (hKoff _ (hv j)) _)
    (max C 0) (fun j => (hC N _ (hv j)).trans (le_max_left C 0))
  have hp : (∫ ω, ‖microscopicResolvent (x N ω) center w‖ *
      ∏ a, ‖microscopicResolvent (x N ω) center (aux a)‖ ∂μ) ≤
      ((n+1:ℕ):ℝ)*max C 0 := by
    simpa only [v, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using hi.2
  have hh := h N hN n w (hKoff w hw) aux (fun a => hKoff _ (ha a))
  simp only [gaussianLoopIntegrand] at hh
  rw [integral_add (integrable_loopIntegrand (hx N) β center (hKoff w hw) aux
      (fun a => hKoff _ (ha a)))
      (integrable_gaussianConfinement (hx N) center (hKoff w hw) aux
        (fun a => hKoff _ (ha a)))] at hh
  have he : (∫ ω, loopIntegrand β (x N ω) center w aux ∂μ) =
      -(∫ ω, gaussianConfinement (x N ω) center w aux ∂μ) := eq_neg_of_add_eq_zero_left hh
  rw [he, norm_neg]
  calc
    _ ≤ ∫ ω, ‖gaussianConfinement (x N ω) center w aux‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = (‖w‖/(N:ℝ)) * (∫ ω, ‖microscopicResolvent (x N ω) center w‖ *
        ∏ a, ‖microscopicResolvent (x N ω) center (aux a)‖ ∂μ) := by
      simp only [gaussianConfinement, norm_mul, norm_div, Complex.norm_natCast, norm_prod]
      simp_rw [mul_assoc]
      exact integral_const_mul _ _
    _ ≤ (‖w‖/(N:ℝ))*(((n+1:ℕ):ℝ)*max C 0) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ (max R 0/(N:ℝ))*(((n+1:ℕ):ℝ)*max C 0) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_right ((hR w hw).trans (le_max_left R 0)) (Nat.cast_nonneg N)
    _ = _ := by ring

theorem GaussianFiniteLoopIdentity.approximateHierarchy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (β : Beta)
    (x : (N : ℕ) → Ω → Fin N → ℝ) (center : ℝ)
    (hx : ∀ N i, Measurable (fun ω => x N ω i))
    (h : GaussianFiniteLoopIdentity μ β x center) : ApproximateHierarchy μ β x center := by
  intro n K hK hKoff c hc hc6
  obtain ⟨B,hB,hbound⟩ := gaussian_loop_residual_bound μ β x center hx h n K hK hKoff
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN w hw aux ha
  apply (hbound N (by omega) w hw aux ha).trans
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hB
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  simpa only [Real.rpow_neg_one] using
    Real.rpow_le_rpow_of_exponent_le hn (show (-1:ℝ)≤-c by linarith)

end PolynomialWigner
