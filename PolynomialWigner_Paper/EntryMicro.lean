import PolynomialWigner_Paper.WeakQUE

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

theorem entryEvent [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ) {ξ : ℝ} (hx : 0 < ξ) :
    ∃ G, HighProbability μ G ∧ ∀ N, 0 < N → ∀ ω ∈ G N, ∀ a i j,
      ‖W.X N a ω i j‖ ≤ (N:ℝ)^(-(1:ℝ)/2+ξ) := by
  let ι := fun N => Fin k × Fin N × Fin N
  let f := fun (N : ℕ) (i : ι N) ω => Real.sqrt N * ‖W.X N i.1 ω i.2.1 i.2.2‖
  let Bad := fun N : ℕ => {ω | ∃ i, (N:ℝ)^ξ < |f N i ω|}
  have hc : ∀ᶠ N in atTop, (Fintype.card (ι N) : ℝ) ≤ (k:ℝ)*(N:ℝ)^2 := by
    exact Eventually.of_forall (fun N => by simp [ι,sq])
  have hm (q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ i,
      Integrable (fun ω => |f N i ω|^(2*q)) μ ∧ (∫ ω, |f N i ω|^(2*q) ∂μ) ≤ C := by
    obtain ⟨C,h⟩ := W.uniform_moments (2*q)
    refine ⟨max C 0,le_max_right _ _,?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hn i
    have he (ω) : |f N i ω| = Real.sqrt N * ‖W.X N i.1 ω i.2.1 i.2.2‖ :=
      abs_of_nonneg (by positivity)
    simp_rw [he]
    refine ⟨?_,(h N hn _ _ _).trans (le_max_left _ _)⟩
    simp_rw [mul_pow]
    exact (W.moment_integrable N _ _ _ _).const_mul _
  refine ⟨fun N => (toMeasurable μ (Bad N))ᶜ,
    ⟨fun N => (measurableSet_toMeasurable _ _).compl,?_⟩,?_⟩
  · intro s hs
    simp only [compl_compl,measure_toMeasurable]
    exact uniform_high_moment_event ι f 2 k (Nat.cast_nonneg _) hc hm ξ s hx hs
  intro N hn ω hω a i j
  have ht : |f N (a,i,j) ω| ≤ (N:ℝ)^ξ := le_of_not_gt fun h =>
    hω (subset_toMeasurable μ _ (show ω ∈ Bad N from ⟨(a,i,j),h⟩))
  have hn' : 0 < (N:ℝ) := by positivity
  rw [Real.rpow_add hn',neg_div,Real.rpow_neg hn'.le,← Real.sqrt_eq_rpow,
    le_inv_mul_iff₀ (by positivity)]
  exact (le_abs_self _).trans ht

#print axioms entryEvent
end PolynomialWigner.Paper45
