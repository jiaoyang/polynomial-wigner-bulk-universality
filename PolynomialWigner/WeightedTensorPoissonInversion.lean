import PolynomialWigner.WeightedPoissonApproximation

/-! Tensor Poisson inversion for measures finite only after Nevanlinna
weighting. The finite measure here can be an arbitrary joint measure. -/
noncomputable section
open scoped BigOperators Topology ENNReal CompactlySupported
open MeasureTheory Filter Set
namespace PolynomialWigner

def weightedTensorPoissonKernel {q : ℕ} (c : ℝ) (t x : Fin q → ℝ) : ℝ :=
  ∏j,poissonKernel c (t j-x j)/nevanlinnaWeight (t j)

lemma continuous_weightedTensorPoissonKernel {q : ℕ} (c : ℝ) :
    Continuous (fun p : (Fin q→ℝ)×(Fin q→ℝ) => weightedTensorPoissonKernel c p.2 p.1) := by
  apply continuous_finset_prod
  intro j _
  apply ((continuous_poissonKernel c).comp
    (((continuous_apply j).comp continuous_snd).sub ((continuous_apply j).comp continuous_fst))).div
    (continuous_nevanlinnaWeight.comp ((continuous_apply j).comp continuous_snd))
  intro p
  dsimp [nevanlinnaWeight]
  positivity

lemma exists_weighted_poisson_pairing_bound (f : ℝ →C_c ℝ) {c : ℝ} (hc : 0<c) :
    ∃C : ℝ,0≤C ∧ ∀x t : ℝ,
      ‖poissonKernel c (t-x)/nevanlinnaWeight t*f x‖ ≤ C*‖f x‖ := by
  obtain ⟨R,hR⟩ := f.hasCompactSupport.isBounded.exists_norm_le
  refine ⟨(1+2*R^2)*(c*Real.pi⁻¹)+2/(Real.pi*c),by positivity,?_⟩
  intro x t
  by_cases hx : f x=0
  · simp [hx]
  have hxR : |x|≤R := by simpa only [Real.norm_eq_abs] using hR x (subset_tsupport f hx)
  have hx2 : x^2≤R^2 := by nlinarith [(abs_le.mp hxR).1,(abs_le.mp hxR).2]
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by
    exact div_nonneg (poissonKernel_nonneg hc.le _) (nevanlinnaWeight_nonneg t))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (poissonKernel_div_weight_le hc x t).trans
  exact add_le_add_right (mul_le_mul (by nlinarith) (poissonKernel_le hc.le _)
    (poissonKernel_nonneg hc.le _) (by positivity)) _

lemma integrable_weightedTensorPoisson_pairing {q : ℕ}
    (μ : Measure (Fin q→ℝ)) [IsFiniteMeasure μ]
    (f : Fin q→ℝ →C_c ℝ) {c : ℝ} (hc : 0<c) :
    Integrable (fun p : (Fin q→ℝ)×(Fin q→ℝ) =>
      weightedTensorPoissonKernel c p.2 p.1*∏j,f j (p.1 j)) (volume.prod μ) := by
  choose C hC hb using fun j => exists_weighted_poisson_pairing_bound (f j) hc
  have hf : Integrable (fun x : Fin q→ℝ => ∏j,‖f j (x j)‖) :=
    Integrable.fintype_prod (fun j =>
      (f j).continuous.integrable_of_hasCompactSupport (f j).hasCompactSupport |>.norm)
  apply (hf.mul_prod (integrable_const (μ:=μ) (∏j,C j))).mono'
  · exact ((continuous_weightedTensorPoissonKernel c).mul
      (continuous_finset_prod _ (fun j _ => (f j).continuous.comp
        ((continuous_apply j).comp continuous_fst)))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro p
    dsimp only
    rw [weightedTensorPoissonKernel,←Finset.prod_mul_distrib,norm_prod]
    calc
      _ ≤ ∏j,C j*‖f j (p.1 j)‖ := Finset.prod_le_prod
        (fun j _ => norm_nonneg _) (fun j _ => hb j _ _)
      _ = _ := by rw [Finset.prod_mul_distrib,mul_comm]

theorem weightedTensorPoisson_pairing {q : ℕ}
    (μ : Measure (Fin q→ℝ)) [IsFiniteMeasure μ]
    (f : Fin q→ℝ →C_c ℝ) {c : ℝ} (hc : 0<c) :
    (∫x,(∏j,f j (x j))*(∫t,weightedTensorPoissonKernel c t x ∂μ)) =
      ∫t,∏j,(∫x : ℝ,poissonKernel c (t j-x)*f j x)/nevanlinnaWeight (t j) ∂μ := by
  have h := integral_integral_swap (μ:=(volume : Measure (Fin q→ℝ))) (ν:=μ)
    (f:=fun x t => weightedTensorPoissonKernel c t x*∏j,f j (x j))
    (integrable_weightedTensorPoisson_pairing μ f hc)
  simp only [integral_mul_const,mul_comm] at h
  rw [h]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  dsimp only
  simp_rw [←integral_div]
  rw [←integral_fintype_prod_eq_prod]
  congr 1
  ext x
  simp only [weightedTensorPoissonKernel,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  ring

/-- True inversion of the unweighted joint moment measure through its finite
weighted representative. -/
theorem tendsto_weightedTensorPoisson_pairing {q : ℕ}
    (μ : Measure (Fin q→ℝ)) [IsFiniteMeasure μ] (f : Fin q→ℝ →C_c ℝ) :
    Tendsto (fun n : ℕ => ∫x,(∏j,f j (x j))*
      (∫t,weightedTensorPoissonKernel ((n:ℝ)+1) t x ∂μ)) atTop
      (𝓝 (∫t,∏j,f j (t j)/nevanlinnaWeight (t j) ∂μ)) := by
  choose C hC hb using fun j => exists_weighted_poisson_convolution_bound (f j)
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun t : Fin q→ℝ => ∏j,(∫x : ℝ,poissonKernel ((n:ℝ)+1) (t j-x)*f j x)/
        nevanlinnaWeight (t j)) μ := by
    have h := (integrable_weightedTensorPoisson_pairing μ f
      (show 0<(n:ℝ)+1 by positivity)).integral_prod_right.aestronglyMeasurable
    convert h using 1
    ext t
    dsimp only
    simp_rw [←integral_div]
    rw [←integral_fintype_prod_eq_prod]
    congr 1
    ext x
    simp only [weightedTensorPoissonKernel,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    ring
  have h := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n : ℕ => fun t : Fin q→ℝ =>
      ∏j,(∫x : ℝ,poissonKernel ((n:ℝ)+1) (t j-x)*f j x)/nevanlinnaWeight (t j))
    (f:=fun t=>∏j,f j (t j)/nevanlinnaWeight (t j)) (fun _=>∏j,C j) hm
    (integrable_const _) (fun n => Eventually.of_forall (fun t=>?_))
    (Eventually.of_forall (fun t=>?_))
  · exact h.congr (fun n => (weightedTensorPoisson_pairing μ f (by positivity)).symm)
  · rw [norm_prod]
    apply Finset.prod_le_prod (fun j _=>norm_nonneg _)
    intro j _
    simpa only [norm_div,Real.norm_eq_abs,abs_of_nonneg (nevanlinnaWeight_nonneg _)]
      using hb j ((n:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (t j)
  · apply tendsto_finset_prod
    intro j _
    exact ((tendsto_poissonKernel_integral (f j) (t j)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).div_const _

end PolynomialWigner
