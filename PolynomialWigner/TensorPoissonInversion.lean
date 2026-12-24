import PolynomialWigner.PoissonApproximation
import Mathlib.MeasureTheory.Integral.Pi

/-! Genuine multivariate Poisson inversion for tensor tests. The underlying
measure need not be a product: Fubini is applied to its actual finite measure,
then one-dimensional approximate identities act independently in every coordinate. -/
noncomputable section
open scoped Topology ENNReal CompactlySupported BigOperators
open MeasureTheory Filter
namespace PolynomialWigner

def tensorPoissonKernel {q : ℕ} (c : ℝ) (t x : Fin q → ℝ) : ℝ :=
  ∏ j, poissonKernel c (t j-x j)

theorem tensorPoissonKernel_nonneg {q : ℕ} {c : ℝ} (hc : 0≤c)
    (t x : Fin q → ℝ) : 0 ≤ tensorPoissonKernel c t x :=
  Finset.prod_nonneg (fun j _ => poissonKernel_nonneg hc _)

theorem tensorPoissonKernel_le {q : ℕ} {c : ℝ} (hc : 0≤c)
    (t x : Fin q → ℝ) : tensorPoissonKernel c t x ≤ (c*Real.pi⁻¹)^q := by
  simpa only [tensorPoissonKernel,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod (s:=Finset.univ) (fun j _ => poissonKernel_nonneg hc (t j-x j))
      (fun j _ => poissonKernel_le hc (t j-x j))

theorem continuous_tensorPoissonKernel {q : ℕ} (c : ℝ) :
    Continuous (fun p : (Fin q → ℝ) × (Fin q → ℝ) => tensorPoissonKernel c p.2 p.1) := by
  apply continuous_finset_prod
  intro j _
  exact (continuous_poissonKernel c).comp
    (((continuous_apply j).comp continuous_snd).sub ((continuous_apply j).comp continuous_fst))

theorem integrable_tensorPoissonKernel_pairing {q : ℕ}
    (μ : Measure (Fin q → ℝ)) [IsFiniteMeasure μ]
    (f : Fin q → ℝ →C_c ℝ) {c : ℝ} (hc : 0<c) :
    Integrable (fun p : (Fin q → ℝ) × (Fin q → ℝ) =>
      tensorPoissonKernel c p.2 p.1 * ∏ j, f j (p.1 j)) (volume.prod μ) := by
  have hf : Integrable (fun x : Fin q → ℝ => ∏ j, ‖f j (x j)‖) :=
    Integrable.fintype_prod (fun j =>
      (f j).continuous.integrable_of_hasCompactSupport (f j).hasCompactSupport |>.norm)
  apply (hf.mul_prod (integrable_const (μ:=μ) ((c*Real.pi⁻¹)^q))).mono'
  · exact ((continuous_tensorPoissonKernel c).mul
      (continuous_finset_prod _ (fun j _ => (f j).continuous.comp
        ((continuous_apply j).comp continuous_fst)))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro p
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (tensorPoissonKernel_nonneg hc.le _ _),
      norm_prod,mul_comm]
    exact mul_le_mul_of_nonneg_left (tensorPoissonKernel_le hc.le _ _)
      (Finset.prod_nonneg (fun j _ => norm_nonneg _))

/-- The exact multivariate Fubini identity, valid for arbitrary finite joint laws. -/
theorem tensorPoissonKernel_pairing {q : ℕ}
    (μ : Measure (Fin q → ℝ)) [IsFiniteMeasure μ]
    (f : Fin q → ℝ →C_c ℝ) {c : ℝ} (hc : 0<c) :
    (∫ x, (∏ j, f j (x j)) * (∫ t, tensorPoissonKernel c t x ∂μ)) =
      ∫ t, ∏ j, (∫ x : ℝ, poissonKernel c (t j-x)*f j x) ∂μ := by
  have h := integral_integral_swap (μ:=(volume : Measure (Fin q → ℝ))) (ν:=μ)
    (f:=fun x t => tensorPoissonKernel c t x * ∏ j, f j (x j))
    (integrable_tensorPoissonKernel_pairing μ f hc)
  simp only [integral_mul_const,mul_comm] at h
  rw [h]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [← integral_fintype_prod_eq_prod]
  congr 1
  funext x
  simp [tensorPoissonKernel,Finset.prod_mul_distrib,mul_comm]

/-- Every tensor compact test is recovered from the actual multivariate
Poisson transform, with no assumption that the joint measure factorizes. -/
theorem tendsto_tensorPoissonKernel_measure_pairing {q : ℕ}
    (μ : Measure (Fin q → ℝ)) [IsFiniteMeasure μ]
    (f : Fin q → ℝ →C_c ℝ) :
    Tendsto (fun n : ℕ => ∫ x, (∏ j, f j (x j)) *
      (∫ t, tensorPoissonKernel ((n:ℝ)+1) t x ∂μ)) atTop
      (𝓝 (∫ t, ∏ j, f j (t j) ∂μ)) := by
  choose C hC using fun j => (f j).hasCompactSupport.exists_bound_of_continuous (f j).continuous
  have hC0 (j : Fin q) : 0≤C j := (norm_nonneg (f j 0)).trans (hC j 0)
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun t : Fin q → ℝ => ∏ j, ∫ x : ℝ, poissonKernel ((n:ℝ)+1) (t j-x)*f j x) μ := by
    have h := (integrable_tensorPoissonKernel_pairing μ f
      (show 0<(n:ℝ)+1 by positivity)).integral_prod_right.aestronglyMeasurable
    convert h using 1
    funext t
    rw [← integral_fintype_prod_eq_prod]
    congr 1
    funext x
    simp [tensorPoissonKernel,Finset.prod_mul_distrib]
  have h := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n : ℕ => fun t : Fin q → ℝ =>
      ∏ j, ∫ x : ℝ, poissonKernel ((n:ℝ)+1) (t j-x)*f j x)
    (f:=fun t => ∏ j, f j (t j)) (fun _ => ∏ j, C j) hmeas
    (integrable_const _) (fun n => Eventually.of_forall (fun t => ?_))
    (Eventually.of_forall (fun t => ?_))
  · exact h.congr (fun n => (tensorPoissonKernel_pairing μ f (by positivity)).symm)
  · rw [norm_prod]
    apply Finset.prod_le_prod (fun j _ => norm_nonneg _)
    intro j _
    exact norm_integral_poissonKernel_mul_le (f j) (by positivity) (hC j) (t j)
  · exact tendsto_finset_prod _ (fun j _ => (tendsto_poissonKernel_integral (f j) (t j)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))

/-- Continuous boundary limits with a common bound on the support identify
the actual joint measure against every tensor test. -/
theorem tensorPoisson_boundary_integral {q : ℕ}
    (μ : Measure (Fin q → ℝ)) [IsFiniteMeasure μ]
    (f : Fin q → ℝ →C_c ℝ) (ρ : (Fin q → ℝ) → ℝ)
    (hρ : AEStronglyMeasurable ρ (volume : Measure (Fin q → ℝ)))
    (hlimit : ∀x, Tendsto (fun n : ℕ =>
      ∫ t, tensorPoissonKernel ((n:ℝ)+1) t x ∂μ) atTop (𝓝 (ρ x)))
    (C : ℝ) (hC : 0≤C)
    (hbound : ∀(n : ℕ) x, (∀j,x j ∈ tsupport (f j)) →
      |∫ t, tensorPoissonKernel ((n:ℝ)+1) t x ∂μ| ≤ C) :
    (∫ t, ∏j,f j (t j) ∂μ) = ∫x,(∏j,f j (x j))*ρ x := by
  have hf : Integrable (fun x : Fin q → ℝ => ∏j,‖f j (x j)‖) :=
    Integrable.fintype_prod (fun j =>
      (f j).continuous.integrable_of_hasCompactSupport (f j).hasCompactSupport |>.norm)
  have heqzero (x : Fin q → ℝ) (hx : ¬∀j,x j ∈ tsupport (f j)) :
      (∏j,f j (x j))=0 := by
    obtain ⟨j,hj⟩ := not_forall.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (Classical.byContradiction (fun h => hj (subset_tsupport (f j) h)))
  have ht := tendsto_integral_of_dominated_convergence (μ:=(volume : Measure (Fin q → ℝ)))
    (F:=fun n : ℕ => fun x : Fin q → ℝ => (∏j,f j (x j))*
      (∫t,tensorPoissonKernel ((n:ℝ)+1) t x ∂μ))
    (f:=fun x => (∏j,f j (x j))*ρ x) (fun x => (∏j,‖f j (x j)‖)*C)
    (fun n => ?_) (hf.mul_const C) (fun n => Eventually.of_forall (fun x => ?_))
    (Eventually.of_forall (fun x => (hlimit x).const_mul _))
  · exact tendsto_nhds_unique (tendsto_tensorPoissonKernel_measure_pairing μ f) ht
  · have h := (integrable_tensorPoissonKernel_pairing μ f
      (show 0<(n:ℝ)+1 by positivity)).integral_prod_left.aestronglyMeasurable
    simpa only [integral_mul_const,mul_comm] using h
  · dsimp only
    by_cases hx : ∀j,x j ∈ tsupport (f j)
    · rw [norm_mul,norm_prod,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbound n x hx)
        (Finset.prod_nonneg (fun j _ => norm_nonneg _))
    · rw [heqzero x hx,zero_mul,norm_zero]
      exact mul_nonneg (Finset.prod_nonneg (fun j _ => norm_nonneg _)) hC

end PolynomialWigner
