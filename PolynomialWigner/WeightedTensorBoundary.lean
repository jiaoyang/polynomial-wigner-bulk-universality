import PolynomialWigner.WeightedTensorPoissonInversion

/-! Local tensor inversion on separated compact supports. Boundary values are
only required where the compact test is supported. -/
noncomputable section
open scoped BigOperators Topology ENNReal CompactlySupported
open MeasureTheory Filter Set
namespace PolynomialWigner

theorem weightedTensorPoisson_boundary_integral {q : ℕ}
    (μ : Measure (Fin q→ℝ)) [IsFiniteMeasure μ] (f : Fin q→ℝ →C_c ℝ)
    (ρ : (Fin q→ℝ)→ℝ)
    (hlimit : ∀x,(∀j,x j∈tsupport (f j)) →
      Tendsto (fun n : ℕ=>∫t,weightedTensorPoissonKernel ((n:ℝ)+1) t x ∂μ)
        atTop (nhds (ρ x)))
    (C : ℝ) (hC : 0≤C)
    (hbound : ∀(n : ℕ) x,(∀j,x j∈tsupport (f j)) →
      |∫t,weightedTensorPoissonKernel ((n:ℝ)+1) t x ∂μ|≤C) :
    (∫t,∏j,f j (t j)/nevanlinnaWeight (t j) ∂μ) =
      ∫x,(∏j,f j (x j))*ρ x := by
  have hf : Integrable (fun x : Fin q→ℝ=>∏j,‖f j (x j)‖) :=
    Integrable.fintype_prod (fun j=>
      (f j).continuous.integrable_of_hasCompactSupport (f j).hasCompactSupport |>.norm)
  have hz (x : Fin q→ℝ) (hx : ¬∀j,x j∈tsupport (f j)) : (∏j,f j (x j))=0 := by
    obtain ⟨j,hj⟩ := not_forall.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (Classical.byContradiction (fun h=>hj (subset_tsupport (f j) h)))
  have ht := tendsto_integral_of_dominated_convergence
    (μ:=(volume : Measure (Fin q→ℝ)))
    (F:=fun n : ℕ=>fun x : Fin q→ℝ=>(∏j,f j (x j))*
      (∫t,weightedTensorPoissonKernel ((n:ℝ)+1) t x ∂μ))
    (f:=fun x=>(∏j,f j (x j))*ρ x) (fun x=>(∏j,‖f j (x j)‖)*C)
    (fun n=>?_) (hf.mul_const C) (fun n=>Eventually.of_forall (fun x=>?_))
    (Eventually.of_forall (fun x=>?_))
  · exact tendsto_nhds_unique (tendsto_weightedTensorPoisson_pairing μ f) ht
  · have h := (integrable_weightedTensorPoisson_pairing μ f
      (show 0<(n:ℝ)+1 by positivity)).integral_prod_left.aestronglyMeasurable
    simpa only [integral_mul_const,mul_comm] using h
  · dsimp only
    by_cases hx : ∀j,x j∈tsupport (f j)
    · rw [norm_mul,norm_prod,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbound n x hx)
        (Finset.prod_nonneg (fun j _=>norm_nonneg _))
    · rw [hz x hx,zero_mul,norm_zero]
      exact mul_nonneg (Finset.prod_nonneg (fun j _=>norm_nonneg _)) hC
  · by_cases hx : ∀j,x j∈tsupport (f j)
    · exact (hlimit x hx).const_mul _
    · simp only [hz x hx,zero_mul]
      exact tendsto_const_nhds

end PolynomialWigner
