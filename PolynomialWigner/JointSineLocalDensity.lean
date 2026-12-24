import PolynomialWigner.JointSinePoissonBoundary
import PolynomialWigner.WeightedTensorBoundary

/-! Actual local tensor correlation identities for the β=2 hierarchy. Compact
supports are kept away from coordinate collisions; diagonal mass is treated
separately by the multiplicity-square argument. -/
noncomputable section
open scoped BigOperators Topology ENNReal CompactlySupported
open MeasureTheory Filter Set
namespace PolynomialWigner
open CMS

lemma jointPoisson_bounded_on_injective_compact {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    {K : Set (Fin q→ℝ)} (hK : IsCompact K)
    (hi : ∀x∈K,Function.Injective x) :
    ∃C : ℝ,0≤C ∧ ∀(n : ℕ) x,x∈K →
      |∫t,weightedTensorPoissonKernel ((n:ℝ)+1) t x
        ∂weightedJointCountingMeasure ν q|≤C := by
  classical
  let V : (Fin q→Bool)→ℝ×(Fin q→ℝ)→(Fin q→ℂ) := fun η p j=>
    (p.2 j:ℂ)+signValue (η j)*(p.1:ℂ)*Complex.I
  have hvcont (η : Fin q→Bool) : Continuous (V η) := by dsimp [V]; fun_prop
  have hvi (η : Fin q→Bool) (p : ℝ×(Fin q→ℝ)) (hp : p.2∈K) : Function.Injective (V η p) := by
    intro i j hij
    apply hi p.2 hp
    have hr := congrArg Complex.re hij
    have hre (k : Fin q) : (V η p k).re=p.2 k := by
      cases h : η k <;> simp [V,signValue,h]
    simpa only [hre] using hr
  let F : ℝ×(Fin q→ℝ)→ℂ := fun p=>
    (∑η : Fin q→Bool,(∏j,signValue (η j))*cauchyRatioMoment η (V η p)) /
      (2*(Real.pi:ℂ)*Complex.I)^q
  have hcont : ContinuousOn F (Icc 0 1 ×ˢK) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div_const
    apply tendsto_finset_sum
    intro η _
    exact continuousAt_const.mul ((continuousAt_cauchyRatioMoment η _ (hvi η p hp.2)).comp
      (hvcont η).continuousAt)
  obtain ⟨C,hC⟩ := ((isCompact_Icc.prod hK).image_of_continuousOn hcont).isBounded.exists_norm_le
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro n x hx
  have hy : ((n:ℝ)+1)⁻¹∈Icc (0:ℝ) 1 := by
    constructor
    · positivity
    · exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have heq : ((∫t,weightedTensorPoissonKernel ((n:ℝ)+1) t x
      ∂weightedJointCountingMeasure ν q : ℝ):ℂ)=F (((n:ℝ)+1)⁻¹,x) := by
    rw [weightedJointCountingMeasure_signed_resolvents ν hh ha he (by positivity) x]
    dsimp only [F,V]
    congr 1
    apply Finset.sum_congr rfl
    intro η _
    rw [(integral_resolvent_product ν hh ha he η _
      (signedBoundaryPoint_injective η _ x (hi x hx))
      (signedBoundaryPoint_halfPlane η (by positivity) x)).2]
    rfl
  have hb := hC _ ⟨((((n:ℝ)+1)⁻¹),x),⟨hy,hx⟩,rfl⟩
  rw [←heq,Complex.norm_real,Real.norm_eq_abs] at hb
  exact hb.trans (le_max_left _ _)

/-- The actual weighted joint counting measure has the sine-determinantal
local density against every tensor test with separated supports. -/
theorem jointCounting_tensor_sine_density {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (f : Fin q→ℝ →C_c ℝ)
    (hsep : ∀x : Fin q→ℝ,(∀j,x j∈tsupport (f j)) → Function.Injective x) :
    (∫t,∏j,f j (t j)/nevanlinnaWeight (t j) ∂weightedJointCountingMeasure ν q) =
      ∫x : Fin q→ℝ,(∏j,f j (x j))*(Matrix.det (fun i j=>complexSineKernel (x i) (x j))).re := by
  letI := isFiniteMeasure_weightedJointCountingMeasure ν ha he q
  let K : Set (Fin q→ℝ) := Set.pi Set.univ (fun j=>tsupport (f j))
  have hK : IsCompact K := isCompact_univ_pi (fun j=>(f j).hasCompactSupport)
  obtain ⟨C,hC,hb⟩ := jointPoisson_bounded_on_injective_compact ν hh ha he hK
    (fun x hx=>hsep x (by simpa only [K,mem_univ_pi] using hx))
  apply weightedTensorPoisson_boundary_integral _ f _
    (fun x hx=>tendsto_jointPoisson_sine_density ν hh ha he x (hsep x hx)) C hC
  intro n x hx
  exact hb n x (by simpa only [K,mem_univ_pi] using hx)

end PolynomialWigner
