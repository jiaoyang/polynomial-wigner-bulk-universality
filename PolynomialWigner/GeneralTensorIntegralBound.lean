import PolynomialWigner.CompactFactorialLabels

/-! Compact-box tensor integral bounds for arbitrary locally finite measures.
These estimates do not use atomicity or the counting-measure property. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory
namespace PolynomialWigner

/-- Uniform approximation error for tensor integrals against an arbitrary
locally finite measure, with its exact compact-box mass factor. -/
theorem norm_sub_tensorIntegral_le_mass {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    {φ ψ : (ι→ℝ)→V} {R ε : ℝ}
    (hcφ : Continuous φ) (hsφ : HasCompactSupport φ)
    (hcψ : Continuous ψ) (hsψ : HasCompactSupport ψ)
    (hφ : ∀y,(¬∀j,y j∈Set.Icc (-R) R)→φ y=0)
    (hψ : ∀y,(¬∀j,y j∈Set.Icc (-R) R)→ψ y=0)
    (hb : ∀y,‖φ y-ψ y‖≤ε) :
    ‖(∫y,φ y ∂Measure.pi (fun _ : ι=>μ))-
      ∫y,ψ y ∂Measure.pi (fun _ : ι=>μ)‖≤
        ε*(μ (Set.Icc (-R) R)).toReal^(Fintype.card ι) := by
  classical
  let ν := μ.restrict (Set.Icc (-R) R)
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  rw [integral_pi_restrict_of_box_support μ _ measurableSet_Icc φ hφ,
    integral_pi_restrict_of_box_support μ _ measurableSet_Icc ψ hψ]
  rw [←integral_sub (hcφ.integrable_of_hasCompactSupport hsφ)
    (hcψ.integrable_of_hasCompactSupport hsψ)]
  have h := norm_integral_le_of_norm_le_const
    (μ:=Measure.pi (fun _ : ι=>ν)) (Filter.Eventually.of_forall hb)
  simpa only [measureReal_def,Measure.pi_univ,ν,Measure.restrict_apply_univ,
    Finset.prod_const,Finset.card_univ,ENNReal.toReal_pow] using h

/-- Real scalar form of the compact-box approximation estimate. -/
theorem abs_sub_tensorIntegral_le_mass {q : ℕ}
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    {φ ψ : (Fin q→ℝ)→ℝ} {R ε : ℝ}
    (hcφ : Continuous φ) (hsφ : HasCompactSupport φ)
    (hcψ : Continuous ψ) (hsψ : HasCompactSupport ψ)
    (hφ : ∀y,(¬∀j,y j∈Set.Icc (-R) R)→φ y=0)
    (hψ : ∀y,(¬∀j,y j∈Set.Icc (-R) R)→ψ y=0)
    (hb : ∀y,|φ y-ψ y|≤ε) :
    |(∫y,φ y ∂Measure.pi (fun _ : Fin q=>μ))-
      ∫y,ψ y ∂Measure.pi (fun _ : Fin q=>μ)|≤ε*(μ (Set.Icc (-R) R)).toReal^q := by
  simpa only [Real.norm_eq_abs,Fintype.card_fin] using
    norm_sub_tensorIntegral_le_mass μ hcφ hsφ hcψ hsψ hφ hψ hb

end PolynomialWigner
