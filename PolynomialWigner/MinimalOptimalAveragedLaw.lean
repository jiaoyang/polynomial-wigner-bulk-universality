import PolynomialWigner.OptimalAveragedLocalLaw

/-! The optimal averaged ordinary local law for the actual canonical minimal
pencil and Fock Dyson branch, proved from original Wigner assumptions. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem minimal_optimal_averaged_strip_law
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hNil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (E : ℝ)
    (hR : ConditionR (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData E) :
    let P := polynomialMinimalPencil p hp b₀ hb hr hs B
    let D := (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData
    ∃δ : ℝ,0 < δ ∧ OptimalAveragedStripLaw W P D E δ := by
  intro P D
  obtain ⟨C⟩ := W.minimal_fluctuation_analytic_control p hp b₀ hNil hb hr ho hs B E hR
  obtain ⟨R⟩ := conditionR_regularRectangleControl D E hR
    (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).upperHolomorphic
  obtain ⟨δs,hδs,hsharp⟩ := W.minimal_sharp_ordinary_entrywise_law p hp b₀ hNil hb hr ho hs B E hR
  let δ := min δs (min C.width R.width)
  have hδ : 0 < δ := lt_min hδs (lt_min C.width_pos R.width_pos)
  have hδR : δ ≤ R.width := (min_le_right _ _).trans (min_le_right _ _)
  have hδC : δ ≤ C.width := (min_le_right _ _).trans (min_le_left _ _)
  let R' := R.restrict δ hδ hδR
  refine ⟨δ,hδ,?_⟩
  exact (W.optimal_averaged_law_on_rectangle P
    (polynomialMinimalPencil_realizes p hp b₀ hNil hb hr ho hs B) D E R' C hδC
    (hsharp.mono_width (min_le_left _ _))).signed

end WignerInput
end PolynomialWigner
