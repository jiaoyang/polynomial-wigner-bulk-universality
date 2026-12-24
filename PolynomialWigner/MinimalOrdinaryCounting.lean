import PolynomialWigner.WeakOrdinaryCounting
import PolynomialWigner.MinimalWeakOrdinaryLaw

/-! The all-radius particle-count budget for the original polynomial Wigner
model, with the ordinary local-law premise discharged. -/
noncomputable section
open scoped Topology
open MeasureTheory Filter
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem minimal_particleDensityBudget_stochasticallyDominated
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
    StochasticallyDominated μ
      (fun N ω=>particleDensityBudget (polynomialMatrixEigenvalues p hp
        (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω)) E) (fun _=>1) := by
  obtain ⟨δ,hδ,hlaw⟩ := W.minimal_weak_ordinary_entrywise_law p hp b₀ hNil hb hr ho hs B E hR
  exact hlaw.particleDensityBudget_stochasticallyDominated hδ.le p hp
    (polynomialMinimalPencil_realizes p hp b₀ hNil hb hr ho hs B) hR

/-- Bounded ordinary single-entry events for the actual minimal pencil,
uniformly over all admissible deterministic spectral sequences. -/
theorem minimal_ordinary_single_entry_events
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
    ∃a : ℝ,0<a ∧ ∀γ : ℝ,0<γ → γ≤1 → ∀z : ℕ → ℂ,
      (∀ᶠ N : ℕ in atTop,|(z N).re-E|≤a ∧ (N:ℝ)^(γ-1)≤(z N).im ∧ (z N).im≤1) →
      Nonempty (OrdinarySingleEntryEvent W (polynomialMinimalPencil p hp b₀ hb hr hs B) z) := by
  obtain ⟨δ,hδ,hlaw⟩ := W.minimal_weak_ordinary_entrywise_law p hp b₀ hNil hb hr ho hs B E hR
  exact hlaw.bounded_single_entry_events hδ hR

end WignerInput
end PolynomialWigner
