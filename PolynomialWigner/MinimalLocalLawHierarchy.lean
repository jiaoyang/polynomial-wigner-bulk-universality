import PolynomialWigner.MinimalOrdinaryHierarchy
import PolynomialWigner.OrdinarySingleEntries
import PolynomialWigner.OrdinaryScalarCountEvent

/-! Proposition 4.8 from the original ordinary local-law events.
The regular two-resolvent traces, microscopic decomposition, scalar loop
estimates, Taylor remainders and all expectation bounds are constructed
inside the proof from these original single/averaged/off-diagonal events. -/
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1600000
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hnil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
local notation "P" => polynomialMinimalPencil p hp b₀ hb hr hs B

include hnil ho in
/-- The full actual hierarchy follows from the ordinary single-entry,
uniform averaged, and mesoscopic one-resolvent events. No two-resolvent,
counting, microscopic, scalar-error, or cumulant estimate is assumed. -/
theorem minimal_approximateHierarchy_of_local_law_events
    (D : DysonData P) (A : MinimalDeterministicData p hp P D)
    (L : SpectralRealization W p) (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt D E b)
    (hreal : β=.one → RealCoefficients p)
    (hB : β=.one → ∀i,∃w,B i=descriptorProjectedWord
      (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb w)
    (hraised : ∀K : Set ℂ,IsCompact K → (∀w∈K,w.im≠0) →∀v : ℕ → K,
      ∀δ : ℝ,0<δ → Nonempty (OrdinarySingleEntryEvent W P
        (fun N=>((guardedSpectralParameter N E b.sigma (v N)).re:ℂ)+
          ((|(guardedSpectralParameter N E b.sigma (v N)).im| * (N:ℝ)^δ:ℝ):ℂ)*Complex.I)))
    (a₀ : ℝ) (ha₀ : 0<a₀) (G : ℝ → ℝ → ℕ → Set Ω)
    (hG : ∀δ,0<δ → δ<1 → ∀ρ,0<ρ → ∀q : ℝ,0<q → ∀ᶠ N in atTop,
      μ (G δ ρ N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-q)))
    (hmean : ∀δ,0<δ → δ<1 → ∀ρ,0<ρ → ∀ᶠ N in atTop,∀ω∈G δ ρ N,∀η,
      (N:ℝ)^(δ-1)≤η → η≤a₀ →
      ‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        (((P).evaluate ((E:ℂ)+(η:ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)-
          D.M ((E:ℂ)+(η:ℂ)*Complex.I)‖≤(N:ℝ)^ρ/((N:ℝ)*η))
    (M : ℝ) (hM : 0≤M)
    (hO : ∀ρ : ℝ,0<ρ → Nonempty
      (OrdinaryResolventEstimateEvent W P D E mesoscopicTraceHeight M ρ)) :
    ApproximateHierarchy μ β (scaledParticles L E b.sigma) b.center := by
  have hraised' (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v : ℕ → K)
      (δ : ℝ) (hδ : 0<δ) := (hraised K hK hoff v δ hδ).some.stochasticallyDominated
  obtain ⟨a,C,ha,hC,H,hH,hscalar⟩ := W.ordinary_scalar_count_event_of_averaged
    p hp b₀ hnil hb hr ho hs B D E b hreg A.holomorphic a₀ ha₀ G hG hmean
  have hlocal := averaged_reference_of_uniform_event W P D E a₀ ha₀ G hG hmean
  have hSchur := polynomialMinimalPencil_polynomialSchurControl p hp b₀ hnil hb hr ho hs B
  have htrace := A.signed_regular_traces_of_ordinary_events W E b hreg M hM hSchur hO
  exact W.minimal_approximateHierarchy_of_ordinary_resolvents p hp b₀ hnil hb hr ho hs B
    D A L E b hreg hreal hB hraised' a C ha hC H hH hscalar hlocal htrace

end WignerInput
end PolynomialWigner
