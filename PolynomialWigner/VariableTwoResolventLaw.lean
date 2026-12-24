import PolynomialWigner.VariableCanonicalScaledEvent
import PolynomialWigner.CanonicalMesoscopicScale

/-! Proposition 3.4 from ordinary resolvent estimates without a fixed input
operator cutoff. Original Wigner moments supply the simultaneous cutoff, and
all polynomial Schur/cut losses are absorbed before the moment bootstrap. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1600000

/-- The actual constructed minimal pencil has polynomial Schur control;
this is deterministic algebra, rather than a probabilistic premise. -/
theorem polynomialMinimalPencil_polynomialSchurControl {k : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hNil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb₀ : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (basis : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) :
    PolynomialSchurControl (polynomialMinimalPencil p hp b₀ hb₀ hr hs basis) := by
  refine ⟨polynomialBlockL2Constant (minimalSchurBackgroundPolynomial p b₀ hb₀ hr basis),
    polynomialBlockL2Constant (minimalSchurLiftPolynomial p b₀ hb₀ hr basis),
    polynomialBlockL2Constant_nonneg _,polynomialBlockL2Constant_nonneg _,
    polynomialBlockL2Constant_cutoffPolynomialBound _,polynomialBlockL2Constant_cutoffPolynomialBound _,?_⟩
  intro R hR
  exact polynomialMinimalPencil_uniformSchurControl p hp b₀ hNil hb₀ hr ho hs basis R hR

namespace CanonicalMomentData
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {P : Pencil k d} {D : DysonData P} {E : ℝ} {b : BoundaryData d}

theorem stochasticallyDominated_variable_cutoff (F : CanonicalMomentData P D E b)
    (W : WignerInput k β Ω μ) [IsProbabilityMeasure μ]
    (p : NCPolynomial k) (hP : P.Realizes p)
    (η : ℕ → ℝ) (hη : ∀N,0<η N) (hηone : ∀N,0<N → η N≤1)
    (hweak : ∀N : ℕ,0<N → 1≤(Real.sqrt N)^3*(η N)^2)
    (hscale : ∀ᶠ N : ℕ in atTop,(N:ℝ)^(-(2/3:ℝ))≤η N ∧
      η N≤1/(4*(F.leadingThreshold+1)) ∧ η N<F.η₀)
    (b₁ M : ℝ) (hb₁ : 0≤b₁) (hM : 0≤M) (hSchur : PolynomialSchurControl P)
    (hB : ∀i,L2ActionBound (regularCoordinateFamily b i) b₁)
    (hO : ∀ρ : ℝ,0<ρ → Nonempty (OrdinaryResolventEstimateEvent W P D E η M ρ))
    (Crough : ℝ) (r : ℕ) (hCrough : 0≤Crough)
    (hrough : ∀N,0<N → ∀(z : EntryIndex k N → ℂ) (s : Bool) u w,
      ‖((P.evaluate (schurSignedParameter E (η N) s) (hermitianMatricesFromEntries z))⁻¹) u w‖≤
        Crough*((N:ℝ)*entryNormEnvelope z)^r) :
    StochasticallyDominated μ
      (fun N ω=>regularTraceSize (fun j=>(canonicalRegularFinFamily b E (η N) (hη N) j).matrixValue P
        (fun r=>W.X N r ω))) (fun _=>1) := by
  apply W.actualTraceSize_stochasticallyDominated_of_variable_scaled_events P p hP _ F.leadingThreshold
    F.leadingThreshold_nonneg
  intro m δ hδ _hδsmall
  exact F.exists_variable_scaled_event W η hη hηone hweak hscale b₁ M hb₁ hM hSchur hB hO
    Crough r hCrough hrough m δ hδ

end CanonicalMomentData

/-- The final ordinary-event implication contains no fixed input norm bound.
All energy/cut bounds are derived using the actual Wigner operator tail. -/
theorem MinimalDeterministicData.regularTraceSize_stochasticallyDominated_variable_cutoff {k d : ℕ}
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : NCPolynomial k} {hp : SelfAdjointPolynomial p} {P : Pencil k d} {D : DysonData P}
    (A : MinimalDeterministicData p hp P D) (W : WignerInput k β Ω μ)
    (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b)
    (M : ℝ) (hM : 0≤M) (hSchur : PolynomialSchurControl P) :
    ∃c : ℝ,0<c ∧ ∀η : ℕ → ℝ,∀hη : ∀N,0<η N,
      (∀N,0<N → η N≤1) →
      (∀N : ℕ,0<N → (N:ℝ)^(-(2/3:ℝ))≤η N) →
      (∀ᶠ N in atTop,η N≤c) →
      (∀ρ : ℝ,0<ρ → Nonempty (OrdinaryResolventEstimateEvent W P D E η M ρ)) →
      StochasticallyDominated μ
        (fun N ω=>regularTraceSize (fun j=>(canonicalRegularFinFamily b E (η N) (hη N) j).matrixValue P
          (fun r=>W.X N r ω))) (fun _=>1) := by
  obtain ⟨F⟩ := exists_canonicalMomentData P p A.realizes D E b hR A.holomorphic
  have hFη : 0<F.η₀ := F.nonneg.2.2.2.2.2.2.1
  have hC : 0≤F.leadingThreshold := F.leadingThreshold_nonneg
  let c := min (F.η₀/2) (1/(4*(F.leadingThreshold+1)))
  have hc : 0<c := lt_min (by positivity) (by positivity)
  refine ⟨c,hc,?_⟩
  intro η hη hηone hlo hsmall hO
  obtain ⟨b₁,hb₁,hB⟩ := exists_finite_l2_bound (regularCoordinateFamily b)
  obtain ⟨Crough,hCrough,r,hrough⟩ := A.mesoscopic_inverse_growth E η hη hlo
  apply F.stochasticallyDominated_variable_cutoff W p A.realizes η hη hηone
    (fun N hN=>(mesoscopic_weak_scale_and_inverse hN (hlo N hN)).1) _
    b₁ M hb₁ hM hSchur hB hO Crough r hCrough hrough
  filter_upwards [hsmall,eventually_ge_atTop 1] with N hs hN
  have hNpos : 0<N := by omega
  refine ⟨hlo N hNpos,hs.trans (min_le_right _ _),?_⟩
  have hh := hs.trans (min_le_left _ _)
  linarith

end PolynomialWigner
