import PolynomialWigner.CanonicalScaledMomentEvent
import PolynomialWigner.CanonicalMesoscopicScale

/-! The actual regular two-resolvent law from the ordinary original event. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1200000

/-- The quantitative cumulant proof of Proposition 3.4 is closed for the
actual canonical regular family. Its probabilistic premise is precisely an
ordinary one-resolvent event with a fixed input operator bound; all pair
and triple estimates, transposed solves, integrability, Taylor remainders,
channel estimates, and the moment inequality are derived internally. -/
theorem MinimalDeterministicData.regularTraceSize_stochasticallyDominated {k d : ℕ}
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : NCPolynomial k} {hp : SelfAdjointPolynomial p} {P : Pencil k d} {D : DysonData P}
    (A : MinimalDeterministicData p hp P D) (W : WignerInput k β Ω μ)
    (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b)
    (R a v M : ℝ) (ha : 0≤a) (hv : 0≤v) (hM : 0≤M)
    (hSchur : UniformSchurControl P R a v) :
    ∃ c : ℝ,0<c ∧ ∀ η : ℕ → ℝ,∀ hη : ∀ N,0<η N,
      (∀ N,0<N → η N≤1) →
      (∀ N : ℕ,0<N → (N:ℝ)^(-(2/3:ℝ))≤η N) →
      (∀ᶠ N in atTop,η N≤c) →
      (∀ ρ : ℝ,0<ρ → Nonempty (OrdinaryResolventEvent W P D E η R M ρ)) →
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
  apply F.stochasticallyDominated W p A.realizes η hη hηone
    (fun N hN=>(mesoscopic_weak_scale_and_inverse hN (hlo N hN)).1) _
    R a v b₁ M ha hv hb₁ hM hSchur hB hO Crough r hCrough hrough
  filter_upwards [hsmall,eventually_ge_atTop 1] with N hs hN
  have hNpos : 0<N := by omega
  refine ⟨hlo N hNpos,hs.trans (min_le_right _ _),?_⟩
  have hh := hs.trans (min_le_left _ _)
  linarith

end PolynomialWigner
