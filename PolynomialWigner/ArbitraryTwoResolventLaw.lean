import PolynomialWigner.CanonicalTwoResolventLaw
import PolynomialWigner.RegularCoordinateExpansion

/-! Proposition 3.4 for arbitrary fixed regular observables, obtained from
the actual canonical cumulant moment system by finite linear algebra. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

 theorem MinimalDeterministicData.regularTwoResolvent_stochasticallyDominated {k d : ℕ}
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
      ∀ Ba Bb : InternalMatrix d,Matrix.trace (b.P*Ba)=0 → Matrix.trace (b.P*Bb)=0 →
      ∀ s t : Bool,StochasticallyDominated μ
        (fun N ω=>‖Matrix.trace (Bb*physicalBlockMean (N:ℂ)⁻¹
          (P.physicalTwoResolvent (schurSignedParameter E (η N) s)
            (schurSignedParameter E (η N) t) (fun r=>W.X N r ω) Ba))‖) (fun _=>1) := by
  obtain ⟨c,hc,hZ⟩ := A.regularTraceSize_stochasticallyDominated W E b hR R a v M ha hv hM hSchur
  refine ⟨c,hc,?_⟩
  intro η hη hηone hlo hsmall hO Ba Bb hBa hBb s t
  exact canonicalRegularFinFamily_arbitrary_stochasticallyDominated P b E η hη
    (fun N ω r=>W.X N r ω) Ba Bb hBa hBb s t (hZ η hη hηone hlo hsmall hO)

end PolynomialWigner
