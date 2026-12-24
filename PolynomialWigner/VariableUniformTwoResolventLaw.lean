import PolynomialWigner.VariableTwoResolventLaw
import PolynomialWigner.UniformRegularTwoResolventLaw

/-! Uniform regular observables with the actual Wigner input cutoff derived. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
 theorem MinimalDeterministicData.regularTwoResolvent_uniform_variable_cutoff {k d : ℕ}
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : NCPolynomial k} {hp : SelfAdjointPolynomial p} {P : Pencil k d} {D : DysonData P}
    (A : MinimalDeterministicData p hp P D) (W : WignerInput k β Ω μ)
    (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b)
    (M : ℝ) (hM : 0≤M)
    (hSchur : PolynomialSchurControl P) :
    ∃ c : ℝ,0<c ∧ ∀ η : ℕ → ℝ,∀ hη : ∀ N,0<η N,
      (∀ N,0<N → η N≤1) →
      (∀ N : ℕ,0<N → (N:ℝ)^(-(2/3:ℝ))≤η N) →
      (∀ᶠ N in atTop,η N≤c) →
      (∀ ρ : ℝ,0<ρ → Nonempty (OrdinaryResolventEstimateEvent W P D E η M ρ)) →
      ∀ Ba Bb : ℕ → InternalMatrix d,
      (∀N,Matrix.trace (b.P*Ba N)=0) → (∀N,Matrix.trace (b.P*Bb N)=0) →
      (∀N,‖Ba N‖≤1) → (∀N,‖Bb N‖≤1) →
      ∀ s t : Bool,StochasticallyDominated μ
        (fun N ω=>‖Matrix.trace (Bb N*physicalBlockMean (N:ℂ)⁻¹
          (P.physicalTwoResolvent (schurSignedParameter E (η N) s)
            (schurSignedParameter E (η N) t) (fun r=>W.X N r ω) (Ba N)))‖) (fun _=>1) := by
  obtain ⟨c,hc,hZ⟩ := A.regularTraceSize_stochasticallyDominated_variable_cutoff W E b hR M hM hSchur
  refine ⟨c,hc,?_⟩
  intro η hη hηone hlo hsmall hO Ba Bb hBa hBb hBan hBbn s t
  exact canonicalRegularFinFamily_uniform_stochasticallyDominated P b E η hη
    (fun N ω r=>W.X N r ω) Ba Bb hBa hBb hBan hBbn s t (hZ η hη hηone hlo hsmall hO)

end PolynomialWigner
