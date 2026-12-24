import PolynomialWigner.MinimalCountHierarchy
import PolynomialWigner.CountMicroscopicDecomposition
import PolynomialWigner.OrdinaryCountBudget

/-! The actual microscopic hierarchy from original ordinary resolvent
estimates. Counting, spectral diameter, microscopic decomposition,
reciprocal sums, scalar loop errors and cumulant remainders are proved
internally rather than supplied as extra hypotheses. -/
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
/-- Proposition 4.8 for the original ensemble, conditional only on ordinary
single/averaged resolvent estimates and regular signed two-resolvent traces. -/
theorem minimal_approximateHierarchy_of_ordinary_resolvents
    (D : DysonData P) (A : MinimalDeterministicData p hp P D)
    (L : SpectralRealization W p) (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt D E b)
    (hreal : β=.one → RealCoefficients p)
    (hB : β=.one → ∀i,∃w,B i=descriptorProjectedWord
      (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb w)
    (hraised : ∀K : Set ℂ,IsCompact K → (∀w∈K,w.im≠0) →∀v : ℕ → K,
      ∀δ : ℝ,0<δ → StochasticallyDominated μ
        (fun N ω=>‖((P).evaluate
          (((guardedSpectralParameter N E b.sigma (v N)).re:ℂ)+
            ((|(guardedSpectralParameter N E b.sigma (v N)).im| * (N:ℝ)^δ:ℝ):ℂ)*Complex.I)
          (fun r=>W.X N r ω))⁻¹‖) (fun _=>1))
    (a M : ℝ) (ha : 0<a) (hM : 0≤M) (G : ℝ → ℕ → Set Ω)
    (hG : ∀δ,0<δ → δ<1 → ∀q : ℝ,0<q → ∀ᶠ N in atTop,
      μ (G δ N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-q)))
    (hscalar : ∀δ,0<δ → δ<1 → ∀ᶠ N in atTop,∀ω∈G δ N,∀η,
      (N:ℝ)^(δ-1)≤η → η≤a →
        (physicalStieltjes
          (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω))
          ((E:ℂ)+(η:ℂ)*Complex.I)).im≤M)
    (hlocal : StochasticallyDominated μ
      (fun N ω=>‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        (((P).evaluate ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)-
        D.M ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (htrace : ∀a c (st : Bool×Bool),StochasticallyDominated μ
      (fun N ω=>‖signedTwoTrace
        (((P).evaluate ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)
        (Matrix.kronecker (regularCoordinate b.P 0 a c) (1 : Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ))
      (fun _=>1))
 :
    ApproximateHierarchy μ β (scaledParticles L E b.sigma) b.center := by
  let x := fun N ω=>polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω)
  have hCount := particleDensityBudget_stochasticallyDominated x E a M ha hM G hG hscalar
  apply W.minimal_approximateHierarchy_of_count_event p hp b₀ hnil hb hr ho hs B D A L E b
    hreg hreal hB hraised (freePolynomialDegree p+1)
    (fun N ω=>particleDensityBudget (x N ω) E) (W.inputL2Event 1)
    (W.inputL2Event_real_tail 1 (by norm_num)) hCount
    (W.canonical_spectral_diameter_on_input_event p hp E) _ hlocal htrace
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro ω _ t ht
  exact particleCount_le_densityBudget (x N ω) E t (by omega) ht

end WignerInput
end PolynomialWigner
