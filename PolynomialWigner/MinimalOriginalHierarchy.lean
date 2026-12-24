import PolynomialWigner.MinimalGuardedMicroscopicEntries
import PolynomialWigner.CompactMicroscopicContractions

/-! The actual scalar hierarchy assembled from the original resolvent
estimates for one and the same constructed minimal polynomial pencil. -/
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
/-- Proposition 4.8 from original raised-height single-resolvent control,
physical mean decomposition, signed regular traces and reciprocal sums.
All scalar, quadratic, transpose, interaction, cumulant, Taylor, integrability
and compact-uniform expectation steps are proved inside the composition. -/
theorem minimal_approximateHierarchy_of_original_resolvent_estimates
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
    (hmean : ∀K : Set ℂ,IsCompact K → (∀w∈K,w.im≠0) →∀v : ℕ → K,
      StochasticallyDominated μ (fun N ω=>
        ‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
          (((P).evaluate (spectralParameter N E b.sigma (v N)) (fun r=>W.X N r ω))⁻¹)-b.U-
          microscopicResolvent
            (rescaledParticles (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω)
              (fun r=>W.hermitian N r ω)) E b.sigma) b.center (v N) • b.P‖)
        (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (htrace : ∀a c (st : Bool×Bool),StochasticallyDominated μ
      (fun N ω=>‖signedTwoTrace
        (((P).evaluate ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)
        (Matrix.kronecker (regularCoordinate b.P 0 a c) (1 : Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ))
      (fun _=>1))
    (hreciprocal : ∀K : Set ℂ,IsCompact K → (∀w∈K,w.im≠0) →∀v : ℕ → K,
      StochasticallyDominated μ (fun N ω=>normalizedReciprocalSum
        (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω))
        (spectralParameter N E b.sigma (v N))) (fun _=>1)) :
    ApproximateHierarchy μ β (scaledParticles L E b.sigma) b.center := by
  have hsingle (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v : ℕ → K) :=
    polynomialMinimalPencil_guarded_entries p hp b₀ hnil hb hr ho hs B μ
      (fun N ω r=>W.X N r ω) (fun N ω r=>W.hermitian N r ω) E b.sigma (fun N=>v N)
      (hraised K hK hoff v)
  have hdecomp (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v : ℕ → K) :=
    W.microscopic_decomposition_of_canonical p hp P L E b (fun N=>v N)
      (Eventually.of_forall fun N=>hoff _ (v N).property) (hmean K hK hoff v)
  have htrans (hβ : β=.one) (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v : ℕ → K) :=
    W.minimal_compact_real_transpose_asymptotics p hp b₀ hnil hb hr ho hs B L E b htrace
      K hK hoff v (hreciprocal K hK hoff v) hβ (hreal hβ) (hB hβ)
  have hinter (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v z : ℕ → K) :=
    W.minimal_compact_interaction_asymptotics p hp b₀ hnil hb hr ho hs B L E b htrace
      K hK hoff v z (hreciprocal K hK hoff v) (hreciprocal K hK hoff z)
  have hest := W.microscopic_scalar_estimates_of_regular_decomposition p hp P A.realizes D L E b hreg
    hsingle hdecomp htrans hinter
  have hc₀ : Matrix.trace (varianceMap (P).K b.P*b.P)≠0 := by
    intro he
    have hh := hreg.2.1.2.2.1
    change 0<(Matrix.trace (varianceMap (P).K b.P*b.P)).re at hh
    rw [he] at hh
    exact (lt_irrefl 0) hh
  have hcoeff (hβ : β=.one) :=
    polynomialMinimalPencil_coefficients_real p hp (hreal hβ) b₀ hnil hb hr hs B (hB hβ)
  exact W.approximateHierarchy_of_actual_scalar_estimates p hp P D A L E b.sigma (b.U 0 0).re
    (ne_of_gt b.sigma_pos) (Matrix.trace (varianceMap (P).K b.P*b.P)) hc₀
    (fun hβ=>(hcoeff hβ).1) (fun hβ=>(hcoeff hβ).2) hest

end WignerInput
end PolynomialWigner
