import PolynomialWigner.MinimalOriginalHierarchy
import PolynomialWigner.ActualMicroscopicDecomposition

/-! The actual hierarchy from an original scalar count event and
ordinary resolvent estimates. Microscopic mean and reciprocal budgets
are constructed internally from Wigner inputs and this count event. -/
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
/-- The true approximate hierarchy follows from raised-height single laws,
the averaged reference law, regular signed traces, and an original scalar
count event. No microscopic decomposition or reciprocal bound is assumed. -/
theorem minimal_approximateHierarchy_of_count_event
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
    (Diameter : ℕ) (Count : ℕ → Ω → ℝ) (G : ℕ → Set Ω)
    (hG : ∀q : ℝ,0<q → ∀ᶠ N in atTop,μ (G N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-q)))
    (hCount : StochasticallyDominated μ Count (fun _=>1))
    (hdiam : ∀ᶠ N in atTop,∀ω∈G N,∀i,
      |polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω) i-E|≤(N:ℝ)^Diameter)
    (hcount : ∀ᶠ N in atTop,∀ω∈G N,∀t,1/(N:ℝ)≤t →
      particleCount (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω))
        (E-t) (E+t)≤(N:ℝ)*|Count N ω| * t)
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
  have hmean (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v : ℕ → K) :
      StochasticallyDominated μ (fun N ω=>
        ‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
          (((P).evaluate (spectralParameter N E b.sigma (v N)) (fun r=>W.X N r ω))⁻¹)-b.U-
          microscopicResolvent (rescaledParticles (x N ω) E b.sigma) b.center (v N) • b.P‖)
        (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
    obtain ⟨R,m,hR,hm,hgeom⟩ := compact_offReal_parameter_geometry K hK hoff
    exact W.minimal_microscopic_decomposition_of_counts p hp b₀ hnil hb hr ho hs B D E b hreg A.holomorphic
      (fun N=>v N) R m hR hm (Eventually.of_forall fun N=>hgeom _ (v N).property)
      Diameter Count G hG hCount hdiam hcount htrace hlocal
  have hreciprocal (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v : ℕ → K) :
      StochasticallyDominated μ
        (fun N ω=>normalizedReciprocalSum (x N ω) (spectralParameter N E b.sigma (v N))) (fun _=>1) := by
    obtain ⟨R,m,hR,hm,hgeom⟩ := compact_offReal_parameter_geometry K hK hoff
    have hh := microscopicReciprocalPair_stochasticallyDominated_of_counts x E b.sigma R m
      b.sigma_pos hR hm (fun N=>v N) (Eventually.of_forall fun N=>hgeom _ (v N).property)
      Diameter Count hCount G hG hdiam hcount
    apply hh.mono _ (Eventually.of_forall fun _=>le_rfl)
    apply Eventually.of_forall
    intro N ω
    have h₁ : 0≤normalizedReciprocalSum (x N ω) (spectralParameter N E b.sigma (v N)) := by
      unfold normalizedReciprocalSum; positivity
    have h₂ : 0≤normalizedReciprocalSum (x N ω) ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I) := by
      unfold normalizedReciprocalSum; positivity
    rw [abs_of_nonneg h₁,abs_of_nonneg (add_nonneg h₁ h₂)]
    exact le_add_of_nonneg_right h₂
  exact W.minimal_approximateHierarchy_of_original_resolvent_estimates p hp b₀ hnil hb hr ho hs B
    D A L E b hreg hreal hB hraised hmean htrace hreciprocal

end WignerInput
end PolynomialWigner
