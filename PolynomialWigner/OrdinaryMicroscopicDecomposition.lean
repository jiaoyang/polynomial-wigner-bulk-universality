import PolynomialWigner.CountMicroscopicDecomposition
import PolynomialWigner.OrdinaryCountBudget

/-! The microscopic matrix law from original ordinary scalar-resolvent,
averaged and signed two-resolvent events. All spectral budgets are derived. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
namespace WignerInput
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hnil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (D : DysonData (polynomialMinimalPencil p hp b₀ hb hr hs B))
    (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hR : RegularAt D E b) (hHol : UpperHolomorphic D)
    (w : ℕ → ℂ) (R m : ℝ) (hRbound : 0≤R) (hm : 0<m)
    (hw : ∀ᶠ N in atTop,‖w N‖≤R ∧ m≤|(w N).im|)
    (a M : ℝ) (ha : 0<a) (hM : 0≤M) (G : ℝ → ℕ → Set Ω)
    (hG : ∀δ,0<δ → δ<1 → ∀D : ℝ,0<D → ∀ᶠ N in atTop,
      μ (G δ N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hscalar : ∀δ,0<δ → δ<1 → ∀ᶠ N in atTop,∀ω∈G δ N,∀η,
      (N:ℝ)^(δ-1)≤η → η≤a →
        (physicalStieltjes (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω)
          (fun r=>W.hermitian N r ω)) ((E:ℂ)+(η:ℂ)*Complex.I)).im≤M)
    (htrace : ∀a c (st : Bool×Bool),StochasticallyDominated μ
      (fun N ω=>‖signedTwoTrace
        (((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
          ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)
        (Matrix.kronecker (regularCoordinate b.P 0 a c) (1 : Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ))
      (fun _=>1))
    (hlocal : StochasticallyDominated μ
      (fun N ω=>‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        (((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
          ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)-
        D.M ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)))

include hnil ho hR hHol hRbound hm hw ha hM hG hscalar htrace hlocal in
/-- Actual microscopic matrix decomposition from the ordinary scalar local
law, with count, diameter, overlap and reciprocal budgets all discharged. -/
theorem minimal_microscopic_decomposition_of_ordinary_scalar :
    StochasticallyDominated μ
      (fun N ω=>‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        (((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
          (spectralParameter N E b.sigma (w N)) (fun r=>W.X N r ω))⁻¹)-b.U-
        microscopicResolvent
          (rescaledParticles (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω)
            (fun r=>W.hermitian N r ω)) E b.sigma) b.center (w N) • b.P‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  let x := fun N ω=>polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω)
    (fun r=>W.hermitian N r ω)
  let Count := fun N ω=>particleDensityBudget (x N ω) E
  have hCount : StochasticallyDominated μ Count (fun _=>1) :=
    particleDensityBudget_stochasticallyDominated x E a M ha hM G hG hscalar
  apply W.minimal_microscopic_decomposition p hp b₀ hnil hb hr ho hs B D E b hR hHol
    w R m hRbound hm hw Count (fun _=>Set.univ) _ hCount _ htrace hlocal
  · intro D hD
    exact Eventually.of_forall fun N=>by simp
  · filter_upwards [eventually_ge_atTop 1] with N hN
    intro ω hω v hv
    exact particleCount_le_densityBudget (x N ω) E v (by omega) hv

end WignerInput
end PolynomialWigner
