import PolynomialWigner.ActualMicroscopicDecomposition
import PolynomialWigner.PolynomialSpectralDiameter

/-! Original-Wigner microscopic decomposition with the spectral diameter
derived on the genuine input event. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
theorem overwhelming_event_intersection {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (G H : ℕ → Set Ω)
    (hG : ∀D : ℝ,0<D → ∀ᶠ N in atTop,μ (G N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hH : ∀D : ℝ,0<D → ∀ᶠ N in atTop,μ (H N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D))) :
    ∀D : ℝ,0<D → ∀ᶠ N in atTop,μ (G N ∩ H N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)) := by
  intro D hD
  filter_upwards [hG (D+1) (by linarith),hH (D+1) (by linarith),eventually_ge_atTop 2]
    with N hGN hHN hN
  have hn2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hn : 0<(N:ℝ) := by linarith
  rw [Set.compl_inter]
  apply (measure_union_le _ _).trans
  apply (add_le_add hGN hHN).trans
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hn.le _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = 2*(N:ℝ)^(-(D+1)) := by ring
    _ ≤ (N:ℝ)*(N:ℝ)^(-(D+1)) := mul_le_mul_of_nonneg_right hn2 (Real.rpow_nonneg hn.le _)
    _ = (N:ℝ)^(-D) := by
      nth_rw 1 [← Real.rpow_one (N:ℝ)]
      rw [← Real.rpow_add hn]
      congr 1
      ring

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
    (Count : ℕ → Ω → ℝ) (G : ℕ → Set Ω)
    (hG : ∀D : ℝ,0<D → ∀ᶠ N in atTop,μ (G N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hCount : StochasticallyDominated μ Count (fun _ => 1))
    (hcount : ∀ᶠ N in atTop,∀ω∈G N,∀v,1/(N:ℝ)≤v →
      particleCount (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω))
        (E-v) (E+v)≤(N:ℝ)*|Count N ω| * v)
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

include hnil ho hR hHol hRbound hm hw hG hCount hcount htrace hlocal in
/-- Actual microscopic matrix decomposition with no supplied global spectral
weight estimate and no supplied microscopic reciprocal estimate. -/
theorem minimal_microscopic_decomposition :
    StochasticallyDominated μ
      (fun N ω=>‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        (((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
          (spectralParameter N E b.sigma (w N)) (fun r=>W.X N r ω))⁻¹)-b.U-
        microscopicResolvent
          (rescaledParticles (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω)
            (fun r=>W.hermitian N r ω)) E b.sigma) b.center (w N) • b.P‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  let H := fun N=>G N ∩ W.inputL2Event 1 N
  have hH := overwhelming_event_intersection G (W.inputL2Event 1) hG
    (W.inputL2Event_real_tail 1 (by norm_num))
  apply W.minimal_microscopic_decomposition_of_counts p hp b₀ hnil hb hr ho hs B D E b hR hHol
    w R m hRbound hm hw (freePolynomialDegree p+1) Count H hH hCount _ _ htrace hlocal
  · filter_upwards [W.canonical_spectral_diameter_on_input_event p hp E] with N hN
    intro ω hω i
    exact hN ω hω.2 i
  · filter_upwards [hcount] with N hN
    intro ω hω v hv
    exact hN ω hω.1 v hv

end WignerInput
end PolynomialWigner
