import PolynomialWigner.WignerContractionAsymptotics
import PolynomialWigner.MinimalMicroscopicDecomposition

/-! The two assertions of Proposition 4.7 with the original polynomial
particle labels. In the real channel the real lift and real pencil are
constructed from real coefficients, rather than assumed. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
set_option maxHeartbeats 1600000
namespace WignerInput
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
    (ρ : InternalMatrix (Fintype.card κ)) (E σ R m : ℝ)
    (hσ : 0<σ) (hR : 0≤R) (hm : 0<m) (hρ : ρ 0 0=(σ:ℂ))
    (w z : ℕ → ℂ)
    (hw : ∀ᶠ N in atTop,‖w N‖≤R ∧ m≤|(w N).im|)
    (hz : ∀ᶠ N in atTop,‖z N‖≤R ∧ m≤|(z N).im|)
    (htrace : ∀a b (st : Bool×Bool),StochasticallyDominated μ
      (fun N ω=>‖signedTwoTrace
        (((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
          ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)
        (Matrix.kronecker (regularCoordinate ρ 0 a b) (1 : Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ)) (fun _=>1))
    (hwrecip : StochasticallyDominated μ
      (fun N ω=>normalizedReciprocalSum
        (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω))
        (spectralParameter N E σ (w N))) (fun _=>1))
    (hzrecip : StochasticallyDominated μ
      (fun N ω=>normalizedReciprocalSum
        (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω))
        (spectralParameter N E σ (z N))) (fun _=>1))

include hnil ho hσ hR hm hρ hw hz htrace hwrecip hzrecip in
 theorem minimal_interaction_asymptotics :
    let P := polynomialMinimalPencil p hp b₀ hb hr hs B
    StochasticallyDominated μ (fun N ω=>
      ‖P.scalarInteraction β (σ:ℂ)
        (P.physicalResolvent (spectralParameter N E σ (w N)) (fun r=>W.X N r ω))
        (P.physicalResolvent (spectralParameter N E σ (z N)) (fun r=>W.X N r ω))-
        (2/β.value)*Matrix.trace (varianceMap P.K ρ*ρ)*interaction
          (rescaledParticles (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω)
            (fun r=>W.hermitian N r ω)) E σ) (w N) (z N)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  let hH := fun N ω=>(show (evalMatrix p (fun r=>W.X N r ω)).IsHermitian from
    hp N (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω))
  let U := fun N ω=>(hH N ω).eigenvectorUnitary.val
  exact W.minimal_interaction_asymptotics_in_basis p hp b₀ hnil hb hr ho hs B
    (fun N ω=>polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω))
    U (fun N ω=>unitary.coe_star_mul_self (hH N ω).eigenvectorUnitary)
    (fun N ω=>unitary.coe_mul_star_self (hH N ω).eigenvectorUnitary)
    (fun N ω=>(hH N ω).spectral_theorem) ρ E σ R m hσ hR hm hρ w z hw hz htrace hwrecip hzrecip

include hnil ho hσ hR hm hρ hw htrace hwrecip in
 theorem minimal_real_transpose_asymptotics
    (hβ : β=.one) (hreal : RealCoefficients p)
    (hB : ∀i,∃s,B i=descriptorProjectedWord (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb s) :
    let P := polynomialMinimalPencil p hp b₀ hb hr hs B
    StochasticallyDominated μ (fun N ω=>
      ‖P.scalarTransposeContraction
        (P.physicalResolvent (spectralParameter N E σ (w N)) (fun r=>W.X N r ω))-
        Matrix.trace (varianceMap P.K ρ*ρ)*resolventDerivative
          (rescaledParticles (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω)
            (fun r=>W.hermitian N r ω)) E σ) (w N)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  have hex (N : ℕ) (ω : Ω) := polynomialMinimal_real_spectral_basis p hp hreal b₀ hnil hb hr ho hs B hB
    (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω)
    (fun r i j=>Complex.conj_eq_iff_im.mpr (W.real_entries hβ N r ω i j))
  choose U hU hUU hUr hH hVreal using hex
  have hK := (polynomialMinimalPencil_coefficients_real p hp hreal b₀ hnil hb hr hs B hB).2
  exact W.minimal_transpose_asymptotics_in_basis p hp b₀ hnil hb hr ho hs B
    (fun N ω=>polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω))
    U hU hUU hH ρ E σ R m hσ hR hm hρ w hw htrace hwrecip
    ((polynomialMinimalPencil p hp b₀ hb hr hs B).transpose_eq_self_of_real hK) hVreal

end WignerInput
end PolynomialWigner
