import PolynomialWigner.PolynomialSchurContractionAsymptotics
import PolynomialWigner.PolynomialSchurRealBasis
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
    {P₀ : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P₀.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (ρ : InternalMatrix (Fintype.card κ)) (E σ R m : ℝ)
    (hσ : 0<σ) (hR : 0≤R) (hm : 0<m) (hρ : ρ 0 0=(σ:ℂ))
    (w z : ℕ → ℂ)
    (hw : ∀ᶠ N in atTop,‖w N‖≤R ∧ m≤|(w N).im|)
    (hz : ∀ᶠ N in atTop,‖z N‖≤R ∧ m≤|(z N).im|)
    (htrace : ∀a b (st : Bool×Bool),StochasticallyDominated μ
      (fun N ω=>‖signedTwoTrace
        (((P₀).evaluate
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

include S hσ hR hm hρ hw hz htrace hwrecip hzrecip in
 theorem polynomialSchur_interaction_asymptotics :
    let P := P₀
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
  exact W.polynomialSchur_interaction_asymptotics_in_basis S hp
    (fun N ω=>polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω))
    U (fun N ω=>unitary.coe_star_mul_self (hH N ω).eigenvectorUnitary)
    (fun N ω=>unitary.coe_mul_star_self (hH N ω).eigenvectorUnitary)
    (fun N ω=>(hH N ω).spectral_theorem) ρ E σ R m hσ hR hm hρ w z hw hz htrace hwrecip hzrecip

include S hσ hR hm hρ hw htrace hwrecip in
 theorem polynomialSchur_real_transpose_asymptotics
    (hβ : β=.one) (hreal : RealCoefficients p)
    (hK0 : ∀i j,star (P₀.K₀ i j)=P₀.K₀ i j)
    (hK : ∀r i j,star (P₀.K r i j)=P₀.K r i j) :
    let P := P₀
    StochasticallyDominated μ (fun N ω=>
      ‖P.scalarTransposeContraction
        (P.physicalResolvent (spectralParameter N E σ (w N)) (fun r=>W.X N r ω))-
        Matrix.trace (varianceMap P.K ρ*ρ)*resolventDerivative
          (rescaledParticles (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω)
            (fun r=>W.hermitian N r ω)) E σ) (w N)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  have hex (N : ℕ) (ω : Ω) := S.real_spectral_basis hK0 hK
    (fun r=>W.X N r ω)
    (fun r i j=>Complex.conj_eq_iff_im.mpr (W.real_entries hβ N r ω i j))
    hp hreal (fun r=>W.hermitian N r ω)
  choose U hU hUU hUr hH hVreal using hex
  exact W.polynomialSchur_transpose_asymptotics_in_basis S hp
    (fun N ω=>polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω))
    U hU hUU hH ρ E σ R m hσ hR hm hρ w hw htrace hwrecip
    ((P₀).transpose_eq_self_of_real hK) hVreal

end WignerInput
end PolynomialWigner
