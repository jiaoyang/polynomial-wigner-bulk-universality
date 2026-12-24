import PolynomialWigner.PolynomialSchurActualContractions
import PolynomialWigner.CompactMicroscopicContractions

/-! Both true contraction estimates on arbitrary compact off-real parameter
sets, with the measurable particle labels and total spectral family used by
the final hierarchy theorem. -/
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
namespace PolynomialWigner

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P₀ : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P₀.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (L : SpectralRealization W p) (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (htrace : ∀a c (st : Bool×Bool),StochasticallyDominated μ
      (fun N ω=>‖signedTwoTrace
        (((P₀).evaluate
          ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)
        (Matrix.kronecker (regularCoordinate b.P 0 a c) (1 : Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ)) (fun _=>1))
    (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (w z : ℕ → K)
    (hwrecip : StochasticallyDominated μ
      (fun N ω=>normalizedReciprocalSum
        (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω))
        (spectralParameter N E b.sigma (w N))) (fun _=>1))
    (hzrecip : StochasticallyDominated μ
      (fun N ω=>normalizedReciprocalSum
        (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω))
        (spectralParameter N E b.sigma (z N))) (fun _=>1))

include S htrace hK hoff hwrecip hzrecip in
theorem polynomialSchur_compact_interaction_asymptotics :
    let P := P₀
    StochasticallyDominated μ (fun N ω=>
      ‖P.scalarInteraction β (b.sigma:ℂ)
        (P.physicalResolvent (guardedSpectralParameter N E b.sigma (w N)) (fun r=>W.X N r ω))
        (P.physicalResolvent (guardedSpectralParameter N E b.sigma (z N)) (fun r=>W.X N r ω))-
        Matrix.trace (varianceMap P.K b.P*b.P)*(2/β.value)*
          interaction (scaledParticles L E b.sigma N ω) (w N) (z N)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  obtain ⟨R,m,hR,hm,hgeom⟩ := compact_offReal_parameter_geometry K hK hoff
  have hσ : b.sigma≠0 := b.sigma_pos.ne'
  have hρ : b.P 0 0=(b.sigma:ℂ) := ((show b.P.IsHermitian from b.hermitianP).coe_re_apply_self 0).symm
  have hh := W.polynomialSchur_interaction_asymptotics S hp b.P E b.sigma R m
    b.sigma_pos hR hm hρ (fun N=>(w N:ℂ)) (fun N=>(z N:ℂ))
    (Eventually.of_forall (fun N=>hgeom _ (w N).property))
    (Eventually.of_forall (fun N=>hgeom _ (z N).property)) htrace hwrecip hzrecip
  apply hh.mono _ (Eventually.of_forall (fun _=>le_rfl))
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro ω
  rw [guardedSpectralParameter_eq N E b.sigma (w N) (by omega) hσ (hoff _ (w N).property),
    guardedSpectralParameter_eq N E b.sigma (z N) (by omega) hσ (hoff _ (z N).property)]
  rw [←L.interaction_canonical hp N ω E b.sigma (w N) (z N)]
  simp only [polynomialMatrixEigenvalues,mul_comm (2/β.value)]
  exact le_rfl

include S htrace hK hoff hwrecip in
theorem polynomialSchur_compact_real_transpose_asymptotics
    (hβ : β=.one) (hreal : RealCoefficients p)
    (hK0 : ∀i j,star (P₀.K₀ i j)=P₀.K₀ i j)
    (hKcoeff : ∀r i j,star (P₀.K r i j)=P₀.K r i j) :
    let P := P₀
    StochasticallyDominated μ (fun N ω=>
      ‖P.scalarTransposeContraction
        (P.physicalResolvent (guardedSpectralParameter N E b.sigma (w N)) (fun r=>W.X N r ω))-
        Matrix.trace (varianceMap P.K b.P*b.P)*
          resolventDerivative (scaledParticles L E b.sigma N ω) (w N)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  obtain ⟨R,m,hR,hm,hgeom⟩ := compact_offReal_parameter_geometry K hK hoff
  have hσ : b.sigma≠0 := b.sigma_pos.ne'
  have hρ : b.P 0 0=(b.sigma:ℂ) := ((show b.P.IsHermitian from b.hermitianP).coe_re_apply_self 0).symm
  have hh := W.polynomialSchur_real_transpose_asymptotics S hp b.P E b.sigma R m
    b.sigma_pos hR hm hρ (fun N=>(w N:ℂ))
    (Eventually.of_forall (fun N=>hgeom _ (w N).property)) htrace hwrecip hβ hreal hK0 hKcoeff
  apply hh.mono _ (Eventually.of_forall (fun _=>le_rfl))
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro ω
  rw [guardedSpectralParameter_eq N E b.sigma (w N) (by omega) hσ (hoff _ (w N).property)]
  rw [←L.resolventDerivative_canonical hp N ω E b.sigma (w N)]
  exact le_rfl

end WignerInput
end PolynomialWigner
