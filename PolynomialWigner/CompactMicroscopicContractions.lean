import PolynomialWigner.ActualContractionAsymptotics
import PolynomialWigner.UniformMicroscopicHierarchy

/-! Both true contraction estimates on arbitrary compact off-real parameter
sets, with the measurable particle labels and total spectral family used by
the final hierarchy theorem. -/
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
namespace PolynomialWigner

theorem compact_offReal_parameter_geometry (K : Set ℂ) (hK : IsCompact K)
    (hoff : ∀w∈K,w.im≠0) :
    ∃ R m : ℝ,0≤R ∧ 0<m ∧ ∀w∈K,‖w‖≤R ∧ m≤|w.im| := by
  by_cases hne : K.Nonempty
  · obtain ⟨R,hR⟩ := (hK.image continuous_norm).bddAbove
    obtain ⟨w,hw,hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.abs.continuousOn
    exact ⟨|R|,|w.im|,abs_nonneg _,abs_pos.mpr (hoff w hw),
      fun z hz=>⟨(hR ⟨z,hz,rfl⟩).trans (le_abs_self R),hmin hz⟩⟩
  · exact ⟨0,1,le_rfl,by norm_num,fun w hw=>False.elim (hne ⟨w,hw⟩)⟩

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
    (L : SpectralRealization W p) (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (htrace : ∀a c (st : Bool×Bool),StochasticallyDominated μ
      (fun N ω=>‖signedTwoTrace
        (((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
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

include hnil ho htrace hK hoff hwrecip hzrecip in
theorem minimal_compact_interaction_asymptotics :
    let P := polynomialMinimalPencil p hp b₀ hb hr hs B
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
  have hh := W.minimal_interaction_asymptotics p hp b₀ hnil hb hr ho hs B b.P E b.sigma R m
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

include hnil ho htrace hK hoff hwrecip in
theorem minimal_compact_real_transpose_asymptotics
    (hβ : β=.one) (hreal : RealCoefficients p)
    (hB : ∀i,∃s,B i=descriptorProjectedWord (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb s) :
    let P := polynomialMinimalPencil p hp b₀ hb hr hs B
    StochasticallyDominated μ (fun N ω=>
      ‖P.scalarTransposeContraction
        (P.physicalResolvent (guardedSpectralParameter N E b.sigma (w N)) (fun r=>W.X N r ω))-
        Matrix.trace (varianceMap P.K b.P*b.P)*
          resolventDerivative (scaledParticles L E b.sigma N ω) (w N)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  obtain ⟨R,m,hR,hm,hgeom⟩ := compact_offReal_parameter_geometry K hK hoff
  have hσ : b.sigma≠0 := b.sigma_pos.ne'
  have hρ : b.P 0 0=(b.sigma:ℂ) := ((show b.P.IsHermitian from b.hermitianP).coe_re_apply_self 0).symm
  have hh := W.minimal_real_transpose_asymptotics p hp b₀ hnil hb hr ho hs B b.P E b.sigma R m
    b.sigma_pos hR hm hρ (fun N=>(w N:ℂ))
    (Eventually.of_forall (fun N=>hgeom _ (w N).property)) htrace hwrecip hβ hreal hB
  apply hh.mono _ (Eventually.of_forall (fun _=>le_rfl))
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro ω
  rw [guardedSpectralParameter_eq N E b.sigma (w N) (by omega) hσ (hoff _ (w N).property)]
  rw [←L.resolventDerivative_canonical hp N ω E b.sigma (w N)]
  exact le_rfl

end WignerInput
end PolynomialWigner
