import PolynomialWigner.StochasticSchurRandomBounds
import PolynomialWigner.WignerPolynomialNorm
import PolynomialWigner.RealMinimalAssembly
import PolynomialWigner.MinimalSpectralContractions

/-! Proposition 4.7 for the original Wigner ensemble and actual minimal
pencil. The bounded Schur coefficients and the overlap maximum are derived,
not included as contraction-error hypotheses. -/
noncomputable section
open scoped BigOperators Topology Matrix.L2OpNorm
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
    (x : (N : ℕ) → Ω → Fin N → ℝ)
    (U : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀N ω,(U N ω).conjTranspose*U N ω=1)
    (hUU : ∀N ω,U N ω*(U N ω).conjTranspose=1)
    (hH : ∀N ω,evalMatrix p (fun r=>W.X N r ω)=
      U N ω*Matrix.diagonal (fun i=>(x N ω i:ℂ))*(U N ω).conjTranspose)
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
      (fun N ω=>normalizedReciprocalSum (x N ω) (spectralParameter N E σ (w N))) (fun _=>1))
    (hzrecip : StochasticallyDominated μ
      (fun N ω=>normalizedReciprocalSum (x N ω) (spectralParameter N E σ (z N))) (fun _=>1))

include hnil ho hU hUU hH hσ hR hm hρ hw hz htrace hwrecip hzrecip in
 theorem minimal_interaction_asymptotics_in_basis :
    let P := polynomialMinimalPencil p hp b₀ hb hr hs B
    StochasticallyDominated μ (fun N ω=>
      ‖P.scalarInteraction β (σ:ℂ)
        (P.physicalResolvent (spectralParameter N E σ (w N)) (fun r=>W.X N r ω))
        (P.physicalResolvent (spectralParameter N E σ (z N)) (fun r=>W.X N r ω))-
        (2/β.value)*Matrix.trace (varianceMap P.K ρ*ρ)*interaction (rescaledParticles (x N ω) E σ) (w N) (z N)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  let P := polynomialMinimalPencil p hp b₀ hb hr hs B
  let D := fun N ω=>minimalSchurBackground p b₀ hb hr B (fun r=>W.X N r ω)
  let L := fun N ω=>minimalSchurLift p b₀ hb hr B (fun r=>W.X N r ω)
  let V := fun N ω=>L N ω*U N ω
  have hδ := minimalMesoscopicOverlap_stochasticallyDominated_in_basis p hp b₀ hnil hb hr ho hs B
    (fun N ω r=>W.X N r ω) (fun N ω r=>W.hermitian N r ω) x U hU hUU hH E ρ htrace
  have hboundV : ∀N ω,L2ActionBound (V N ω) ‖L N ω‖ := by
    intro N ω
    simpa only [mul_one] using (l2ActionBound_opNorm (L N ω)).mul (l2ActionBound_unitary (U N ω) (hU N ω))
  have hGram : ∀N ω,(V N ω).conjTranspose*fullPhysicalLift (distinguished (Fintype.card κ))*V N ω=
      (1 : Matrix (Fin N) (Fin N) ℂ) := by
    intro N ω
    change (L N ω*U N ω).conjTranspose*_*(_*U N ω)=_
    calc
      _=(U N ω).conjTranspose*((L N ω).conjTranspose*fullPhysicalLift (distinguished (Fintype.card κ))*L N ω)*U N ω := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _=1 := by rw [minimalSchurLift_distinguished_gram,Matrix.mul_one,hU]
  have hh := P.spectralSchur_interaction_stochasticallyDominated_random_bounds D V x ρ 0
    (fun r=>‖P.K r‖) (fun N ω=>‖D N ω‖) (fun N ω=>‖L N ω‖) E σ R m
    (fun _ _=>norm_nonneg _) (fun _=>norm_nonneg _) (fun _ _=>norm_nonneg _)
    (W.minimalSchurBackground_stochasticallyDominated p b₀ hb hr B)
    (W.minimalSchurLift_stochasticallyDominated p b₀ hb hr B)
    hσ hR hm (fun r=>l2ActionBound_opNorm _) hρ w z hw hz hδ hwrecip hzrecip (fun _=>Set.univ)
    (fun s hs=>Eventually.of_forall fun N=>by simp)
    (Eventually.of_forall fun N ω _=>l2ActionBound_opNorm _)
    (Eventually.of_forall fun N ω _=>hboundV N ω) β
    (Eventually.of_forall fun N ω _=>minimalSchurBackground_mul_distinguished p b₀ hb hr B _)
    (Eventually.of_forall fun N ω _=>distinguished_mul_minimalSchurBackground p b₀ hb hr B _)
    (Eventually.of_forall fun N ω _=>hGram N ω)
  apply hh.mono _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [eventually_ge_atTop 1,hw,hz] with N hN hwN hzN
  intro ω
  have he (y : ℂ) (hy : y.im≠0) :
      P.physicalResolvent y (fun r=>W.X N r ω)=physicalBlocks
        (D N ω+V N ω*Matrix.diagonal (fun i=>((x N ω i:ℂ)-y)⁻¹)*(V N ω).conjTranspose) := by
    rw [Pencil.physicalResolvent,polynomialMinimalPencil_spectral_inverse_in_basis p hp b₀ hnil hb hr ho hs B
      (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω) (x N ω) (U N ω) (hU N ω) (hUU N ω) (hH N ω) y hy]
  have hwi := (microscopic_parameter_count_geometry N hN E σ R m hσ hR hm (w N) hwN.1 hwN.2).2.1
  have hzi := (microscopic_parameter_count_geometry N hN E σ R m hσ hR hm (z N) hzN.1 hzN.2).2.1
  rw [he _ hwi,he _ hzi]
  exact le_rfl

include hnil ho hU hUU hH hσ hR hm hρ hw htrace hwrecip in
 theorem minimal_transpose_asymptotics_in_basis
    (hKreal : ∀r,((polynomialMinimalPencil p hp b₀ hb hr hs B).K r).transpose=
      (polynomialMinimalPencil p hp b₀ hb hr hs B).K r)
    (hVreal : ∀N ω i j,star ((minimalSchurLift p b₀ hb hr B (fun r=>W.X N r ω)*U N ω) i j)=
      (minimalSchurLift p b₀ hb hr B (fun r=>W.X N r ω)*U N ω) i j) :
    let P := polynomialMinimalPencil p hp b₀ hb hr hs B
    StochasticallyDominated μ (fun N ω=>
      ‖P.scalarTransposeContraction
        (P.physicalResolvent (spectralParameter N E σ (w N)) (fun r=>W.X N r ω))-
        Matrix.trace (varianceMap P.K ρ*ρ)*resolventDerivative (rescaledParticles (x N ω) E σ) (w N)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  let P := polynomialMinimalPencil p hp b₀ hb hr hs B
  let D := fun N ω=>minimalSchurBackground p b₀ hb hr B (fun r=>W.X N r ω)
  let L := fun N ω=>minimalSchurLift p b₀ hb hr B (fun r=>W.X N r ω)
  let V := fun N ω=>L N ω*U N ω
  have hδ := minimalMesoscopicOverlap_stochasticallyDominated_in_basis p hp b₀ hnil hb hr ho hs B
    (fun N ω r=>W.X N r ω) (fun N ω r=>W.hermitian N r ω) x U hU hUU hH E ρ htrace
  have hboundV : ∀N ω,L2ActionBound (V N ω) ‖L N ω‖ := by
    intro N ω
    simpa only [mul_one] using (l2ActionBound_opNorm (L N ω)).mul (l2ActionBound_unitary (U N ω) (hU N ω))
  have hh := P.spectralSchur_transpose_stochasticallyDominated_random_bounds D V x ρ 0
    (fun r=>‖P.K r‖) (fun N ω=>‖D N ω‖) (fun N ω=>‖L N ω‖) E σ R m
    (fun _ _=>norm_nonneg _) (fun _=>norm_nonneg _) (fun _ _=>norm_nonneg _)
    (W.minimalSchurBackground_stochasticallyDominated p b₀ hb hr B)
    (W.minimalSchurLift_stochasticallyDominated p b₀ hb hr B)
    hσ hR hm (fun r=>l2ActionBound_opNorm _) hρ w hw hδ hwrecip (fun _=>Set.univ)
    (fun s hs=>Eventually.of_forall fun N=>by simp)
    (Eventually.of_forall fun N ω _=>l2ActionBound_opNorm _)
    (Eventually.of_forall fun N ω _=>hboundV N ω) hKreal
    (Eventually.of_forall fun N ω _=>hVreal N ω)
  apply hh.mono _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [eventually_ge_atTop 1,hw] with N hN hwN
  intro ω
  have hwi := (microscopic_parameter_count_geometry N hN E σ R m hσ hR hm (w N) hwN.1 hwN.2).2.1
  rw [Pencil.physicalResolvent,polynomialMinimalPencil_spectral_inverse_in_basis p hp b₀ hnil hb hr ho hs B
    (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω) (x N ω) (U N ω) (hU N ω) (hUU N ω) (hH N ω)
    (spectralParameter N E σ (w N)) hwi]
  exact le_rfl

end WignerInput
end PolynomialWigner
