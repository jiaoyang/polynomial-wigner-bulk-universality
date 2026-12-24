import PolynomialWigner.StochasticSchurRandomBounds
import PolynomialWigner.WignerPolynomialNorm
import PolynomialWigner.PolynomialSchurSpectralBasis
import PolynomialWigner.PolynomialSchurNorm

/-! Proposition 4.7 for the original Wigner ensemble and arbitrary polynomial Schur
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
    {P₀ : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P₀.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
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
        (((P₀).evaluate
          ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)
        (Matrix.kronecker (regularCoordinate ρ 0 a b) (1 : Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ)) (fun _=>1))
    (hwrecip : StochasticallyDominated μ
      (fun N ω=>normalizedReciprocalSum (x N ω) (spectralParameter N E σ (w N))) (fun _=>1))
    (hzrecip : StochasticallyDominated μ
      (fun N ω=>normalizedReciprocalSum (x N ω) (spectralParameter N E σ (z N))) (fun _=>1))

include S hp hU hUU hH hσ hR hm hρ hw hz htrace hwrecip hzrecip in
 theorem polynomialSchur_interaction_asymptotics_in_basis :
    let P := P₀
    StochasticallyDominated μ (fun N ω=>
      ‖P.scalarInteraction β (σ:ℂ)
        (P.physicalResolvent (spectralParameter N E σ (w N)) (fun r=>W.X N r ω))
        (P.physicalResolvent (spectralParameter N E σ (z N)) (fun r=>W.X N r ω))-
        (2/β.value)*Matrix.trace (varianceMap P.K ρ*ρ)*interaction (rescaledParticles (x N ω) E σ) (w N) (z N)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  let P := P₀
  let D := fun N ω=>S.schurBackground (fun r=>W.X N r ω)
  let L := fun N ω=>S.schurLift (fun r=>W.X N r ω)
  let V := fun N ω=>L N ω*U N ω
  have hδ := S.overlapMaximum_stochasticallyDominated_in_basis hp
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
      _=1 := by rw [S.schurLift_distinguished_gram,Matrix.mul_one,hU]
  have hh := P.spectralSchur_interaction_stochasticallyDominated_random_bounds D V x ρ 0
    (fun r=>‖P.K r‖) (fun N ω=>‖D N ω‖) (fun N ω=>‖L N ω‖) E σ R m
    (fun _ _=>norm_nonneg _) (fun _=>norm_nonneg _) (fun _ _=>norm_nonneg _)
    (S.schurBackground_stochasticallyDominated W)
    (S.schurLift_stochasticallyDominated W)
    hσ hR hm (fun r=>l2ActionBound_opNorm _) hρ w z hw hz hδ hwrecip hzrecip (fun _=>Set.univ)
    (fun s hs=>Eventually.of_forall fun N=>by simp)
    (Eventually.of_forall fun N ω _=>l2ActionBound_opNorm _)
    (Eventually.of_forall fun N ω _=>hboundV N ω) β
    (Eventually.of_forall fun N ω _=>S.schurBackground_mul_distinguished _)
    (Eventually.of_forall fun N ω _=>S.distinguished_mul_schurBackground _)
    (Eventually.of_forall fun N ω _=>hGram N ω)
  apply hh.mono _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [eventually_ge_atTop 1,hw,hz] with N hN hwN hzN
  intro ω
  have he (y : ℂ) (hy : y.im≠0) :
      P.physicalResolvent y (fun r=>W.X N r ω)=physicalBlocks
        (D N ω+V N ω*Matrix.diagonal (fun i=>((x N ω i:ℂ)-y)⁻¹)*(V N ω).conjTranspose) := by
    rw [Pencil.physicalResolvent,S.spectral_inverse_in_basis hp
      (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω) (x N ω) (U N ω) (hU N ω) (hUU N ω) (hH N ω) y hy]
  have hwi := (microscopic_parameter_count_geometry N hN E σ R m hσ hR hm (w N) hwN.1 hwN.2).2.1
  have hzi := (microscopic_parameter_count_geometry N hN E σ R m hσ hR hm (z N) hzN.1 hzN.2).2.1
  rw [he _ hwi,he _ hzi]
  exact le_rfl

include S hp hU hUU hH hσ hR hm hρ hw htrace hwrecip in
 theorem polynomialSchur_transpose_asymptotics_in_basis
    (hKreal : ∀r,((P₀).K r).transpose=
      (P₀).K r)
    (hVreal : ∀N ω i j,star ((S.schurLift (fun r=>W.X N r ω)*U N ω) i j)=
      (S.schurLift (fun r=>W.X N r ω)*U N ω) i j) :
    let P := P₀
    StochasticallyDominated μ (fun N ω=>
      ‖P.scalarTransposeContraction
        (P.physicalResolvent (spectralParameter N E σ (w N)) (fun r=>W.X N r ω))-
        Matrix.trace (varianceMap P.K ρ*ρ)*resolventDerivative (rescaledParticles (x N ω) E σ) (w N)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  let P := P₀
  let D := fun N ω=>S.schurBackground (fun r=>W.X N r ω)
  let L := fun N ω=>S.schurLift (fun r=>W.X N r ω)
  let V := fun N ω=>L N ω*U N ω
  have hδ := S.overlapMaximum_stochasticallyDominated_in_basis hp
    (fun N ω r=>W.X N r ω) (fun N ω r=>W.hermitian N r ω) x U hU hUU hH E ρ htrace
  have hboundV : ∀N ω,L2ActionBound (V N ω) ‖L N ω‖ := by
    intro N ω
    simpa only [mul_one] using (l2ActionBound_opNorm (L N ω)).mul (l2ActionBound_unitary (U N ω) (hU N ω))
  have hh := P.spectralSchur_transpose_stochasticallyDominated_random_bounds D V x ρ 0
    (fun r=>‖P.K r‖) (fun N ω=>‖D N ω‖) (fun N ω=>‖L N ω‖) E σ R m
    (fun _ _=>norm_nonneg _) (fun _=>norm_nonneg _) (fun _ _=>norm_nonneg _)
    (S.schurBackground_stochasticallyDominated W)
    (S.schurLift_stochasticallyDominated W)
    hσ hR hm (fun r=>l2ActionBound_opNorm _) hρ w hw hδ hwrecip (fun _=>Set.univ)
    (fun s hs=>Eventually.of_forall fun N=>by simp)
    (Eventually.of_forall fun N ω _=>l2ActionBound_opNorm _)
    (Eventually.of_forall fun N ω _=>hboundV N ω) hKreal
    (Eventually.of_forall fun N ω _=>hVreal N ω)
  apply hh.mono _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [eventually_ge_atTop 1,hw] with N hN hwN
  intro ω
  have hwi := (microscopic_parameter_count_geometry N hN E σ R m hσ hR hm (w N) hwN.1 hwN.2).2.1
  rw [Pencil.physicalResolvent,S.spectral_inverse_in_basis hp
    (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω) (x N ω) (U N ω) (hU N ω) (hUU N ω) (hH N ω)
    (spectralParameter N E σ (w N)) hwi]
  exact le_rfl

end WignerInput
end PolynomialWigner
