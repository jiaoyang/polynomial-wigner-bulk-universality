import PolynomialWigner.PolynomialSchurEntryHierarchy
import PolynomialWigner.PolynomialSpectralDiameter
import PolynomialWigner.PolynomialSchurCountDecomposition

/-! The approximate hierarchy after proving microscopic entries and local counting
from the original Wigner input. Only averaged and regular trace estimates remain. -/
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
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
local notation "D" => FockSchurRealization.dysonData (S.fockSchurRealization hp)

include S in
/-- The original ordinary entry and count hypotheses are discharged internally.
The two remaining estimates are the averaged reference and regular signed traces. -/
theorem polynomialSchur_approximateHierarchy_of_averaged_and_traces
    (A : GenericDeterministicData p hp P D)
    (L : SpectralRealization W p) (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt D E b)
    (hreal : β=.one → RealCoefficients p)
    (hK0 : β=.one → ∀i j,star (P.K₀ i j)=P.K₀ i j)
    (hKcoeff : β=.one → ∀r i j,star (P.K r i j)=P.K r i j)
    (hlocal : StochasticallyDominated μ
      (fun N ω=>‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        (((P).evaluate ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)-
        (D).M ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (htrace : ∀a c (st : Bool×Bool),StochasticallyDominated μ
      (fun N ω=>‖signedTwoTrace
        (((P).evaluate ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)
        (Matrix.kronecker (regularCoordinate b.P 0 a c) (1 : Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ))
      (fun _=>1))
 :
    ApproximateHierarchy μ β (scaledParticles L E b.sigma) b.center := by
  let x := fun N ω=>polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω)
  let Diameter := freePolynomialDegree p+1
  let Count : ℕ → Ω → ℝ := fun N ω=>particleDensityBudget (x N ω) E
  let G : ℕ → Set Ω := W.inputL2Event 1
  have hG := W.inputL2Event_real_tail 1 (by norm_num)
  have hCount : StochasticallyDominated μ Count (fun _=>1) :=
    (S.polynomialSchurFamily hp).particleDensityBudget_stochasticallyDominated W (S.realizes hp) D
      (S.fockSchurRealization hp).upperHolomorphic (S.physical_limit hp) E hreg.1 hp
  have hdiam := W.canonical_spectral_diameter_on_input_event p hp E
  have hcount : ∀ᶠ N in atTop,∀ω∈G N,∀t,1/(N:ℝ)≤t →
      particleCount (x N ω) (E-t) (E+t)≤(N:ℝ)*|Count N ω| * t := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro ω _ t ht
    exact particleCount_le_densityBudget (x N ω) E t (by omega) ht
  have hmean (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v : ℕ → K) :
      StochasticallyDominated μ (fun N ω=>
        ‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
          (((P).evaluate (spectralParameter N E b.sigma (v N)) (fun r=>W.X N r ω))⁻¹)-b.U-
          microscopicResolvent (rescaledParticles (x N ω) E b.sigma) b.center (v N) • b.P‖)
        (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
    obtain ⟨R,m,hR,hm,hgeom⟩ := compact_offReal_parameter_geometry K hK hoff
    exact W.polynomialSchur_microscopic_decomposition_of_counts S hp D E b hreg A.holomorphic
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
  exact W.polynomialSchur_approximateHierarchy_of_proved_microscopic_entries S hp
    A L E b hreg hreal hK0 hKcoeff hmean htrace hreciprocal

end WignerInput
end PolynomialWigner
