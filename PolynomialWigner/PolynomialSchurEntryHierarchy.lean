import PolynomialWigner.PolynomialSchurRegularTraces
import PolynomialWigner.PolynomialSchurCompactContractions
import PolynomialWigner.GenericUniformMicroscopicHierarchy

/-! The hierarchy with microscopic entry bounds proved from the original Wigner assumptions. -/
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
/-- Microscopic entry control is derived internally from the original Wigner input.
The remaining mean/trace/reciprocal estimates are explicit. -/
theorem polynomialSchur_approximateHierarchy_of_proved_microscopic_entries
    (A : GenericDeterministicData p hp P D)
    (L : SpectralRealization W p) (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt D E b)
    (hreal : β=.one → RealCoefficients p)
    (hK0 : β=.one → ∀i j,star (P.K₀ i j)=P.K₀ i j)
    (hKcoeff : β=.one → ∀r i j,star (P.K r i j)=P.K r i j)
    (hmean : ∀K : Set ℂ,IsCompact K → (∀w∈K,w.im≠0) →∀v : ℕ → K,
      StochasticallyDominated μ (fun N ω=>
        ‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
          (((P).evaluate (spectralParameter N E b.sigma (v N)) (fun r=>W.X N r ω))⁻¹)-b.U-
          microscopicResolvent
            (rescaledParticles (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω)
              (fun r=>W.hermitian N r ω)) E b.sigma) b.center (v N) • b.P‖)
        (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (htrace : ∀a c (st : Bool×Bool),StochasticallyDominated μ
      (fun N ω=>‖signedTwoTrace
        (((P).evaluate ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)
        (Matrix.kronecker (regularCoordinate b.P 0 a c) (1 : Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ))
      (fun _=>1))
    (hreciprocal : ∀K : Set ℂ,IsCompact K → (∀w∈K,w.im≠0) →∀v : ℕ → K,
      StochasticallyDominated μ (fun N ω=>normalizedReciprocalSum
        (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω))
        (spectralParameter N E b.sigma (v N))) (fun _=>1)) :
    ApproximateHierarchy μ β (scaledParticles L E b.sigma) b.center := by
  have hsingle (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v : ℕ → K) :=
    (S.polynomialSchurFamily hp).guarded_microscopic_entries W (S.realizes hp) D
      (S.fockSchurRealization hp).upperHolomorphic (S.physical_limit hp) E hreg.1
      b.sigma b.sigma_pos K hK hoff v
  have hdecomp (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v : ℕ → K) :=
    W.microscopic_decomposition_of_canonical p hp P L E b (fun N=>v N)
      (Eventually.of_forall fun N=>hoff _ (v N).property) (hmean K hK hoff v)
  have htrans (hβ : β=.one) (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v : ℕ → K) :=
    W.polynomialSchur_compact_real_transpose_asymptotics S hp L E b htrace
      K hK hoff v (hreciprocal K hK hoff v) hβ (hreal hβ) (hK0 hβ) (hKcoeff hβ)
  have hinter (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v z : ℕ → K) :=
    W.polynomialSchur_compact_interaction_asymptotics S hp L E b htrace
      K hK hoff v z (hreciprocal K hK hoff v) (hreciprocal K hK hoff z)
  have hest := W.microscopic_scalar_estimates_of_regular_decomposition p hp P A.realizes D L E b hreg
    hsingle hdecomp htrans hinter
  have hc₀ : Matrix.trace (varianceMap (P).K b.P*b.P)≠0 := by
    intro he
    have hh := hreg.2.1.2.2.1
    change 0<(Matrix.trace (varianceMap (P).K b.P*b.P)).re at hh
    rw [he] at hh
    exact (lt_irrefl 0) hh
  exact W.generic_approximateHierarchy_of_actual_scalar_estimates p hp P D A L E b.sigma (b.U 0 0).re
    (ne_of_gt b.sigma_pos) (Matrix.trace (varianceMap (P).K b.P*b.P)) hc₀
    hK0 hKcoeff hest

end WignerInput
end PolynomialWigner
