import PolynomialWigner.PolynomialSchurAveragedHierarchy

/-! The regular-energy approximate hierarchy for every literal polynomial
Schur linearization. All local laws, counting, microscopic decomposition,
contraction estimates and expectation remainders are proved internally. -/
noncomputable section
open Filter MeasureTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}

/-- Theorem 4.11's hierarchy input for an arbitrary polynomial linearization.
The real-symmetry branch uses the real pencil coefficients specified in the
article; the unitary branch imposes no reality assumption. -/
theorem polynomialSchur_approximateHierarchy
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (L : SpectralRealization W p) (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt (S.fockSchurRealization hp).dysonData E b)
    (hreal : β=.one → RealCoefficients p)
    (hK0 : β=.one → ∀i j,star (P.K₀ i j)=P.K₀ i j)
    (hK : β=.one → ∀r i j,star (P.K r i j)=P.K r i j) :
    ApproximateHierarchy μ β (scaledParticles L E b.sigma) b.center := by
  let F := S.polynomialSchurFamily hp
  let D := (S.fockSchurRealization hp).dysonData
  let A := F.genericDeterministicData hp (S.realizes hp) D (S.fockSchurRealization hp).upperHolomorphic
  obtain ⟨hlocal,htrace⟩ := S.reference_and_regular_traces hp W E b hreg
  exact W.polynomialSchur_approximateHierarchy_of_averaged_and_traces S hp A L E b hreg
    hreal hK0 hK hlocal htrace

end WignerInput
end PolynomialWigner
