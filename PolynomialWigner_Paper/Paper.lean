import PolynomialWigner_Paper.Universality
import PolynomialWigner_Paper.Intensity

noncomputable section
open MeasureTheory BourgadeHuang BourgadeHuang.RationalBulk
namespace PolynomialWigner.Paper45
universe u
variable {k : ℕ}

/-- Discharge the last premise of the intermediate assembly in AlgebraicInputs. -/
theorem physicalLoops (p : NCPolynomial k) : PhysicalLoops.{u} p := by
  intro hp _ L E b hr hpos β hreal Ω _ μ _ W
  exact loopRate L.S hp W E (b:=b) ⟨hr,hpos⟩ (canonicalSpectralRealization W p hp) hreal

/-- Theorem 1.4 with the Stieltjes density in the scale and
the normalization of the limiting counting measure in the conclusion. -/
theorem bulkWithIntensity (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (hnc : Noncomposite p) :
    ∃ T : Set ℝ, T.Finite ∧ ∀ β : Beta, (β = .one → RealCoefficients p) →
      ∀ E ∉ T, ∀ y, BulkAt p hp E y →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : WignerInput k β Ω μ),
        let ν := (sineBetaLaw (betaRational β) (betaRational_pos β) : Measure LocalCountingMeasure)
        VagueLawConverges μ
          (canonicalScaledProcess (canonicalSpectralRealization W p hp) E
            (Real.pi * fockSpectralDensity p hp E)).configuration ν ∧
        ∀ a b : ℝ, a ≤ b → ∫ ξ, (ξ.measure (Set.Icc a b)).toReal ∂ν = (b-a)/Real.pi := by
  obtain ⟨T,hT,h⟩ := bulk.{u} p hp hnc
  refine ⟨T,hT,?_⟩
  intro β hreal E he y hy Ω _ μ _ W
  have hρ : fockSpectralDensity p hp E = y / Real.pi :=
    congrArg (fun t : ℝ => t / Real.pi) hy.2.limUnder_eq
  refine ⟨?_,sineIntensity (betaRational β) (betaRational_pos β)⟩
  rw [hρ,mul_div_cancel₀ _ Real.pi_ne_zero]
  exact h β hreal E he y hy Ω μ W

#print axioms physicalLoops
#print axioms bulkWithIntensity
end PolynomialWigner.Paper45
