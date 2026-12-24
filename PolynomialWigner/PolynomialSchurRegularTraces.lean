import PolynomialWigner.PolynomialSchurOrdinaryLaw
import PolynomialWigner.SchurFamilyMicroscopicEntries

/-! The reference averaged law and regular signed two-resolvent estimates for
an arbitrary literal polynomial Schur linearization. -/
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace PolynomialWigner
namespace Pencil.PolynomialSchurFamily
variable {k d : ℕ} {P : Pencil k d} (F : P.PolynomialSchurFamily)
include F in
theorem polynomialSchurControl : PolynomialSchurControl P :=
  ⟨F.backgroundBound,F.liftBound,F.backgroundBound_nonneg,F.liftBound_nonneg,
    F.backgroundBound_polynomial,F.liftBound_polynomial,F.uniformSchurControl⟩
end Pencil.PolynomialSchurFamily
namespace Pencil.PolynomialSchurRealization
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
variable (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem reference_and_regular_traces (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt (S.fockSchurRealization hp).dysonData E b) :
    StochasticallyDominated μ
      (fun N ω => ‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        ((P.evaluate ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I) (fun r => W.X N r ω))⁻¹)-
        (S.fockSchurRealization hp).dysonData.M
          ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)‖)
      (fun N => (N:ℝ)^(-(1:ℝ)/6)) ∧
    ∀a c (st : Bool×Bool),StochasticallyDominated μ
      (fun N ω => ‖signedTwoTrace
        ((P.evaluate ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (fun r => W.X N r ω))⁻¹)
        (Matrix.kronecker (regularCoordinate b.P 0 a c) (1 : Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ))
      (fun _ => 1) := by
  let F := S.polynomialSchurFamily hp
  let D := (S.fockSchurRealization hp).dysonData
  let A := F.genericDeterministicData hp (S.realizes hp) D (S.fockSchurRealization hp).upperHolomorphic
  obtain ⟨M,hM,hO⟩ := F.ordinary_reference_events W (S.realizes hp) D
    (S.fockSchurRealization hp).upperHolomorphic (S.physical_limit hp) E hreg.1
  exact ⟨averaged_reference_of_ordinary_events W P D E M (fun ρ hρ => (hO ρ hρ).2),
    A.signed_regular_traces_of_ordinary_events W E b hreg M hM F.polynomialSchurControl
      (fun ρ hρ => (hO ρ hρ).1)⟩

end Pencil.PolynomialSchurRealization
end PolynomialWigner
