import PolynomialWigner.SchurFamilyOrdinaryLaw
import PolynomialWigner.WeakOrdinaryCounting

/-! Particle counting and bounded single-entry events for every concrete
polynomial Schur family, with all local-law inputs proved. -/
noncomputable section
open scoped Topology
open MeasureTheory Filter
namespace PolynomialWigner
namespace Pencil.PolynomialSchurFamily
variable {k d : ℕ} {P : Pencil k d} (F : P.PolynomialSchurFamily)
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {p : NCPolynomial k} (hP : P.Realizes p) (D : DysonData P)
  (hHol : UpperHolomorphic D)
  (hlimit : Tendsto D.M (cocompact ℂ) (𝓝 (WignerInput.polynomialBlockTraceLimit F.backgroundPolynomial)))
  (E : ℝ) (hR : ConditionR D E)
include F hP hHol hlimit hR

theorem particleDensityBudget_stochasticallyDominated (hp : SelfAdjointPolynomial p) :
    StochasticallyDominated μ
      (fun N ω => particleDensityBudget (polynomialMatrixEigenvalues p hp
        (fun r => W.X N r ω) (fun r => W.hermitian N r ω)) E) (fun _ => 1) := by
  obtain ⟨δ,hδ,hlaw⟩ := F.weak_ordinary_entrywise_law W hP D hHol hlimit E hR
  exact hlaw.particleDensityBudget_stochasticallyDominated hδ.le p hp hP hR

theorem ordinary_single_entry_events :
    ∃a : ℝ,0 < a ∧ ∀γ : ℝ,0 < γ → γ ≤ 1 → ∀z : ℕ → ℂ,
      (∀ᶠ N : ℕ in atTop,|(z N).re-E| ≤ a ∧ (N:ℝ)^(γ-1) ≤ (z N).im ∧ (z N).im ≤ 1) →
      Nonempty (OrdinarySingleEntryEvent W P z) := by
  obtain ⟨δ,hδ,hlaw⟩ := F.weak_ordinary_entrywise_law W hP D hHol hlimit E hR
  exact hlaw.bounded_single_entry_events hδ hR

end Pencil.PolynomialSchurFamily
end PolynomialWigner
