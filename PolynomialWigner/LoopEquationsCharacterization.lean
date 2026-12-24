import PolynomialWigner.LoopEquations

/-!
# Specialization of the imported Bourgade--Huang characterization

The Wigner symmetry classes are the positive rational parameters 1 and 2.
This adapter uses the pinned library's compactness-to-convergence theorem and
proved rational-beta uniqueness. It introduces no characterization assumption
and retains the upstream Gaussian-ensemble definition of the target law.
-/
noncomputable section
open MeasureTheory
namespace PolynomialWigner

def betaRational : Beta → ℚ
  | .one => 1
  | .two => 2

theorem betaRational_pos (β : Beta) : 0 < betaRational β := by
  cases β <;> norm_num [betaRational]

theorem imported_exactHierarchy_iff (ν : Measure AnchoredCountingState) (β : Beta) :
    BourgadeHuang.RationalBulk.ExactHierarchy ν (betaRational β : ℝ) ↔
      ExactAnchoredHierarchy ν β := by
  cases β with
  | one => simpa [betaRational] using BourgadeHuang.RationalBulk.exactHierarchy_one_iff ν
  | two => simpa [betaRational] using BourgadeHuang.RationalBulk.exactHierarchy_two_iff ν

theorem imported_vanishingHierarchy_iff
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (β : Beta) (X : ℕ → Ω → AnchoredCountingState) :
    BourgadeHuang.RationalBulk.VanishingHierarchy μ (betaRational β : ℝ) X ↔
      VanishingAnchoredHierarchy μ β X := by
  cases β with
  | one => simpa [betaRational] using BourgadeHuang.RationalBulk.vanishingHierarchy_one_iff μ X
  | two => simpa [betaRational] using BourgadeHuang.RationalBulk.vanishingHierarchy_two_iff μ X

/-- The article's absolute-error characterization, with the Sine law imported
from the pinned loop-equation project. Pointwise vanishing is sufficient. -/
theorem imported_loop_equations_characterization
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : Beta) (X : ℕ → Ω → AnchoredCountingState) (hX : ∀ N, Measurable (X N))
    (hm : ∀ N q : ℕ, Integrable (fun ω => ‖(X N ω).val.2‖ ^ q) μ)
    (h : VanishingAnchoredHierarchy μ β X) :
    WeakLawConverges μ X
        (BourgadeHuang.RationalBulk.sineBetaAnchoredLaw (betaRational β) (betaRational_pos β) :
          Measure AnchoredCountingState) ∧
      VagueLawConverges μ (fun N ω => (X N ω).val.1)
        (BourgadeHuang.RationalBulk.sineBetaLaw (betaRational β) (betaRational_pos β) :
          Measure LocalCountingMeasure) := by
  have hw := BourgadeHuang.RationalBulk.weakLawConverges_of_vanishingHierarchy_and_uniqueness
    μ (betaRational β : ℝ) X hX hm ((imported_vanishingHierarchy_iff μ β X).mpr h)
    (BourgadeHuang.RationalBulk.sineBetaAnchoredLaw (betaRational β) (betaRational_pos β))
    (BourgadeHuang.RationalBulk.sineBetaAnchoredLaw_unique (betaRational β) (betaRational_pos β))
  exact ⟨hw, BourgadeHuang.RationalBulk.anchored_sequence_vagueLawConverges μ X
    (BourgadeHuang.RationalBulk.sineBetaAnchoredLaw (betaRational β) (betaRational_pos β)) hw⟩

end PolynomialWigner
