import PolynomialWigner.LoopEquationsCharacterization
import PolynomialWigner.GaussianBulkLimit

/-! The article's absolute-error sequence characterization for genuine random
particle-generated Nevanlinna states. No finite particle-number model,
Wigner representation, local law, or quantitative hierarchy rate is assumed. -/
noncomputable section
open scoped Topology BoundedContinuousFunction
open MeasureTheory Filter
namespace PolynomialWigner

theorem weakLawConverges_of_vanishingAnchoredHierarchy_and_uniqueness
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : Beta) (X : ℕ → Ω → AnchoredCountingState) (hX : ∀N,Measurable (X N))
    (hm : ∀N q : ℕ,Integrable (fun ω => ‖(X N ω).val.2‖^q) μ)
    (h : VanishingAnchoredHierarchy μ β X)
    (ν : ProbabilityMeasure AnchoredCountingState)
    (hunique : ∀ρ : ProbabilityMeasure AnchoredCountingState,
      ExactAnchoredHierarchy (ρ : Measure AnchoredCountingState) β →
      (∃a : ℝ,0 < a ∧ Integrable
        (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) (ρ : Measure AnchoredCountingState)) →
      ρ=ν) : WeakLawConverges μ X (ν : Measure AnchoredCountingState) := by
  apply BourgadeHuang.RationalBulk.weakLawConverges_of_vanishingHierarchy_and_uniqueness
    μ (betaRational β : ℝ) X hX hm
    ((imported_vanishingHierarchy_iff μ β X).mpr h) ν
  intro ρ hh he
  exact hunique ρ ((imported_exactHierarchy_iff _ β).mp hh) he

theorem anchored_sequence_vagueLawConverges
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → AnchoredCountingState) (ν : ProbabilityMeasure AnchoredCountingState)
    (hw : WeakLawConverges μ X (ν : Measure AnchoredCountingState)) :
    VagueLawConverges μ (fun N ω => (X N ω).val.1)
      (anchoredCountingLaw ν : Measure LocalCountingMeasure) :=
  BourgadeHuang.RationalBulk.anchored_sequence_vagueLawConverges μ X ν hw

/-- The original GOE/GUE matrix reference is exactly the Gaussian-beta law
exported by the pinned dependency; this is proved by imported uniqueness. -/
theorem gaussianBulkReference_law_eq_imported_sineBeta (β : Beta) :
    (gaussianBulkReference β).law =
      BourgadeHuang.RationalBulk.sineBetaAnchoredLaw (betaRational β) (betaRational_pos β) :=
  BourgadeHuang.RationalBulk.sineBetaAnchoredLaw_unique (betaRational β) (betaRational_pos β)
    (gaussianBulkReference β).law
    ((imported_exactHierarchy_iff _ β).mpr (gaussianBulkReference β).hierarchy)
    (gaussianBulkReference β).exponentialSquare

theorem gaussianBulkReference_countingLaw_eq_imported_sineBeta (β : Beta) :
    (gaussianBulkReference β).countingLaw =
      BourgadeHuang.RationalBulk.sineBetaLaw (betaRational β) (betaRational_pos β) :=
  congrArg anchoredCountingLaw (gaussianBulkReference_law_eq_imported_sineBeta β)

/-- Compatibility with the existing matrix reference, using the imported
loop-equation characterization for both symmetry classes. -/
theorem imported_absolute_error_hierarchy_characterization
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : Beta) (X : ℕ → Ω → AnchoredCountingState) (hX : ∀ N, Measurable (X N))
    (hm : ∀ N q : ℕ, Integrable (fun ω => ‖(X N ω).val.2‖ ^ q) μ)
    (h : VanishingAnchoredHierarchy μ β X) :
    WeakLawConverges μ X ((gaussianBulkReference β).law : Measure AnchoredCountingState) ∧
      VagueLawConverges μ (fun N ω => (X N ω).val.1)
        ((gaussianBulkReference β).countingLaw : Measure LocalCountingMeasure) := by
  rw [gaussianBulkReference_law_eq_imported_sineBeta,
    gaussianBulkReference_countingLaw_eq_imported_sineBeta]
  exact imported_loop_equations_characterization μ β X hX hm h

/-- Absolute vanishing hierarchy errors characterize the actual unitary bulk
law for arbitrary random Nevanlinna counting functions. Pointwise vanishing
already suffices, hence so does the article's locally uniform assumption. -/
theorem absolute_error_unitary_characterization
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → AnchoredCountingState) (hX : ∀N,Measurable (X N))
    (hm : ∀N q : ℕ,Integrable (fun ω => ‖(X N ω).val.2‖^q) μ)
    (h : VanishingAnchoredHierarchy μ .two X) :
    WeakLawConverges μ X ((gaussianBulkReference .two).law : Measure AnchoredCountingState) ∧
      VagueLawConverges μ (fun N ω => (X N ω).val.1)
        ((gaussianBulkReference .two).countingLaw : Measure LocalCountingMeasure) :=
  imported_absolute_error_hierarchy_characterization μ .two X hX hm h

end PolynomialWigner
