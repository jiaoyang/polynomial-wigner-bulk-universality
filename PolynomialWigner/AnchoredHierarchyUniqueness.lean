import PolynomialWigner.LoopEquationsCharacterization
import PolynomialWigner.DenominatorCoefficientSelection
import PolynomialWigner.EntireRatioChamberDetermination

/-! # Uniqueness for the actual β = 2 anchored hierarchy

The hierarchy determines its characteristic-ratio expectations: denominator
sign selection, the square-imbalance comparison, and the matched balanced ray
limit select every CMS coefficient. Analytic continuation removes chamber and
collision restrictions, and characteristic-ratio determination identifies the
entire anchored law, hence also its counting-measure marginal.
-/
noncomputable section
open scoped Topology BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
open CMS

/-- The actual hierarchy forces the explicit universal ratio formula on every
ordered real chamber. No coefficient, growth, or asymptotic input is assumed. -/
theorem expectedEntireRatioFunction_universal_of_exactHierarchy_two {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin q → CMS.Sign) :
    Set.EqOn (expectedEntireRatioFunction ν) (universalRatioExpansion η)
      (OrderedMixedDomain (q+q) (ratioDenominatorIndices q) (denominatorChamberSigns η)) := by
  obtain ⟨c,hc,_⟩ := existsUnique_expectedEntireRatio_expansion ν hh ha he (denominatorChamberSigns η)
  exact expectedEntireRatioFunction_eq_universalExpansion ν hh ha he η c hc
    (expectedEntireRatio_denominator_support ν hh ha he η c hc)

/-- Any two probability laws of actual anchored counting configurations with
the exact β = 2 hierarchy and a positive exponential-square anchor moment
coincide. -/
theorem anchored_law_eq_of_exactHierarchy_two
    (μ ν : ProbabilityMeasure AnchoredCountingState)
    (hμh : ExactAnchoredHierarchy (μ : Measure AnchoredCountingState) .two)
    (hνh : ExactAnchoredHierarchy (ν : Measure AnchoredCountingState) .two)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) μ)
    (hν : Integrable (fun s : AnchoredCountingState => Real.exp (b*‖s.val.2‖^2)) ν) : μ = ν := by
  have hμs := BourgadeHuang.RationalBulk.sineBetaAnchoredLaw_unique 2 (by norm_num) μ
    ((BourgadeHuang.RationalBulk.exactHierarchy_two_iff _).mpr hμh) ⟨a, ha, hμ⟩
  have hνs := BourgadeHuang.RationalBulk.sineBetaAnchoredLaw_unique 2 (by norm_num) ν
    ((BourgadeHuang.RationalBulk.exactHierarchy_two_iff _).mpr hνh) ⟨b, hb, hν⟩
  exact hμs.trans hνs.symm

/-- The underlying point-process law is consequently unique as well. -/
theorem counting_law_eq_of_exactHierarchy_two
    (μ ν : ProbabilityMeasure AnchoredCountingState)
    (hμh : ExactAnchoredHierarchy (μ : Measure AnchoredCountingState) .two)
    (hνh : ExactAnchoredHierarchy (ν : Measure AnchoredCountingState) .two)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) μ)
    (hν : Integrable (fun s : AnchoredCountingState => Real.exp (b*‖s.val.2‖^2)) ν) :
    anchoredCountingLaw μ = anchoredCountingLaw ν :=
  congrArg anchoredCountingLaw (anchored_law_eq_of_exactHierarchy_two μ ν hμh hνh ha hb hμ hν)

end PolynomialWigner
