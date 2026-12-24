import PolynomialWigner.BalancedEqualHeightLimit
import PolynomialWigner.EqualHeightCoefficientSelection

/-! The final equal-height comparison fixes every balanced coefficient of the
actual expected characteristic ratio. The coefficient is independent of the law
and of the real offsets; its sign records our ordered CMS branch convention. -/
noncomputable section
open scoped Topology BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
open CMS

def balancedBranchCoefficient {q : ℕ} (ε η : Fin q → CMS.Sign) : ℂ :=
  ((∏ p ∈ oppositePairs ε,(numeratorRaySlope ε p)⁻¹) *
    (∏ p ∈ oppositePairs η,(denominatorRaySlope η p)⁻¹) *
    (∏ p ∈ crossSamePairs ε η,crossRaySlope ε η p))⁻¹

lemma exp_phase_div_equalHeightLeadingCoefficient {q : ℕ}
    (ξ ζ : Fin q → ℝ) (ε η : Fin q → CMS.Sign) :
    Complex.exp (phase ε (fun j => (ξ j:ℂ))+phase η (fun j => (ζ j:ℂ)))/
      equalHeightLeadingCoefficient ξ ζ ε η = balancedBranchCoefficient ε η := by
  unfold equalHeightLeadingCoefficient balancedBranchCoefficient
  rw [mul_assoc,mul_assoc,div_mul_eq_div_mul_one_div,div_self (Complex.exp_ne_zero _),one_mul]
  simp only [one_div,mul_assoc]

/-- The actual matched observable limit determines the balanced coefficient,
with no auxiliary asymptotic or moment assumptions beyond the hierarchy and
its exponential-square anchor bound. -/
theorem expectedEntireRatio_balanced_coefficient_eq {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin q → CMS.Sign) (c : (Fin (q+q) → CMS.Sign) → ℂ)
    (hexp : Set.EqOn (expectedEntireRatioFunction ν)
      (fun z => ∑ σ,c σ*originalBranch (n := q) (m := q) σ z)
      (OrderedMixedDomain (q+q) (ratioDenominatorIndices q) (denominatorChamberSigns η)))
    (hsupport : ∀ ε' η',η' ≠ η → c (Fin.append ε' η') = 0)
    (ε : Fin q → CMS.Sign) (hbalance : signCount ε false = signCount η true) :
    c (Fin.append ε η) = balancedBranchCoefficient ε η := by
  let ξ := canonicalNumeratorOffsets q
  let ζ := canonicalDenominatorOffsets q
  let F : ℝ → ℂ := fun R => expectedEntireRatioFunction ν (equalHeightRay ξ ζ ε η R)
  rw [← exp_phase_div_equalHeightLeadingCoefficient ξ ζ ε η]
  apply balanced_coefficient_eq_of_ray_limit ξ ζ ε η (canonical_offsets_injective q)
    (fun τ => c (Fin.append τ η)) F _ _ _ hbalance
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    have h := hexp (equalHeightRay_mem_denominatorChamber ε η hR)
    exact h.trans (sum_originalBranches_of_denominator_support η c hsupport _)
  · dsimp only [F,equalHeightRay]
    simp only [expectedEntireRatioFunction_append]
    exact tendsto_expectedEntireCharacteristicRatios_equalHeight_balanced ν hh ha he ξ ζ ε η hbalance

/-- After denominator-sign selection, the full coefficient array is universal. -/
theorem expectedEntireRatio_coefficient_eq {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin q → CMS.Sign) (c : (Fin (q+q) → CMS.Sign) → ℂ)
    (hexp : Set.EqOn (expectedEntireRatioFunction ν)
      (fun z => ∑ σ,c σ*originalBranch (n := q) (m := q) σ z)
      (OrderedMixedDomain (q+q) (ratioDenominatorIndices q) (denominatorChamberSigns η)))
    (hsupport : ∀ ε' η',η' ≠ η → c (Fin.append ε' η') = 0)
    (ε θ : Fin q → CMS.Sign) :
    c (Fin.append ε θ) =
      if θ = η ∧ signCount ε false = signCount η true then balancedBranchCoefficient ε η else 0 := by
  classical
  by_cases hθ : θ = η
  · subst θ
    by_cases hb : signCount ε false = signCount η true
    · rw [if_pos ⟨rfl,hb⟩]
      exact expectedEntireRatio_balanced_coefficient_eq ν hh ha he η c hexp hsupport ε hb
    · rw [if_neg (by simpa using hb)]
      exact expectedEntireRatio_unbalanced_coefficient_eq_zero ν hh ha he η c hexp hsupport ε hb
  · rw [hsupport ε θ hθ,if_neg (by simp [hθ])]

/-- The universal finite CMS expression selected by the hierarchy. -/
def universalRatioExpansion {q : ℕ} (η : Fin q → CMS.Sign) (z : CMS.Point (q+q)) : ℂ :=
  ∑ ε, if signCount ε false = signCount η true then
    balancedBranchCoefficient ε η * originalBranch (n := q) (m := q) (Fin.append ε η) z else 0

/-- On the ordered chamber the genuine expected ratio equals the universal
expression as soon as denominator-sign support has been established. -/
theorem expectedEntireRatioFunction_eq_universalExpansion {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin q → CMS.Sign) (c : (Fin (q+q) → CMS.Sign) → ℂ)
    (hexp : Set.EqOn (expectedEntireRatioFunction ν)
      (fun z => ∑ σ,c σ*originalBranch (n := q) (m := q) σ z)
      (OrderedMixedDomain (q+q) (ratioDenominatorIndices q) (denominatorChamberSigns η)))
    (hsupport : ∀ ε' η',η' ≠ η → c (Fin.append ε' η') = 0) :
    Set.EqOn (expectedEntireRatioFunction ν) (universalRatioExpansion η)
      (OrderedMixedDomain (q+q) (ratioDenominatorIndices q) (denominatorChamberSigns η)) := by
  classical
  intro z hz
  calc
    _ = ∑ σ,c σ*originalBranch (n := q) (m := q) σ z := hexp hz
    _ = ∑ ε,c (Fin.append ε η)*originalBranch (n := q) (m := q) (Fin.append ε η) z :=
      sum_originalBranches_of_denominator_support η c hsupport z
    _ = _ := ?_
  apply Finset.sum_congr rfl
  intro ε _
  rw [expectedEntireRatio_coefficient_eq ν hh ha he η c hexp hsupport ε η]
  simp only [true_and,ite_mul,zero_mul]

end PolynomialWigner
