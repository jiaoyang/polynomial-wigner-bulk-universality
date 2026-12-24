import PolynomialWigner.BalancedCoefficientSelection
import PolynomialWigner.LoopEquations

/-! Equality of actual expected entire ratios on an ordered real chamber
extends to every numerator and every off-real denominator in its half-plane
component. Analytic continuation therefore removes the chamber restriction
before the characteristic-ratio law determination theorem is applied. -/
noncomputable section
open scoped Topology BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
open CMS

def denominatorHalfPlaneDomain {q : ℕ} (η : Fin q → CMS.Sign) : Set (CMS.Point (q+q)) :=
  {z | ∀ j,if η j then 0 < (z (Fin.natAdd q j)).im else (z (Fin.natAdd q j)).im < 0}

lemma denominatorHalfPlaneDomain_convex {q : ℕ} (η : Fin q → CMS.Sign) :
    Convex ℝ (denominatorHalfPlaneDomain η) := by
  intro x hx y hy a b ha hb hab j
  have hxi := hx j
  have hyi := hy j
  cases hη : η j <;> simp only [hη,Bool.false_eq_true,↓reduceIte] at hxi hyi ⊢
  all_goals
    simp only [Pi.add_apply,Pi.smul_apply,Complex.add_im,Complex.smul_im,smul_eq_mul]
    rcases eq_or_lt_of_le ha with h | h
    · subst a
      have hb1 : b = 1 := by linarith
      simpa [hb1] using hyi
    · nlinarith [mul_lt_mul_of_pos_left hxi h,mul_le_mul_of_nonneg_left hyi.le hb]

lemma orderedMixedDomain_subset_denominatorHalfPlaneDomain {q : ℕ} (η : Fin q → CMS.Sign) :
    OrderedMixedDomain (q+q) (ratioDenominatorIndices q) (denominatorChamberSigns η) ⊆
      denominatorHalfPlaneDomain η := by
  intro z hz j
  have h := hz.2 _ (mem_ratioDenominatorIndices q j)
  simpa only [denominatorChamberSigns,Fin.append_right] using h

lemma denominatorHalfPlaneDomain_offReal {q : ℕ} (η : Fin q → CMS.Sign)
    {z : CMS.Point (q+q)} (hz : z ∈ denominatorHalfPlaneDomain η) (j : Fin q) :
    (z (Fin.natAdd q j)).im ≠ 0 := by
  have h := hz j
  cases hη : η j <;> simp only [hη,Bool.false_eq_true,↓reduceIte] at h
  · exact ne_of_lt h
  · exact ne_of_gt h

/-- The actual ratio functions, unlike the individual rational CMS branches,
are analytic across every collision and every numerator half-plane boundary. -/
theorem expectedEntireRatioFunction_eqOn_of_chamber_eq {q : ℕ}
    (μ ν : Measure AnchoredCountingState) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) μ)
    (hν : Integrable (fun s : AnchoredCountingState => Real.exp (b*‖s.val.2‖^2)) ν)
    (η : Fin q → CMS.Sign)
    (h : Set.EqOn (expectedEntireRatioFunction μ) (expectedEntireRatioFunction ν)
      (OrderedMixedDomain (q+q) (ratioDenominatorIndices q) (denominatorChamberSigns η))) :
    Set.EqOn (expectedEntireRatioFunction μ) (expectedEntireRatioFunction ν)
      (denominatorHalfPlaneDomain η) := by
  obtain ⟨z₀,hz₀⟩ := orderedMixedDomain_nonempty (q+q) (ratioDenominatorIndices q)
    (denominatorChamberSigns η)
  have hfμ : AnalyticOnNhd ℂ (expectedEntireRatioFunction μ) (denominatorHalfPlaneDomain η) :=
    fun z hz => analyticAt_expectedEntireRatioFunction μ ha hμ z
      (denominatorHalfPlaneDomain_offReal η hz)
  have hfν : AnalyticOnNhd ℂ (expectedEntireRatioFunction ν) (denominatorHalfPlaneDomain η) :=
    fun z hz => analyticAt_expectedEntireRatioFunction ν hb hν z
      (denominatorHalfPlaneDomain_offReal η hz)
  apply hfμ.eqOn_of_preconnected_of_eventuallyEq hfν
    (denominatorHalfPlaneDomain_convex η).isPreconnected
    (orderedMixedDomain_subset_denominatorHalfPlaneDomain η hz₀)
  exact Filter.mem_of_superset ((orderedMixedDomain_isOpen (q+q) (ratioDenominatorIndices q)
    (denominatorChamberSigns η)).mem_nhds hz₀) (fun _ hz => h hz)

/-- Agreement on one ordered real chamber for each denominator sign pattern
already determines the full anchored probability law. -/
theorem anchored_law_eq_of_ordered_ratio_expectations
    (μ ν : ProbabilityMeasure AnchoredCountingState)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) μ)
    (hν : Integrable (fun s : AnchoredCountingState => Real.exp (b*‖s.val.2‖^2)) ν)
    (h : ∀ q (η : Fin q → CMS.Sign),
      Set.EqOn (expectedEntireRatioFunction μ) (expectedEntireRatioFunction ν)
        (OrderedMixedDomain (q+q) (ratioDenominatorIndices q) (denominatorChamberSigns η))) : μ = ν := by
  apply anchored_law_eq_of_characteristic_ratio_expectations μ ν ha hb hμ hν
  intro q u v huv
  let η : Fin q → CMS.Sign := fun j => decide (0 < (v j).im)
  have hz : Fin.append u v ∈ denominatorHalfPlaneDomain η := by
    intro j
    simp only [Fin.append_right]
    by_cases hp : 0 < (v j).im
    · simpa only [η,hp,decide_true,↓reduceIte] using hp
    · have hn : (v j).im < 0 := (huv j).resolve_left (fun h => hp h.2) |>.2
      simpa only [η,hp,decide_false,↓reduceIte] using hn
  have heq := expectedEntireRatioFunction_eqOn_of_chamber_eq μ ν ha hb hμ hν η (h q η) hz
  simp only [expectedEntireRatioFunction_append,
    expectedEntireCharacteristicRatios_eq μ u v huv,
    expectedEntireCharacteristicRatios_eq ν u v huv,expectedCharacteristicRatios] at heq
  exact heq

end PolynomialWigner
