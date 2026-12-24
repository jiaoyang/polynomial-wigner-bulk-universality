import PolynomialWigner.LoopEquations
import PolynomialWigner.OrthogonalRatioDetermination

/-! Sectorial coefficients determine the actual anchored orthogonal law.
Analytic continuation removes the artificial gap and collision restrictions,
then the proved diagonal specialization recovers law-determining ordinary
characteristic ratios. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators
namespace PolynomialWigner
namespace OrthogonalCMS

/-- The full convex domain of each pair of coherent denominator branches. -/
def pairedHalfPlaneDomain {q : ℕ} (η : Fin q → CMS.Sign) : Set (CMS.Point (q+(q+q))) :=
  {z | ∀j,if η j then 0<(z (firstDenominatorIndex j)).im else (z (firstDenominatorIndex j)).im<0} ∩
  {z | ∀j,if η j then 0<(z (secondDenominatorIndex j)).im else (z (secondDenominatorIndex j)).im<0}

theorem pairedHalfPlaneDomain_convex {q : ℕ} (η : Fin q → CMS.Sign) :
    Convex ℝ (pairedHalfPlaneDomain η) := by
  apply Convex.inter <;> intro x hx y hy a b ha hb hab j
  all_goals
    have hxi := hx j
    have hyi := hy j
    cases hη : η j <;> simp only [hη,Bool.false_eq_true,↓reduceIte] at hxi hyi ⊢
    all_goals
      simp only [Pi.add_apply,Pi.smul_apply,Complex.add_im,Complex.smul_im,smul_eq_mul]
      rcases eq_or_lt_of_le ha with ha|ha
      · subst a
        have hb1 : b=1 := by linarith
        simpa [hb1] using hyi
      · nlinarith [mul_lt_mul_of_pos_left hxi ha,mul_le_mul_of_nonneg_left hyi.le hb]

theorem largeChamber_subset_pairedHalfPlaneDomain {q : ℕ} (R : ℝ) (η : Fin q → CMS.Sign) :
    largeChamber R η⊆pairedHalfPlaneDomain η := by
  intro z hz
  constructor <;> intro j
  · simpa only [chamberSigns,firstDenominatorIndex,Fin.append_right,Fin.append_left] using
      hz.2 _ (firstDenominatorIndex_mem q j)
  · simpa only [chamberSigns,secondDenominatorIndex,Fin.append_right] using
      hz.2 _ (secondDenominatorIndex_mem q j)

theorem pairedHalfPlaneDomain_paired {q : ℕ} {η : Fin q → CMS.Sign}
    {z : CMS.Point (q+(q+q))} (hz : z∈pairedHalfPlaneDomain η) (j : Fin q) :
    SameOpenHalfPlane (z (secondDenominatorIndex j)) (z (firstDenominatorIndex j)) := by
  have h1 := hz.1 j
  have h2 := hz.2 j
  cases hs : η j <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at h1 h2
  · exact Or.inr ⟨h2,h1⟩
  · exact Or.inl ⟨h2,h1⟩

end OrthogonalCMS

/-- The actual orthogonal expectations are analytic across collisions;
equality on a large ordered chamber extends to the entire denominator component. -/
theorem expectedOrthogonalRatioFunction_eqOn_of_largeChamber_eq {q : ℕ}
    (μ ν : Measure AnchoredCountingState) {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hμ : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) μ)
    (hν : Integrable (fun s : AnchoredCountingState=>Real.exp (b*‖s.val.2‖^2)) ν)
    (R : ℝ) (η : Fin q → CMS.Sign)
    (h : EqOn (expectedOrthogonalRatioFunction μ) (expectedOrthogonalRatioFunction ν)
      (OrthogonalCMS.largeChamber R η)) :
    EqOn (expectedOrthogonalRatioFunction μ) (expectedOrthogonalRatioFunction ν)
      (OrthogonalCMS.pairedHalfPlaneDomain η) := by
  obtain ⟨z,hz⟩ := CMS.orderedGapMixedDomain_nonempty (q+(q+q)) R
    (OrthogonalCMS.denominatorIndices q) (OrthogonalCMS.chamberSigns η)
  have hμa : AnalyticOnNhd ℂ (expectedOrthogonalRatioFunction μ) (OrthogonalCMS.pairedHalfPlaneDomain η) :=
    fun z hz=>analyticAt_expectedOrthogonalRatioFunction μ ha hμ z
      (OrthogonalCMS.pairedHalfPlaneDomain_paired hz)
  have hνa : AnalyticOnNhd ℂ (expectedOrthogonalRatioFunction ν) (OrthogonalCMS.pairedHalfPlaneDomain η) :=
    fun z hz=>analyticAt_expectedOrthogonalRatioFunction ν hb hν z
      (OrthogonalCMS.pairedHalfPlaneDomain_paired hz)
  apply hμa.eqOn_of_preconnected_of_eventuallyEq hνa
    (OrthogonalCMS.pairedHalfPlaneDomain_convex η).isPreconnected
    (OrthogonalCMS.largeChamber_subset_pairedHalfPlaneDomain R η hz)
  exact Filter.mem_of_superset ((CMS.orderedGapMixedDomain_isOpen _ _ _ _).mem_nhds hz)
    (fun _ hw=>h hw)

/-- Equality of the genuine expectations on every common large chamber
already determines the entire anchored probability law. -/
theorem anchored_law_eq_of_orthogonal_sectorial_expectations
    (μ ν : ProbabilityMeasure AnchoredCountingState)
    {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hμ : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) μ)
    (hν : Integrable (fun s : AnchoredCountingState=>Real.exp (b*‖s.val.2‖^2)) ν)
    (h : ∀q (η : Fin q → CMS.Sign),EqOn (expectedOrthogonalRatioFunction μ)
      (expectedOrthogonalRatioFunction ν) (OrthogonalCMS.sectorialChamber η)) : μ=ν := by
  apply anchored_law_eq_of_orthogonal_ratio_expectations μ ν ha hb hμ hν
  intro q u v w _ hwv
  let η : Fin q → CMS.Sign := fun j=>decide (0<(v j).im)
  have hz : Fin.append u (Fin.append v w)∈OrthogonalCMS.pairedHalfPlaneDomain η := by
    constructor <;> intro j
    · simp only [OrthogonalCMS.firstDenominatorIndex,Fin.append_right,Fin.append_left]
      by_cases hp : 0<(v j).im
      · simp only [η,hp,decide_true,↓reduceIte]
      · have hn : (v j).im<0 := (hwv j).resolve_left (fun h=>hp h.2) |>.2
        simpa only [η,hp,decide_false,↓reduceIte] using hn
    · simp only [OrthogonalCMS.secondDenominatorIndex,Fin.append_right]
      by_cases hp : 0<(v j).im
      · have hw : 0<(w j).im := (hwv j).resolve_right (fun h=>not_lt_of_ge hp.le h.2) |>.1
        simpa only [η,hp,decide_true,↓reduceIte] using hw
      · have hn : (w j).im<0 := (hwv j).resolve_left (fun h=>hp h.2) |>.1
        simpa only [η,hp,decide_false,↓reduceIte] using hn
  have he := expectedOrthogonalRatioFunction_eqOn_of_largeChamber_eq μ ν ha hb hμ hν
    (OrthogonalCMS.sectorialRadius q) η (h q η) hz
  simpa only [expectedOrthogonalRatioFunction,OrthogonalCMS.blockFunction_append] using he

/-- The precise remaining finite coefficient comparison suffices for beta-one
hierarchy uniqueness; all analytic continuation and law determination are proved. -/
theorem anchored_law_eq_of_orthogonalSectorialCoefficients
    (μ ν : ProbabilityMeasure AnchoredCountingState)
    (hhμ : ExactAnchoredHierarchy (μ : Measure AnchoredCountingState) .one)
    (hhν : ExactAnchoredHierarchy (ν : Measure AnchoredCountingState) .one)
    {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hμ : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) μ)
    (hν : Integrable (fun s : AnchoredCountingState=>Real.exp (b*‖s.val.2‖^2)) ν)
    (hc : ∀q (η : Fin q → CMS.Sign),
      orthogonalSectorialCoefficients μ hhμ ha hμ η=orthogonalSectorialCoefficients ν hhν hb hν η) : μ=ν := by
  apply anchored_law_eq_of_orthogonal_sectorial_expectations μ ν ha hb hμ hν
  intro q η
  exact (orthogonalSectorialCoefficients_eq_iff μ ν hhμ hhν ha hb hμ hν η).mp (hc q η)

end PolynomialWigner
