import PolynomialWigner.OrthogonalCoefficientSupport
import PolynomialWigner.LoopEquations
import PolynomialWigner.OrthogonalSectorialDetermination

/-! The proved denominator support reduces orthogonal law comparison to the
paired numerator sign coefficients, without additional support assumptions. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
namespace OrthogonalCMS

theorem eq_branchSigns_of_denominator_eq {q : ℕ}
    (σ : Fin (q+(q+q)) → CMS.Sign) (η : Fin q → CMS.Sign)
    (hden : ∀j : Fin (q+q),σ (Fin.natAdd q j)=Fin.append η η j) :
    σ=branchSigns (fun j=>σ (numeratorIndex j)) η := by
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp only [branchSigns,numeratorIndex,Fin.append_left]
  · simpa only [branchSigns,Fin.append_right] using hden j

end OrthogonalCMS

theorem orthogonalSectorialCoefficients_denominator_eq_of_ne_zero {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin q → CMS.Sign) (σ : Fin (q+(q+q)) → CMS.Sign)
    (hn : orthogonalSectorialCoefficients ν hh ha he η σ≠0) :
    ∀j : Fin (q+q),σ (Fin.natAdd q j)=Fin.append η η j := by
  intro j
  by_contra hj
  exact hn (orthogonalSectorialCoefficients_denominator_support ν hh ha he η σ ⟨j,hj⟩)

/-- Equality of the paired sign coefficients determines every coefficient,
because wrong denominator signs were already excluded from the actual law. -/
theorem orthogonalSectorialCoefficients_eq_of_paired {q : ℕ}
    (μ ν : Measure AnchoredCountingState) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hhμ : ExactAnchoredHierarchy μ .one) (hhν : ExactAnchoredHierarchy ν .one)
    {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hμ : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) μ)
    (hν : Integrable (fun s : AnchoredCountingState=>Real.exp (b*‖s.val.2‖^2)) ν)
    (η : Fin q → CMS.Sign)
    (hpaired : ∀ε : Fin q → CMS.Sign,
      orthogonalSectorialCoefficients μ hhμ ha hμ η (OrthogonalCMS.branchSigns ε η)=
      orthogonalSectorialCoefficients ν hhν hb hν η (OrthogonalCMS.branchSigns ε η)) :
    orthogonalSectorialCoefficients μ hhμ ha hμ η=orthogonalSectorialCoefficients ν hhν hb hν η := by
  classical
  funext σ
  by_cases hd : ∀j : Fin (q+q),σ (Fin.natAdd q j)=Fin.append η η j
  · rw [OrthogonalCMS.eq_branchSigns_of_denominator_eq σ η hd]
    exact hpaired _
  · push_neg at hd
    rw [orthogonalSectorialCoefficients_denominator_support μ hhμ ha hμ η σ hd,
      orthogonalSectorialCoefficients_denominator_support ν hhν hb hν η σ hd]

/-- Actual paired coefficient comparisons suffice for the anchored law. -/
theorem anchored_law_eq_of_orthogonal_paired_coefficients
    (μ ν : ProbabilityMeasure AnchoredCountingState)
    (hhμ : ExactAnchoredHierarchy (μ : Measure AnchoredCountingState) .one)
    (hhν : ExactAnchoredHierarchy (ν : Measure AnchoredCountingState) .one)
    {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hμ : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) μ)
    (hν : Integrable (fun s : AnchoredCountingState=>Real.exp (b*‖s.val.2‖^2)) ν)
    (hpaired : ∀q (ε η : Fin q → CMS.Sign),
      orthogonalSectorialCoefficients μ hhμ ha hμ η (OrthogonalCMS.branchSigns ε η)=
      orthogonalSectorialCoefficients ν hhν hb hν η (OrthogonalCMS.branchSigns ε η)) : μ=ν := by
  apply anchored_law_eq_of_orthogonalSectorialCoefficients μ ν hhμ hhν ha hb hμ hν
  intro q η
  exact orthogonalSectorialCoefficients_eq_of_paired μ ν hhμ hhν ha hb hμ hν η (fun ε=>hpaired q ε η)

end PolynomialWigner
