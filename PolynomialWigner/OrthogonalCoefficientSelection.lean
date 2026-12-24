import PolynomialWigner.OrthogonalTwoScaleGeometry
import PolynomialWigner.LoopEquations
import PolynomialWigner.OrthogonalCoefficientReduction

/-! The actual beta-one hierarchy determines every sectorial coefficient.
The two-scale comparisons use genuine expectation bounds and normalization,
not additional coefficient or branch-asymptotic premises. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators
namespace PolynomialWigner

 theorem orthogonalSectorialCoefficients_twoScale_separation {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (ξ : Fin (q+(q+q)) → ℝ) (ε η : Fin q → CMS.Sign) (b d : ℝ) (k : ℕ)
    (hb : 0≤b) (τ : Fin (q+(q+q)) → CMS.Sign)
    (hn : orthogonalSectorialCoefficients ν hh ha he η τ≠0)
    (ht : τ≠OrthogonalCMS.branchSigns ε η) :
    ∃e : ℝ,0<e ∧ ∀ᶠr : ℝ in atTop,
      (CMS.generalRayPhase (OrthogonalCMS.charges q) τ
        (CMS.twoScaleRay ξ (Fin.append (fun _=>b) (fun _=>d)) (OrthogonalCMS.branchSigns ε η) k r)-
       CMS.generalRayPhase (OrthogonalCMS.charges q) (OrthogonalCMS.branchSigns ε η)
        (CMS.twoScaleRay ξ (Fin.append (fun _=>b) (fun _=>d)) (OrthogonalCMS.branchSigns ε η) k r)).re≤ -e*r := by
  simpa only [OrthogonalCMS.charges_eq_binary,OrthogonalCMS.branchSigns] using
    CMS.twoScalePhase_gap ξ ε (Fin.append η η) b d k τ hb
      (orthogonalSectorialCoefficients_denominator_eq_of_ne_zero ν hh ha he η τ hn) ht

/-- Positive degree forces every unbalanced actual coefficient to vanish. -/
 theorem orthogonalSectorialCoefficients_unbalanced_eq_zero {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (ε η : Fin q → CMS.Sign) (hb : CMS.signCount ε true≠CMS.signCount η true) :
    orthogonalSectorialCoefficients ν hh ha he η (OrthogonalCMS.branchSigns ε η)=0 := by
  let ξ : Fin (q+(q+q)) → ℝ := fun i=>(i.val:ℝ)
  have hξ : StrictMono ξ := by
    intro i j hij
    dsimp [ξ]
    exact_mod_cast (show i.val < j.val from hij)
  apply CMS.RadialConstructionData.physical_coefficient_zero_of_twoScale_bounded
    (β:=1) zero_lt_one (OrthogonalCMS.charges q) (OrthogonalCMS.charges_physical q)
    ξ (fun _=>0) (OrthogonalCMS.branchSigns ε η) 0 hξ
    (orthogonalSectorialCoefficients ν hh ha he η) ?_
    (fun r=>expectedOrthogonalRatioFunction ν
      (CMS.twoScaleRay ξ (fun _=>0) (OrthogonalCMS.branchSigns ε η) 0 r)) ?_ ?_ ?_ ?_
  · intro τ hn ht
    simpa only [←OrthogonalCMS.zero_offset_eq_append] using
      orthogonalSectorialCoefficients_twoScale_separation ν hh ha he ξ ε η 0 0 0 (by rfl) τ hn ht
  · filter_upwards [OrthogonalCMS.twoScaleRay_eventually_sectorialChamber ξ (fun _=>0) ε η 0 hξ]
      with r hr
    exact orthogonalSectorialCoefficients_spec ν hh ha he η hr
  · exact Filter.Eventually.of_forall (fun r=>OrthogonalCMS.generalRayPhase_twoScale_zero_offset ξ ε η 0 r)
  · simpa only [Complex.ofReal_one] using (OrthogonalCMS.branch_degree_pos_iff ε η).mpr hb
  · obtain ⟨C,_,hC⟩ := expectedOrthogonalRatioFunction_twoScale_bounded ν hh ha he ξ ε η
    exact ⟨C,(eventually_ge_atTop (1:ℝ)).mono (fun r hr=>hC r hr)⟩

/-- Each balanced coefficient is the reciprocal of the universal nonzero
leading constant of the constructed physical branch. -/
 theorem orthogonalSectorialCoefficients_balanced_eq {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (ε η : Fin q → CMS.Sign) (hb : CMS.signCount ε true=CMS.signCount η true) :
    orthogonalSectorialCoefficients ν hh ha he η (OrthogonalCMS.branchSigns ε η)=
      (CMS.twoScaleBranchConstant 1 (OrthogonalCMS.charges q) (OrthogonalCMS.branchSigns ε η))⁻¹ := by
  let ξ : Fin (q+(q+q)) → ℝ := fun i=>(i.val:ℝ)
  have hξ : StrictMono ξ := by
    intro i j hij
    dsimp [ξ]
    exact_mod_cast (show i.val < j.val from hij)
  apply CMS.RadialConstructionData.physical_coefficient_eq_inv_of_twoScale_phase_limit
    (β:=1) zero_lt_one (OrthogonalCMS.charges q) (OrthogonalCMS.charges_physical q)
    ξ (OrthogonalCMS.balancedRayOffset q) (OrthogonalCMS.branchSigns ε η) 2 hξ
    (orthogonalSectorialCoefficients ν hh ha he η) ?_
    (fun r=>expectedOrthogonalRatioFunction ν
      (CMS.twoScaleRay ξ (OrthogonalCMS.balancedRayOffset q) (OrthogonalCMS.branchSigns ε η) 2 r)) ?_ ?_ ?_
  · intro τ hn ht
    simpa only [←OrthogonalCMS.balancedRayOffset_eq_append] using
      orthogonalSectorialCoefficients_twoScale_separation ν hh ha he ξ ε η 1 (-1) 2 zero_le_one τ hn ht
  · filter_upwards [OrthogonalCMS.twoScaleRay_eventually_sectorialChamber ξ
      (OrthogonalCMS.balancedRayOffset q) ε η 2 hξ] with r hr
    exact orthogonalSectorialCoefficients_spec ν hh ha he η hr
  · simpa only [Complex.ofReal_one] using OrthogonalCMS.branch_degree_eq_zero ε η hb
  · exact expectedOrthogonalRatioFunction_twoScale_normalized ν hh ha he ξ ε η hb

/-- A universal formula, independent of the probability law. -/
 theorem orthogonalSectorialCoefficients_paired_formula {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (ε η : Fin q → CMS.Sign) :
    orthogonalSectorialCoefficients ν hh ha he η (OrthogonalCMS.branchSigns ε η)=
      if CMS.signCount ε true=CMS.signCount η true then
        (CMS.twoScaleBranchConstant 1 (OrthogonalCMS.charges q) (OrthogonalCMS.branchSigns ε η))⁻¹ else 0 := by
  classical
  split_ifs with hb
  · exact orthogonalSectorialCoefficients_balanced_eq ν hh ha he ε η hb
  · exact orthogonalSectorialCoefficients_unbalanced_eq_zero ν hh ha he ε η hb

end PolynomialWigner
