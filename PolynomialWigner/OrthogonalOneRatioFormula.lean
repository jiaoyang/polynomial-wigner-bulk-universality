import PolynomialWigner.OrthogonalCoefficientSelection
import PolynomialWigner.OrthogonalSectorialDetermination
import PolynomialWigner.CMS.ConstantSignBranch
import PolynomialWigner.MeanIntensityFromResolvent

/-! The actual orthogonal one-ratio formula and its mean-resolvent consequence. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators
namespace PolynomialWigner
open CMS

private theorem branchSigns_one_const (η : CMS.Sign) :
    OrthogonalCMS.branchSigns (fun _ : Fin 1=>η) (fun _ : Fin 1=>η)=fun _=>η := by
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp only [OrthogonalCMS.branchSigns,Fin.append_left]
  · refine Fin.addCases (fun j=>?_) (fun j=>?_) j <;>
      simp only [OrthogonalCMS.branchSigns,Fin.append_left,Fin.append_right]

/-- In the one-numerator case the true sectorial expansion has exactly one term. -/
theorem orthogonalSectorialCoefficients_one
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (η : CMS.Sign) (σ : Fin (1+(1+1))→CMS.Sign) :
    orthogonalSectorialCoefficients ν hh ha he (fun _=>η) σ=
      if σ=(fun _=>η) then 1 else 0 := by
  classical
  by_cases hσ : σ=(fun _=>η)
  · subst σ
    rw [←branchSigns_one_const η,orthogonalSectorialCoefficients_balanced_eq ν hh ha he _ _ rfl,
      branchSigns_one_const]
    simp [CMS.twoScaleBranchConstant,CMS.generalPairLeadingConstant,CMS.couplingExponent,
      ←sq,CMS.signValue_sq]
  · rw [if_neg hσ]
    by_cases hn : orthogonalSectorialCoefficients ν hh ha he (fun _=>η) σ=0
    · exact hn
    have hden := orthogonalSectorialCoefficients_denominator_eq_of_ne_zero ν hh ha he (fun _=>η) σ hn
    have heq := OrthogonalCMS.eq_branchSigns_of_denominator_eq σ (fun _=>η) hden
    let ε : Fin 1→CMS.Sign := fun j=>σ (OrthogonalCMS.numeratorIndex j)
    have hbad : CMS.signCount ε true≠CMS.signCount (fun _ : Fin 1=>η) true := by
      intro hcount
      have hε : ε=(fun _=>η) := by
        funext j
        have hj : j=0 := Subsingleton.elim _ _
        subst j
        simp only [CMS.signCount,Finset.univ_unique,Finset.filter_singleton,
          show (default : Fin 1)=0 from Subsingleton.elim _ _] at hcount
        cases hs : ε 0 <;> cases η <;>
          simp only [hs,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
            Finset.card_empty,Finset.card_singleton,Nat.zero_ne_one,Nat.one_ne_zero] at hcount ⊢
      apply hσ
      rw [heq]
      change OrthogonalCMS.branchSigns ε (fun _=>η)=_
      rw [hε,branchSigns_one_const]
    rw [heq]
    exact orthogonalSectorialCoefficients_unbalanced_eq_zero ν hh ha he ε (fun _=>η) hbad

private theorem one_generalRayPhase (η : CMS.Sign) (z : CMS.Point (1+(1+1))) :
    CMS.generalRayPhase (OrthogonalCMS.charges 1) (fun _=>η) z=
      -CMS.signValue η*(z (OrthogonalCMS.numeratorIndex 0)-
        (z (OrthogonalCMS.firstDenominatorIndex 0)+z (OrthogonalCMS.secondDenominatorIndex 0))/2)*Complex.I := by
  simp only [CMS.generalRayPhase,OrthogonalCMS.charges,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    Fin.sum_univ_one,OrthogonalCMS.numeratorIndex,OrthogonalCMS.firstDenominatorIndex,OrthogonalCMS.secondDenominatorIndex]
  ring

theorem expectedOrthogonalRatioFunction_one_large
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (η : CMS.Sign) {z : CMS.Point (1+(1+1))}
    (hz : z∈OrthogonalCMS.sectorialChamber (fun _ : Fin 1=>η)) :
    expectedOrthogonalRatioFunction ν z=
      Complex.exp (-CMS.signValue η*(z (OrthogonalCMS.numeratorIndex 0)-
        (z (OrthogonalCMS.firstDenominatorIndex 0)+z (OrthogonalCMS.secondDenominatorIndex 0))/2)*Complex.I) := by
  rw [orthogonalSectorialCoefficients_spec ν hh ha he (fun _=>η) hz]
  simp_rw [orthogonalSectorialCoefficients_one ν hh ha he η]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,OrthogonalCMS.sectorialBranch]
  rw [CMS.RadialConstructionData.physicalBranch_const_sign zero_lt_one (OrthogonalCMS.charges 1) η
    (OrthogonalCMS.charges_physical 1)
    (CMS.RadialConstructionData.physical_common_subset zero_lt_one (OrthogonalCMS.charges 1)
      (OrthogonalCMS.charges_physical 1) (fun _=>η) hz.1),one_generalRayPhase]

/-- The actual one-orthogonal-ratio formula extends across all collisions in
its coherent denominator component. -/
theorem expectedOrthogonalRatioFunction_one
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (η : CMS.Sign) :
    EqOn (expectedOrthogonalRatioFunction ν)
      (fun z=>Complex.exp (-CMS.signValue η*(z (OrthogonalCMS.numeratorIndex 0)-
        (z (OrthogonalCMS.firstDenominatorIndex 0)+z (OrthogonalCMS.secondDenominatorIndex 0))/2)*Complex.I))
      (OrthogonalCMS.pairedHalfPlaneDomain (fun _ : Fin 1=>η)) := by
  obtain ⟨z,hz⟩ := CMS.orderedGapMixedDomain_nonempty (1+(1+1)) (OrthogonalCMS.sectorialRadius 1)
    (OrthogonalCMS.denominatorIndices 1) (OrthogonalCMS.chamberSigns (fun _ : Fin 1=>η))
  have hf : AnalyticOnNhd ℂ (expectedOrthogonalRatioFunction ν)
      (OrthogonalCMS.pairedHalfPlaneDomain (fun _ : Fin 1=>η)) :=
    fun z hz=>analyticAt_expectedOrthogonalRatioFunction ν ha he z
      (OrthogonalCMS.pairedHalfPlaneDomain_paired hz)
  have hg : AnalyticOnNhd ℂ (fun z : CMS.Point (1+(1+1))=>Complex.exp
      (-CMS.signValue η*(z (OrthogonalCMS.numeratorIndex 0)-
        (z (OrthogonalCMS.firstDenominatorIndex 0)+z (OrthogonalCMS.secondDenominatorIndex 0))/2)*Complex.I))
      (OrthogonalCMS.pairedHalfPlaneDomain (fun _ : Fin 1=>η)) := by
    intro z _
    have hproj (i : Fin (1+(1+1))) := (ContinuousLinearMap.proj (R:=ℂ) i).analyticAt z
    apply AnalyticAt.cexp
    simp only [div_eq_mul_inv]
    exact (analyticAt_const.mul ((hproj _).sub (((hproj _).add (hproj _)).mul analyticAt_const))).mul analyticAt_const
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg
    (OrthogonalCMS.pairedHalfPlaneDomain_convex (fun _ : Fin 1=>η)).isPreconnected
    (OrthogonalCMS.largeChamber_subset_pairedHalfPlaneDomain _ _ hz)
  filter_upwards [(CMS.orderedGapMixedDomain_isOpen _ _ _ _).mem_nhds hz] with w hw
  exact expectedOrthogonalRatioFunction_one_large ν hh ha he η hw

theorem orthogonal_expectedEntireCharacteristicRatio_eq_exp
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (η : CMS.Sign) (u v : ℂ) (hv : if η then 0<v.im else v.im<0) :
    (∫s,entireCharacteristicRatio s u v ∂ν)=Complex.exp (-CMS.signValue η*(u-v)*Complex.I) := by
  let z := Fin.append (fun _ : Fin 1=>u) (Fin.append (fun _ : Fin 1=>v) (fun _ : Fin 1=>v))
  have hz : z∈OrthogonalCMS.pairedHalfPlaneDomain (fun _ : Fin 1=>η) := by
    constructor <;> intro j <;>
      simpa only [z,OrthogonalCMS.firstDenominatorIndex,OrthogonalCMS.secondDenominatorIndex,
        Fin.append_left,Fin.append_right] using hv
  have h := expectedOrthogonalRatioFunction_one ν hh ha he η hz
  simp only [expectedOrthogonalRatioFunction,OrthogonalCMS.blockFunction_append,z,
    expectedOrthogonalCharacteristicRatios,orthogonalCharacteristicRatios,Fin.prod_univ_one,
    orthogonalCharacteristicRatio_diagonal,OrthogonalCMS.numeratorIndex,OrthogonalCMS.firstDenominatorIndex,
    OrthogonalCMS.secondDenominatorIndex,Fin.append_left,Fin.append_right] at h
  convert h using 1
  congr 1
  ring

theorem orthogonal_expectedCharacteristicRatio_eq_exp
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Bool) {u v : ℂ} (huv : SameOpenHalfPlane u v) (hv : if η then 0<v.im else v.im<0) :
    (∫s, anchoredCharacteristicRatio s u v ∂ν)=Complex.exp (-signValue η*(u-v)*Complex.I) := by
  rw [← orthogonal_expectedEntireCharacteristicRatio_eq_exp ν hh ha he η u v hv]
  apply integral_congr_ae
  exact Eventually.of_forall (fun s => (entireCharacteristicRatio_eq_anchored s huv).symm)

/-- The exact beta-two hierarchy has the sine normalization of the expected
Nevanlinna function, not merely the large-height limit. -/
theorem orthogonal_integral_anchoredNevanlinna_eq_sign
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Bool) {v : ℂ} (hv : if η then 0<v.im else v.im<0) :
    Integrable (fun s => anchoredNevanlinna s v) ν ∧
      (∫s, anchoredNevanlinna s v ∂ν)=signValue η*Complex.I := by
  have hv0 : v.im≠0 := by cases η <;> simp only [Bool.false_eq_true,↓reduceIte] at hv <;> linarith
  have hs := sameOpenHalfPlane_self_of_offReal hv0
  obtain ⟨hi,hd⟩ := exponentiallyWeightedRatio_numerator ν .one hh ha he (fun _ => 1)
    aestronglyMeasurable_const AnchoredExponentialBound.one hs
  simp only [one_mul,anchoredCharacteristicRatio_self,mul_one] at hi hd
  have hevent : (fun w => ∫s, anchoredCharacteristicRatio s w v ∂ν) =ᶠ[𝓝 v]
      (fun w => Complex.exp (-signValue η*(w-v)*Complex.I)) := by
    filter_upwards [sameOpenHalfPlane_nhds hs] with w hw
    exact orthogonal_expectedCharacteristicRatio_eq_exp ν hh ha he η hw hv
  have hcalc : HasDerivAt (fun w : ℂ => Complex.exp (-signValue η*(w-v)*Complex.I))
      (-signValue η*Complex.I) v := by
    convert (((hasDerivAt_id v).sub_const v).const_mul (-signValue η)).mul_const Complex.I |>.cexp using 1 <;> simp
  have hhder := hd.unique (hcalc.congr_of_eventuallyEq hevent)
  rw [integral_neg] at hhder
  refine ⟨hi.neg.congr (Eventually.of_forall (fun s => neg_neg (anchoredNevanlinna s v))),?_⟩
  linear_combination -hhder

end PolynomialWigner
