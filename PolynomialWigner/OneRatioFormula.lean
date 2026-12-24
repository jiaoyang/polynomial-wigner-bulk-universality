import PolynomialWigner.AnchoredHierarchyUniqueness
import PolynomialWigner.LoopEquations

/-! Exact one-ratio and mean-resolvent identities selected by the actual
beta-two hierarchy. These are steps toward identifying the reference point
process and do not assume a determinantal law. -/
noncomputable section
open scoped Topology BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
open CMS

lemma universalRatioExpansion_one (η : Bool) {u v : ℂ} (huv : u≠v) :
    universalRatioExpansion (q:=1) (fun _ => η) (Fin.append (fun _ => u) (fun _ => v)) =
      Complex.exp (-signValue η*(u-v)*Complex.I) := by
  classical
  unfold universalRatioExpansion
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
    (fun ε => if signCount ε false=signCount (fun _ : Fin 1 => η) true then
      balancedBranchCoefficient ε (fun _ => η) * originalBranch (n:=1) (m:=1)
        (Fin.append ε (fun _ => η)) (Fin.append (fun _ => u) (fun _ => v)) else 0)
    (fun e => if signCount (fun _ : Fin 1 => e) false=signCount (fun _ : Fin 1 => η) true then
      balancedBranchCoefficient (fun _ => e) (fun _ => η) * originalBranch (n:=1) (m:=1)
        (Fin.append (fun _ => e) (fun _ => η)) (Fin.append (fun _ => u) (fun _ => v)) else 0)
    (fun ε => by congr 1 <;> simp [Equiv.funUnique]; funext j; exact congrArg ε (Subsingleton.elim _ _))]
  cases η <;>
    simp [signCount,balancedBranchCoefficient,oppositePairs,crossSamePairs,
      originalBranch,combinedGauge,blockFunction,mixedVandermonde,explicitSolution,
      delta,phase,signValue,Fin.sum_univ_two,Fin.prod_univ_two,Finset.prod_filter,
      Fintype.sum_bool,Finset.univ_unique,huv,sub_ne_zero.mpr huv,
      Fintype.prod_prod_type,Fin.append,Fin.addCases] <;>
    field_simp [sub_ne_zero.mpr huv] <;> congr 1 <;> ring

/-- The one-ratio formula holds for every complex numerator, by genuine
entire continuation, with the denominator in its chosen open half-plane. -/
theorem expectedEntireCharacteristicRatio_eq_exp
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Bool) (u v : ℂ) (hv : if η then 0<v.im else v.im<0) :
    (∫s, entireCharacteristicRatio s u v ∂ν)=Complex.exp (-signValue η*(u-v)*Complex.I) := by
  have hv0 : v.im≠0 := by cases η <;> simp only [Bool.false_eq_true,↓reduceIte] at hv <;> linarith
  let f : ℂ → ℂ := fun w => expectedEntireCharacteristicRatios ν (fun _ : Fin 1 => w) (fun _ => v)
  let g : ℂ → ℂ := fun w => Complex.exp (-signValue η*(w-v)*Complex.I)
  have hf : AnalyticOnNhd ℂ f Set.univ := by
    intro w _
    exact (analyticAt_expectedEntireCharacteristicRatios_joint ν ha he
      (fun _ : Fin 1 => w) (fun _ => v) (fun _ => hv0)).comp
      (f := fun w : ℂ => ((fun _ : Fin 1 => w),(fun _ : Fin 1 => v)))
      ((AnalyticAt.pi (fun _ : Fin 1 => analyticAt_id)).prod
        (show AnalyticAt ℂ (fun _ : ℂ => fun _ : Fin 1 => v) w from analyticAt_const))
  have hg : AnalyticOnNhd ℂ g Set.univ := by
    intro w _
    exact ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul analyticAt_const).cexp
  have hevent : f =ᶠ[𝓝 (v-1)] g := by
    have hmem : (v-1).re<v.re := by simp
    have hevent := (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hmem
    filter_upwards [hevent] with w hw
    have hch : Fin.append (fun _ : Fin 1 => w) (fun _ => v) ∈
        OrderedMixedDomain (1+1) (ratioDenominatorIndices 1) (denominatorChamberSigns (fun _ => η)) := by
      constructor
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [Fin.append,Fin.addCases]
      · intro j hj
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
        simpa only [denominatorChamberSigns,Fin.append_right] using hv
    have hx := expectedEntireRatioFunction_universal_of_exactHierarchy_two ν hh ha he (fun _ : Fin 1 => η) hch
    rw [universalRatioExpansion_one η (by intro h; subst w; exact lt_irrefl _ hw)] at hx
    simpa only [expectedEntireRatioFunction_append,f,g] using hx
  have hall := congrFun (hf.eq_of_eventuallyEq hg hevent) u
  simpa only [f,g,expectedEntireCharacteristicRatios,entireCharacteristicRatios,Fin.prod_univ_one] using hall

theorem expectedCharacteristicRatio_eq_exp
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Bool) {u v : ℂ} (huv : SameOpenHalfPlane u v) (hv : if η then 0<v.im else v.im<0) :
    (∫s, anchoredCharacteristicRatio s u v ∂ν)=Complex.exp (-signValue η*(u-v)*Complex.I) := by
  rw [← expectedEntireCharacteristicRatio_eq_exp ν hh ha he η u v hv]
  apply integral_congr_ae
  exact Eventually.of_forall (fun s => (entireCharacteristicRatio_eq_anchored s huv).symm)

/-- The exact beta-two hierarchy has the sine normalization of the expected
Nevanlinna function, not merely the large-height limit. -/
theorem integral_anchoredNevanlinna_eq_sign
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Bool) {v : ℂ} (hv : if η then 0<v.im else v.im<0) :
    Integrable (fun s => anchoredNevanlinna s v) ν ∧
      (∫s, anchoredNevanlinna s v ∂ν)=signValue η*Complex.I := by
  have hv0 : v.im≠0 := by cases η <;> simp only [Bool.false_eq_true,↓reduceIte] at hv <;> linarith
  have hs := sameOpenHalfPlane_self_of_offReal hv0
  obtain ⟨hi,hd⟩ := exponentiallyWeightedRatio_numerator ν .two hh ha he (fun _ => 1)
    aestronglyMeasurable_const AnchoredExponentialBound.one hs
  simp only [one_mul,anchoredCharacteristicRatio_self,mul_one] at hi hd
  have hevent : (fun w => ∫s, anchoredCharacteristicRatio s w v ∂ν) =ᶠ[𝓝 v]
      (fun w => Complex.exp (-signValue η*(w-v)*Complex.I)) := by
    filter_upwards [sameOpenHalfPlane_nhds hs] with w hw
    exact expectedCharacteristicRatio_eq_exp ν hh ha he η hw hv
  have hcalc : HasDerivAt (fun w : ℂ => Complex.exp (-signValue η*(w-v)*Complex.I))
      (-signValue η*Complex.I) v := by
    convert (((hasDerivAt_id v).sub_const v).const_mul (-signValue η)).mul_const Complex.I |>.cexp using 1 <;> simp
  have hhder := hd.unique (hcalc.congr_of_eventuallyEq hevent)
  rw [integral_neg] at hhder
  refine ⟨hi.neg.congr (Eventually.of_forall (fun s => neg_neg (anchoredNevanlinna s v))),?_⟩
  linear_combination -hhder

end PolynomialWigner
