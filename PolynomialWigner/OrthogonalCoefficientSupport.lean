import PolynomialWigner.LoopEquations

/-! The coefficients of the genuine orthogonal expectation have the correct
paired denominator signs. Binary rays and true expectation bounds establish
this support without assuming asymptotics of the observable. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators
namespace PolynomialWigner
namespace OrthogonalCMS

theorem charges_eq_binary (q : ℕ) : charges q=CMS.binaryCharges q (q+q) := by
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp only [charges,CMS.binaryCharges,Fin.append_left,Fin.append_right]
  · refine Fin.addCases (fun j=>?_) (fun j=>?_) j <;> simp only [charges,CMS.binaryCharges,Fin.append_left,Fin.append_right]

def binaryDirection {q : ℕ} (η : Fin q → CMS.Sign) : CMS.Point (q+(q+q)) :=
  CMS.binaryChargeDirection q (Fin.append η η)

theorem binaryDirection_numerator_im {q : ℕ} (η : Fin q → CMS.Sign) (j : Fin q) :
    (binaryDirection η (numeratorIndex j)).im=(2:ℝ)^j.val := by
  simp [binaryDirection,numeratorIndex,CMS.binaryChargeDirection]

theorem binaryDirection_denominator_sign {q : ℕ} (η : Fin q → CMS.Sign) (j : Fin (q+q)) :
    if Fin.append η η j then 0<(binaryDirection η (Fin.natAdd q j)).im
      else (binaryDirection η (Fin.natAdd q j)).im<0 := by
  cases hs : Fin.append η η j <;>
    simp [binaryDirection,CMS.binaryChargeDirection,hs,CMS.realSign,CMS.signValue]

theorem binaryDirection_denominator_abs_im {q : ℕ} (η : Fin q → CMS.Sign) (j : Fin (q+q)) :
    |(binaryDirection η (Fin.natAdd q j)).im|=(2:ℝ)^(q+j.val+1) := by
  cases hs : Fin.append η η j <;>
    simp [binaryDirection,CMS.binaryChargeDirection,hs,CMS.realSign,CMS.signValue]

theorem binaryDirection_paired {q : ℕ} (η : Fin q → CMS.Sign) (j : Fin q) :
    SameOpenHalfPlane (binaryDirection η (secondDenominatorIndex j))
      (binaryDirection η (firstDenominatorIndex j)) := by
  have hv := binaryDirection_denominator_sign η (Fin.castAdd q j)
  have hw := binaryDirection_denominator_sign η (Fin.natAdd q j)
  simp only [Fin.append_left,Fin.append_right] at hv hw
  cases hs : η j <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hv hw
  · exact Or.inr ⟨hw,hv⟩
  · exact Or.inl ⟨hw,hv⟩

theorem binaryDirection_rate {q : ℕ} (η : Fin q → CMS.Sign) :
    (∑j, (|(binaryDirection η (numeratorIndex j)).im|-
      (|(binaryDirection η (firstDenominatorIndex j)).im|+
        |(binaryDirection η (secondDenominatorIndex j)).im|)/2))=
      CMS.binaryObservableRate q (q+q) := by
  simp only [binaryDirection_numerator_im,abs_of_pos (pow_pos (by norm_num : (0:ℝ)<2) _),
    firstDenominatorIndex,secondDenominatorIndex,binaryDirection_denominator_abs_im,
    Fin.coe_castAdd,Fin.coe_natAdd,CMS.binaryObservableRate,Fin.sum_univ_add,Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [pow_succ]
  ring

theorem binaryDirection_eventually_chamber {q : ℕ} (η : Fin q → CMS.Sign) :
    ∀ᶠr : ℝ in atTop,(fun i=>(r:ℂ)*binaryDirection η i)∈sectorialChamber η := by
  filter_upwards [CMS.ordered_scale_gaps (CMS.binaryChargeDirection_ordered (Fin.append η η))
    (sectorialRadius q),eventually_gt_atTop (0:ℝ)] with r hgap hr
  refine ⟨hgap,?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  have hsign := binaryDirection_denominator_sign η j
  simp only [chamberSigns,Fin.append_right]
  cases hs : Fin.append η η j <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hsign ⊢
  · simpa using mul_neg_of_pos_of_neg hr hsign
  · simpa using mul_pos hr hsign

end OrthogonalCMS

/-- Wrong denominator signs vanish in the actual unique sectorial expansion. -/
theorem orthogonalSectorialCoefficients_denominator_support {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin q → CMS.Sign) (σ : Fin (q+(q+q)) → CMS.Sign)
    (hwrong : ∃j : Fin (q+q),σ (Fin.natAdd q j)≠Fin.append η η j) :
    orthogonalSectorialCoefficients ν hh ha he η σ=0 := by
  let z := OrthogonalCMS.binaryDirection η
  let u := fun j=>z (OrthogonalCMS.numeratorIndex j)
  let v := fun j=>z (OrthogonalCMS.firstDenominatorIndex j)
  let w := fun j=>z (OrthogonalCMS.secondDenominatorIndex j)
  have hu j : (u j).im≠0 := by
    dsimp [u,z]
    rw [OrthogonalCMS.binaryDirection_numerator_im]
    positivity
  obtain ⟨C,_,hC⟩ := expectedOrthogonalCharacteristicRatios_homogeneous_growth ν hh ha he
    u v w hu (OrthogonalCMS.binaryDirection_paired η)
  let F := fun r : ℝ=>expectedOrthogonalRatioFunction ν (fun i=>(r:ℂ)*z i)
  have hexp : ∀ᶠr : ℝ in atTop,F r=∑τ,orthogonalSectorialCoefficients ν hh ha he η τ*
      CMS.RadialConstructionData.physicalBranch (by norm_num : 0<(1:ℝ))
        (CMS.binaryCharges q (q+q)) τ (CMS.binaryCharges_physical q (q+q))
        (fun i=>(r:ℂ)*CMS.binaryChargeDirection q (Fin.append η η) i) := by
    filter_upwards [OrthogonalCMS.binaryDirection_eventually_chamber η] with r hr
    have h := orthogonalSectorialCoefficients_spec ν hh ha he η hr
    simpa only [F,z,OrthogonalCMS.binaryDirection,OrthogonalCMS.sectorialBranch,
      OrthogonalCMS.charges_eq_binary] using h
  have hbound : ∀ᶠr : ℝ in atTop,‖F r‖≤C*Real.exp (r*CMS.binaryObservableRate q (q+q)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have h := hC r hr
    change ‖F r‖≤_ at h
    simpa only [u,v,w,z,OrthogonalCMS.binaryDirection_rate] using h
  exact CMS.physical_expansion_binary_denominator_support (Fin.append η η)
    (orthogonalSectorialCoefficients ν hh ha he η) F C hexp hbound σ hwrong

end PolynomialWigner
