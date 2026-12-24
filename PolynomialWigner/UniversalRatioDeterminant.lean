import PolynomialWigner.MaskedCauchyRatio
import PolynomialWigner.MatchedSignProducts
import PolynomialWigner.CauchyRatioContinuation

/-! Identification, at every order, of the universal CMS expansion with the
signed Cauchy determinant. The proof uses the actual balanced coefficients,
Boolean block decomposition, and the Cauchy double alternant. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory
namespace PolynomialWigner
open CMS
variable {q : ℕ}

theorem maskedCauchy_ratio_balanced (ε η : Fin q → Bool) (u v : Fin q → ℂ)
    (hb : signCount ε false=signCount η true)
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ i j, u i≠v j) :
    Matrix.det (maskedCauchyMatrix ε η u v) / Matrix.det (fun i j => (u i-v j)⁻¹) =
      crossSameProduct ε η u v / (falseTrueDifference ε u * falseTrueDifference η v) := by
  obtain ⟨p,hp⟩ := exists_balanced_signMatching ε η hb
  rw [maskedCauchy_ratio_matching ε η u v p hp,
    crossSameProduct_matching ε η u v p hp,
    falseTrueDifference_subtypes, falseTrueDifference_matching ε η v p hp]
  exact sameSignCauchy_ratio_products ε u (v ∘ p) hu (hv.comp p.injective)
    (fun i j => huv i (p j))

/-- The balanced CMS branch sum is exactly the signed Cauchy ratio, for every
finite order, including the empty product. -/
theorem universalRatioExpansion_eq_determinant (η : Fin q → Bool) (u v : Fin q → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ i j, u i≠v j) :
    universalRatioExpansion η (Fin.append u v) = signedCauchyRatio η u v := by
  classical
  rw [signedCauchyRatio_masked_expansion, Finset.sum_div]
  unfold universalRatioExpansion
  apply Finset.sum_congr rfl
  intro ε _
  by_cases hb : signCount ε false=signCount η true
  · rw [if_pos hb, originalBranch_append,
      liftedExplicitSolution_eq_formula61 ε η u v huv, mul_div_assoc,
      maskedCauchy_ratio_balanced ε η u v hb hu hv huv]
    unfold formula61
    rw [← crossSameProduct_eq]
    calc
      _ = Complex.exp (phase ε u+phase η v) *
          (balancedBranchCoefficient ε η * (delta ε u*delta η v*crossSameProduct ε η u v)) := by ring
      _ = _ := by rw [balanced_rational_factor hb]
  · rw [if_neg hb, maskedCauchyMatrix_det_zero_of_unbalanced ε η u v hb,
      mul_zero, zero_div]

/-- The actual hierarchy law has the signed determinant transform on the
ordered chamber, with no determinantal-process assumption. -/
theorem expectedEntireRatioFunction_determinant_of_chamber
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin q → Bool) (u v : Fin q → ℂ)
    (hz : Fin.append u v ∈ OrderedMixedDomain (q+q) (ratioDenominatorIndices q)
      (denominatorChamberSigns η)) :
    expectedEntireCharacteristicRatios ν u v = signedCauchyRatio η u v := by
  have hc := orderedMixedDomain_collisionFree hz
  have hu : Function.Injective u := by
    intro i j hij
    have h := hc (show Fin.append u v (Fin.castAdd q i) =
      Fin.append u v (Fin.castAdd q j) by simpa only [Fin.append_left] using hij)
    exact Fin.castAdd_injective q q h
  have hv : Function.Injective v := by
    intro i j hij
    have h := hc (show Fin.append u v (Fin.natAdd q i) =
      Fin.append u v (Fin.natAdd q j) by simpa only [Fin.append_right] using hij)
    have hvv := congrArg Fin.val h
    change q+i.val=q+j.val at hvv
    exact Fin.ext (Nat.add_left_cancel hvv)
  have huv : ∀i j,u i≠v j := by
    intro i j hij
    have h := hc (show Fin.append u v (Fin.castAdd q i) =
      Fin.append u v (Fin.natAdd q j) by simpa only [Fin.append_left,Fin.append_right] using hij)
    have hvv := congrArg Fin.val h
    change i.val=q+j.val at hvv
    have hi := i.isLt
    omega
  simpa only [expectedEntireRatioFunction_append] using
    (expectedEntireRatioFunction_universal_of_exactHierarchy_two ν hh ha he η hz).trans
      (universalRatioExpansion_eq_determinant η u v hu hv huv)

/-- The genuine expected characteristic ratios satisfy the cleared Cauchy
determinant identity everywhere in the prescribed denominator half-planes,
including all numerator/denominator collisions. -/
theorem expectedEntireRatio_cleared_determinant
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin q → Bool) (u v : Fin q → ℂ)
    (hv : ∀j,if η j then 0<(v j).im else (v j).im<0) :
    expectedEntireCharacteristicRatios ν u v * Matrix.det (polynomialCauchyMatrix u v) =
      Matrix.det (exponentialCauchyMatrix η u v) := by
  apply expectedEntireRatio_cleared_of_chamber_determinant ν ha he η _ u v hv
  intro u' v' hz
  have h := expectedEntireRatioFunction_determinant_of_chamber ν hh ha he η u' v' hz
  have hc := orderedMixedDomain_collisionFree hz
  have huv : ∀i j,u' i≠v' j := by
    intro i j hij
    have h := hc (show Fin.append u' v' (Fin.castAdd q i) =
      Fin.append u' v' (Fin.natAdd q j) by simpa only [Fin.append_left,Fin.append_right] using hij)
    have hvv := congrArg Fin.val h
    change i.val=q+j.val at hvv
    have hi := i.isLt
    omega
  exact h.trans (polynomialCauchyRatio_eq_signed η u' v' huv).symm

/-- Actual expected ratios equal the analytic, pole-cleared determinant
whenever both lists of nodes are injective. Cross collisions are allowed. -/
theorem expectedEntireRatio_polynomial_determinant
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin q → Bool) (u v : Fin q → ℂ)
    (hu : Function.Injective u) (hvi : Function.Injective v)
    (hv : ∀j,if η j then 0<(v j).im else (v j).im<0) :
    expectedEntireCharacteristicRatios ν u v = polynomialCauchyRatio η u v :=
  (eq_div_iff (polynomialCauchyMatrix_det_ne_zero u v hu hvi)).mpr
    (expectedEntireRatio_cleared_determinant ν hh ha he η u v hv)

end PolynomialWigner
