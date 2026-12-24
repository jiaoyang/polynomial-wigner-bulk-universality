import PolynomialWigner.SineKernelTransforms
import PolynomialWigner.CauchyDeterminant

/-! Direct identification of the two-ratio hierarchy formula with its Cauchy
determinant. This is the first nontrivial correlation order and contains both
same-half-plane and opposite-half-plane configurations. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
open CMS

lemma sum_bool_fin_two {R : Type*} [AddCommMonoid R] (F : (Fin 2 → Bool) → R) :
    (∑ e : Fin 2 → Bool,F e) =
      F ![false,false]+F ![false,true]+F ![true,false]+F ![true,true] := by
  rw [Fintype.sum_equiv (finTwoArrowEquiv Bool)
    F (fun e => F ![e.1,e.2]) (fun e => by congr; ext i; fin_cases i <;> rfl),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp only [add_assoc,add_comm,add_left_comm]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
theorem universalRatioExpansion_two_eq_determinant (η : Fin 2 → Bool)
    (u v : Fin 2 → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀i j,u i≠v j) :
    universalRatioExpansion η (Fin.append u v) = signedCauchyRatio η u v := by
  classical
  have hu01 := hu.ne (by decide : (0:Fin 2) ≠ 1)
  have hv01 := hv.ne (by decide : (0:Fin 2) ≠ 1)
  have hC := cauchy_determinant_ne_zero u v hu hv huv
  have hden : (u 0-v 1)*(u 1-v 0)-(u 0-v 0)*(u 1-v 1) ≠ 0 := by
    rw [show (u 0-v 1)*(u 1-v 0)-(u 0-v 0)*(u 1-v 1) = -(u 0-u 1)*(v 0-v 1) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hu01)) (sub_ne_zero.mpr hv01)
  have hη : η = ![η 0,η 1] := by ext i; fin_cases i <;> rfl
  rw [hη]
  unfold universalRatioExpansion
  rw [sum_bool_fin_two]
  simp_rw [originalBranch_append,liftedExplicitSolution_eq_formula61 _ _ _ _ huv]
  cases h0 : η 0 <;> cases h1 : η 1 <;>
    simp [signCount,balancedBranchCoefficient,oppositePairs,crossSamePairs,
      numeratorRaySlope,denominatorRaySlope,crossRaySlope,
      formula61,phase,delta,signValue,Fin.sum_univ_two,Fin.prod_univ_two,
      Finset.prod_filter,Fintype.prod_prod_type,Finset.univ_fin2,
      Finset.filter_insert,Finset.filter_singleton,
      signedCauchyRatio,Matrix.det_fin_two] <;>
    field_simp [hden,hu01,hv01,huv 0 0,huv 0 1,huv 1 0,huv 1 1,
      sub_ne_zero.mpr hu01,sub_ne_zero.mpr hv01,
      sub_ne_zero.mpr (huv 0 0),sub_ne_zero.mpr (huv 0 1),
      sub_ne_zero.mpr (huv 1 0),sub_ne_zero.mpr (huv 1 1)] <;>
    simp only [← Complex.exp_add] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
/-- The actual hierarchy law has the nontrivial two-ratio determinant
transform on its ordered chamber. No determinantal-process premise is used. -/
theorem expectedEntireRatioFunction_two_determinant
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin 2 → Bool) (u v : Fin 2 → ℂ)
    (hz : Fin.append u v ∈ OrderedMixedDomain (2+2) (ratioDenominatorIndices 2)
      (denominatorChamberSigns η)) :
    expectedEntireCharacteristicRatios ν u v = signedCauchyRatio η u v := by
  have hc := orderedMixedDomain_collisionFree hz
  have hu : Function.Injective u := by
    intro i j hij
    have h := hc (show Fin.append u v (Fin.castAdd 2 i) =
      Fin.append u v (Fin.castAdd 2 j) by simpa only [Fin.append_left,Fin.append_right] using hij)
    exact Fin.castAdd_injective 2 2 h
  have hv : Function.Injective v := by
    intro i j hij
    have h := hc (show Fin.append u v (Fin.natAdd 2 i) =
      Fin.append u v (Fin.natAdd 2 j) by simpa only [Fin.append_left,Fin.append_right] using hij)
    have hvv := congrArg Fin.val h
    change 2+i.val=2+j.val at hvv
    exact Fin.ext (Nat.add_left_cancel hvv)
  have huv : ∀i j,u i≠v j := by
    intro i j hij
    have h := hc (show Fin.append u v (Fin.castAdd 2 i) =
      Fin.append u v (Fin.natAdd 2 j) by simpa only [Fin.append_left,Fin.append_right] using hij)
    have hvv := congrArg Fin.val h
    change i.val=2+j.val at hvv
    have hi := i.isLt
    omega
  exact (expectedEntireRatioFunction_universal_of_exactHierarchy_two ν hh ha he η hz).trans
    (universalRatioExpansion_two_eq_determinant η u v hu hv huv)

end PolynomialWigner
