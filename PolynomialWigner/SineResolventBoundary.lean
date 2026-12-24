import PolynomialWigner.CauchyRatioMoments
import PolynomialWigner.TensorStieltjesInversion

/-! Signed boundary limits of genuine mixed resolvent expectations. The
resulting density is the sine determinant, derived from the ratio hierarchy. -/
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory Set
namespace PolynomialWigner
open CMS

lemma signed_cauchyRatioMoment_sum {q : ℕ} (v : Point q) (hv : Function.Injective v) :
    (∑η : Fin q → Bool,(∏j,signValue (η j))*cauchyRatioMoment η v) =
      (2*Complex.I)^q * Matrix.det (fun i j => complexSinc (v i-v j)) := by
  classical
  let R : (Fin q → Bool) → Point q → ℂ := fun η u => polynomialCauchyRatio η u v
  have hR (η : Fin q → Bool) : AnalyticAt ℂ (R η) v :=
    analyticAt_polynomialCauchyRatio_numerator η v v
      (polynomialCauchyMatrix_self_det_ne_zero v hv)
  have hsum := iteratedFDerivWithin_sum_apply (𝕜 := ℂ)
    (f := fun η u => (∏j,signValue (η j))*R η u) (u := Finset.univ) (i := q)
    uniqueDiffOn_univ (Set.mem_univ v)
    (fun η _ => (analyticAt_const.mul (hR η)).contDiffAt.contDiffWithinAt)
  simp only [iteratedFDerivWithin_univ] at hsum
  have hd (η : Fin q → Bool) :
      iteratedFDeriv ℂ q (fun u => (∏j,signValue (η j))*R η u) v =
        (∏j,signValue (η j)) • iteratedFDeriv ℂ q (R η) v :=
    by simpa only [smul_eq_mul] using
      (iteratedFDeriv_const_smul_apply' (i := q) (a := ∏j,signValue (η j)) (hR η).contDiffAt)
  simp_rw [hd] at hsum
  have hval := congrArg (fun T => T (fun i => Pi.single i 1)) hsum
  simp only [ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply,
    smul_eq_mul] at hval
  change iteratedFDeriv ℂ q (fun u => ∑η : Fin q → Bool,
    (∏j,signValue (η j))*polynomialCauchyRatio η u v) v (fun i => Pi.single i 1) = _ at hval
  rw [alternating_ratio_mixed_diagonal v hv] at hval
  calc
    _ = (-1:ℂ)^q * ∑η : Fin q → Bool,(∏j,signValue (η j))*
        iteratedFDeriv ℂ q (R η) v (fun i => Pi.single i 1) := by
      simp only [cauchyRatioMoment,Finset.mul_sum,R]
      apply Finset.sum_congr rfl
      intro η _
      ring
    _ = (-1:ℂ)^q*((-2*Complex.I)^q*Matrix.det (fun i j => complexSinc (v i-v j))) := by rw [← hval]
    _ = _ := by rw [← mul_assoc,← mul_pow]; congr 2; ring

lemma signed_cauchyRatioMoment_normalized {q : ℕ} (v : Point q) (hv : Function.Injective v) :
    (∑η : Fin q → Bool,(∏j,signValue (η j))*cauchyRatioMoment η v) /
      (2*(Real.pi:ℂ)*Complex.I)^q = Matrix.det (fun i j => complexSineKernel (v i) (v j)) := by
  rw [signed_cauchyRatioMoment_sum v hv]
  have hm : (fun i j => complexSineKernel (v i) (v j)) =
      (Real.pi:ℂ)⁻¹ • (fun i j => complexSinc (v i-v j)) := by
    ext i j
    simp [complexSineKernel,div_eq_mul_inv,mul_comm]
  rw [hm,Matrix.det_smul,Fintype.card_fin]
  have hpi : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (2*Complex.I:ℂ)≠0 := by simp
  rw [show (2*(Real.pi:ℂ)*Complex.I) = (2*Complex.I)*(Real.pi:ℂ) by ring,mul_pow,inv_pow]
  field_simp
  ring

lemma signedBoundaryPoint_re {q : ℕ} (η : Fin q → Bool) (c : ℝ)
    (x : Fin q → ℝ) (j : Fin q) : (signedBoundaryPoint η c x j).re=x j := by
  cases h : η j <;> simp [signedBoundaryPoint,signValue,h]

lemma signedBoundaryPoint_injective {q : ℕ} (η : Fin q → Bool) (c : ℝ)
    (x : Fin q → ℝ) (hx : Function.Injective x) : Function.Injective (signedBoundaryPoint η c x) := by
  intro i j hij
  apply hx
  simpa only [signedBoundaryPoint_re] using congrArg Complex.re hij

lemma signedBoundaryPoint_halfPlane {q : ℕ} (η : Fin q → Bool) {c : ℝ}
    (hc : 0<c) (x : Fin q → ℝ) (j : Fin q) :
    if η j then 0<(signedBoundaryPoint η c x j).im else (signedBoundaryPoint η c x j).im<0 := by
  cases h : η j <;> simp [signedBoundaryPoint,signValue,h,hc]

lemma tendsto_signedBoundaryPoint {q : ℕ} (η : Fin q → Bool) (x : Fin q → ℝ) :
    Tendsto (fun n : ℕ => signedBoundaryPoint η ((n:ℝ)+1) x) atTop (nhds (fun j => (x j:ℂ))) := by
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).atTop_add_nonneg (fun _ => zero_le_one))
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [signedBoundaryPoint,Complex.ofReal_zero,mul_zero,zero_mul,add_zero] using
    tendsto_const_nhds.add ((tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto 0 |>.comp ht)).mul
      tendsto_const_nhds)

/-- The analytic moment continuations have precisely the sine determinant as
their alternating upper/lower boundary value at distinct real locations. -/
theorem tendsto_signed_cauchyRatioMoment {q : ℕ} (x : Fin q → ℝ)
    (hx : Function.Injective x) :
    Tendsto (fun n : ℕ => (∑η : Fin q → Bool,(∏j,signValue (η j))*
      cauchyRatioMoment η (signedBoundaryPoint η ((n:ℝ)+1) x)) /(2*(Real.pi:ℂ)*Complex.I)^q)
      atTop (nhds (Matrix.det (fun i j => complexSineKernel (x i) (x j)))) := by
  have hv : Function.Injective (fun j => (x j:ℂ)) := Complex.ofReal_injective.comp hx
  have h := (tendsto_finset_sum Finset.univ (fun η _ => (tendsto_const_nhds (x := ∏j,signValue (η j))).mul
    ((continuousAt_cauchyRatioMoment η _ hv).tendsto.comp (tendsto_signedBoundaryPoint η x)))).div_const
      ((2*(Real.pi:ℂ)*Complex.I)^q)
  simpa only [signed_cauchyRatioMoment_normalized _ hv] using h

/-- In order two, the actual hierarchy's mixed resolvent expectation has the
sine-kernel boundary density. No determinantal-law assumption occurs. -/
theorem tendsto_signed_resolvent_product_two
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (x : Fin 2 → ℝ) (hx : Function.Injective x) :
    Tendsto (fun n : ℕ => (∑η : Fin 2 → Bool,(∏j,signValue (η j))*
      (∫s,∏j,anchoredNevanlinna s (signedBoundaryPoint η ((n:ℝ)+1) x j) ∂ν)) /
        (2*(Real.pi:ℂ)*Complex.I)^2) atTop
      (nhds (Matrix.det (fun i j => complexSineKernel (x i) (x j)))) := by
  have h (η : Fin 2 → Bool) (n : ℕ) := (integral_resolvent_product_two ν hh ha he η
    (signedBoundaryPoint η ((n:ℝ)+1) x) (signedBoundaryPoint_injective η _ x hx)
    (signedBoundaryPoint_halfPlane η (by positivity) x)).2
  simp_rw [h]
  exact tendsto_signed_cauchyRatioMoment x hx

end PolynomialWigner
