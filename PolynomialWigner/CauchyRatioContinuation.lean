import PolynomialWigner.SineKernelTransforms
import PolynomialWigner.CauchyDeterminant

/-! Clearing the Cauchy poles gives genuine entire determinant numerators.
Analytic continuation then transfers a chamber determinant identity to every
numerator and to the matching numerator/denominator locus used for moments. -/
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace PolynomialWigner
open CMS

def polynomialCauchyMatrix {q : ℕ} (u v : Fin q → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fun i j => ∏ k ∈ Finset.univ.erase j, (u i-v k)

def exponentialCauchyMatrix {q : ℕ} (η : Fin q → Bool)
    (u v : Fin q → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fun i j => Complex.exp (-signValue (η j)*(u i-v j)*Complex.I)*polynomialCauchyMatrix u v i j

def polynomialCauchyRatio {q : ℕ} (η : Fin q → Bool) (u v : Fin q → ℂ) : ℂ :=
  Matrix.det (exponentialCauchyMatrix η u v) / Matrix.det (polynomialCauchyMatrix u v)

lemma polynomialCauchyMatrix_eq_scaling {q : ℕ} (u v : Fin q → ℂ)
    (huv : ∀i j,u i≠v j) :
    polynomialCauchyMatrix u v = fun i j => (∏k,(u i-v k))*(u i-v j)⁻¹ := by
  simpa only [cauchyInterpolationPolynomial_eval] using cauchyInterpolation_evaluation_cross u v huv

lemma exponentialCauchyMatrix_eq_scaling {q : ℕ} (η : Fin q → Bool) (u v : Fin q → ℂ)
    (huv : ∀i j,u i≠v j) :
    exponentialCauchyMatrix η u v = fun i j =>
      (∏k,(u i-v k))*(Complex.exp (-signValue (η j)*(u i-v j)*Complex.I)/(u i-v j)) := by
  unfold exponentialCauchyMatrix
  rw [polynomialCauchyMatrix_eq_scaling u v huv]
  ext i j
  dsimp only
  rw [div_eq_mul_inv]
  ring

theorem polynomialCauchyRatio_eq_signed {q : ℕ} (η : Fin q → Bool) (u v : Fin q → ℂ)
    (huv : ∀i j,u i≠v j) : polynomialCauchyRatio η u v = signedCauchyRatio η u v := by
  unfold polynomialCauchyRatio signedCauchyRatio
  rw [exponentialCauchyMatrix_eq_scaling η u v huv,polynomialCauchyMatrix_eq_scaling u v huv]
  have hnum := Matrix.det_mul_column (fun i => ∏k,(u i-v k))
    (fun i j => Complex.exp (-signValue (η j)*(u i-v j)*Complex.I)/(u i-v j))
  have hden := Matrix.det_mul_column (fun i => ∏k,(u i-v k)) (fun i j => (u i-v j)⁻¹)
  change Matrix.det (fun i j => (∏k,(u i-v k))*
    (Complex.exp (-signValue (η j)*(u i-v j)*Complex.I)/(u i-v j))) = _ at hnum
  change Matrix.det (fun i j => (∏k,(u i-v k))*(u i-v j)⁻¹) = _ at hden
  rw [hnum,hden,mul_div_mul_left]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr
    (fun j _ => sub_ne_zero.mpr (huv i j)))

lemma polynomialCauchyMatrix_self {q : ℕ} (v : Fin q → ℂ) :
    polynomialCauchyMatrix v v = Matrix.diagonal (fun i => ∏k∈Finset.univ.erase i,(v i-v k)) := by
  simpa only [cauchyInterpolationPolynomial_eval] using cauchyInterpolation_evaluation_self v

lemma polynomialCauchyMatrix_self_det_ne_zero {q : ℕ} (v : Fin q → ℂ)
    (hv : Function.Injective v) : Matrix.det (polynomialCauchyMatrix v v) ≠ 0 := by
  rw [polynomialCauchyMatrix_self,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr
    (fun j hj => sub_ne_zero.mpr (hv.ne (Ne.symm (Finset.mem_erase.mp hj).1))))

/-- Pole clearing is nonsingular whenever both node lists are injective;
matching a numerator with a denominator causes no singularity. -/
theorem polynomialCauchyMatrix_det_ne_zero {q : ℕ} (u v : Fin q → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    Matrix.det (polynomialCauchyMatrix u v) ≠ 0 := by
  have hm (w : Fin q → ℂ) := evaluation_matrix_eq_vandermonde_mul w
    (cauchyInterpolationPolynomial v) (cauchyInterpolationPolynomial_natDegree v)
  simp only [cauchyInterpolationPolynomial_eval] at hm
  change ∀w,polynomialCauchyMatrix w v = _ at hm
  have hself := polynomialCauchyMatrix_self_det_ne_zero v hv
  rw [hm v,Matrix.det_mul] at hself
  rw [hm u,Matrix.det_mul]
  exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hu) (right_ne_zero_of_mul hself)

@[simp] theorem polynomialCauchyRatio_self {q : ℕ} (η : Fin q → Bool) (v : Fin q → ℂ)
    (hv : Function.Injective v) : polynomialCauchyRatio η v v = 1 := by
  have he : exponentialCauchyMatrix η v v = polynomialCauchyMatrix v v := by
    unfold exponentialCauchyMatrix
    rw [polynomialCauchyMatrix_self]
    ext i j
    by_cases hij : i=j
    · subst j
      simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [polynomialCauchyRatio,he,div_self (polynomialCauchyMatrix_self_det_ne_zero v hv)]

private lemma analyticAt_det_matrix {d q : ℕ} (A : Point d → Matrix (Fin q) (Fin q) ℂ)
    (z : Point d) (hA : ∀i j,AnalyticAt ℂ (fun w => A w i j) z) :
    AnalyticAt ℂ (fun w => Matrix.det (A w)) z := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_prod _ (fun j _ => hA (σ j) j))

lemma analyticAt_polynomialCauchyDeterminant {q : ℕ} (z : Point (q+q)) :
    AnalyticAt ℂ (fun w : Point (q+q) => Matrix.det (polynomialCauchyMatrix
      (fun i => w (Fin.castAdd q i)) (fun j => w (Fin.natAdd q j)))) z := by
  apply analyticAt_det_matrix
  intro i j
  exact Finset.analyticAt_prod _ (fun k _ =>
    (analyticAt_coord z (Fin.castAdd q i)).sub (analyticAt_coord z (Fin.natAdd q k)))

lemma analyticAt_exponentialCauchyDeterminant {q : ℕ} (η : Fin q → Bool) (z : Point (q+q)) :
    AnalyticAt ℂ (fun w : Point (q+q) => Matrix.det (exponentialCauchyMatrix η
      (fun i => w (Fin.castAdd q i)) (fun j => w (Fin.natAdd q j)))) z := by
  apply analyticAt_det_matrix
  intro i j
  have hd := (analyticAt_coord z (Fin.castAdd q i)).sub (analyticAt_coord z (Fin.natAdd q j))
  exact ((analyticAt_const.mul hd).mul analyticAt_const).cexp.mul
    (Finset.analyticAt_prod _ (fun k _ =>
      (analyticAt_coord z (Fin.castAdd q i)).sub (analyticAt_coord z (Fin.natAdd q k))))

lemma analyticAt_polynomialCauchyRatio {q : ℕ} (η : Fin q → Bool) (z : Point (q+q))
    (hz : Matrix.det (polynomialCauchyMatrix
      (fun i => z (Fin.castAdd q i)) (fun j => z (Fin.natAdd q j))) ≠ 0) :
    AnalyticAt ℂ (fun w : Point (q+q) => polynomialCauchyRatio η
      (fun i => w (Fin.castAdd q i)) (fun j => w (Fin.natAdd q j))) z :=
  (analyticAt_exponentialCauchyDeterminant η z).div (analyticAt_polynomialCauchyDeterminant z) hz

/-- In particular the determinant ratio is genuinely analytic at the
confluent locus where all numerator coordinates match their denominators. -/
theorem analyticAt_polynomialCauchyRatio_diagonal {q : ℕ} (η : Fin q → Bool)
    (v : Fin q → ℂ) (hv : Function.Injective v) :
    AnalyticAt ℂ (fun w : Point (q+q) => polynomialCauchyRatio η
      (fun i => w (Fin.castAdd q i)) (fun j => w (Fin.natAdd q j))) (Fin.append v v) := by
  apply analyticAt_polynomialCauchyRatio
  simpa only [Fin.append_left,Fin.append_right] using polynomialCauchyMatrix_self_det_ne_zero v hv

set_option maxHeartbeats 1000000 in
/-- Analytic continuation of a genuine determinant transform after clearing
all Cauchy poles. The resulting identity holds even at matching coordinates. -/
theorem expectedEntireRatio_cleared_of_chamber_determinant {q : ℕ}
    (ν : Measure AnchoredCountingState) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin q → Bool)
    (hchamber : ∀u v,Fin.append u v ∈ OrderedMixedDomain (q+q) (ratioDenominatorIndices q)
      (denominatorChamberSigns η) →
      expectedEntireCharacteristicRatios ν u v = polynomialCauchyRatio η u v)
    (u v : Fin q → ℂ) (hv : ∀j,if η j then 0<(v j).im else (v j).im<0) :
    expectedEntireCharacteristicRatios ν u v * Matrix.det (polynomialCauchyMatrix u v) =
      Matrix.det (exponentialCauchyMatrix η u v) := by
  let F : Point (q+q) → ℂ := fun z => expectedEntireRatioFunction ν z *
    Matrix.det (polynomialCauchyMatrix (fun i => z (Fin.castAdd q i)) (fun j => z (Fin.natAdd q j)))
  let G : Point (q+q) → ℂ := fun z =>
    Matrix.det (exponentialCauchyMatrix η (fun i => z (Fin.castAdd q i)) (fun j => z (Fin.natAdd q j)))
  have hF : AnalyticOnNhd ℂ F (denominatorHalfPlaneDomain η) := fun z hz =>
    (analyticAt_expectedEntireRatioFunction ν ha he z
      (denominatorHalfPlaneDomain_offReal η hz)).mul (analyticAt_polynomialCauchyDeterminant z)
  have hG : AnalyticOnNhd ℂ G (denominatorHalfPlaneDomain η) := fun z _ =>
    analyticAt_exponentialCauchyDeterminant η z
  obtain ⟨z₀,hz₀⟩ := orderedMixedDomain_nonempty (q+q) (ratioDenominatorIndices q)
    (denominatorChamberSigns η)
  have heq : Set.EqOn F G (denominatorHalfPlaneDomain η) :=
    hF.eqOn_of_preconnected_of_eventuallyEq hG (denominatorHalfPlaneDomain_convex η).isPreconnected
      (orderedMixedDomain_subset_denominatorHalfPlaneDomain η hz₀) (by
        filter_upwards [(orderedMixedDomain_isOpen (q+q) (ratioDenominatorIndices q)
          (denominatorChamberSigns η)).mem_nhds hz₀] with z hz
        let u' : Fin q → ℂ := fun i => z (Fin.castAdd q i)
        let v' : Fin q → ℂ := fun j => z (Fin.natAdd q j)
        have hc := orderedMixedDomain_collisionFree hz
        have hu' : Function.Injective u' := fun i j h => Fin.castAdd_injective q q (hc h)
        have hv' : Function.Injective v' := by
          intro i j h
          have hvv := congrArg Fin.val (hc h)
          change q+i.val=q+j.val at hvv
          exact Fin.ext (Nat.add_left_cancel hvv)
        have huv' : ∀i j,u' i≠v' j := by
          intro i j h
          have hvv := congrArg Fin.val (hc h)
          change i.val=q+j.val at hvv
          have hi := i.isLt
          omega
        have hp0 : Matrix.det (polynomialCauchyMatrix u' v') ≠ 0 := by
          rw [polynomialCauchyMatrix_eq_scaling u' v' huv']
          have hh := Matrix.det_mul_column (fun i => ∏j,(u' i-v' j)) (fun i j => (u' i-v' j)⁻¹)
          change Matrix.det (fun i j => (∏l,(u' i-v' l))*(u' i-v' j)⁻¹) = _ at hh
          rw [hh]
          exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ =>
            Finset.prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (huv' i j))))
            (cauchy_determinant_ne_zero u' v' hu' hv' huv')
        have hz' : Fin.append u' v'=z := Fin.append_castAdd_natAdd
        have h := hchamber u' v' (hz' ▸ hz)
        change expectedEntireRatioFunction ν z * _ = _
        rw [← hz',expectedEntireRatioFunction_append] at *
        simpa only [G,Fin.append_left,Fin.append_right] using (eq_div_iff hp0).mp h)
  simpa only [F,G,expectedEntireRatioFunction_append,Fin.append_left,Fin.append_right] using heq (show Fin.append u v ∈ denominatorHalfPlaneDomain η by
    intro j
    simpa only [Fin.append_right] using hv j)

end PolynomialWigner
