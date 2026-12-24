import PolynomialWigner.CMS.EqualHeightRays
import PolynomialWigner.LoopEquations

/-! The exact polynomial growth of the dominant original CMS branch on the
equal-height rays. Its degree is the square of the sign-count imbalance. -/
noncomputable section
open scoped Topology BigOperators
open Filter
namespace PolynomialWigner.CMS

def numeratorRaySlope {q : ℕ} (ε : Fin q → Sign) (p : Fin q × Fin q) : ℂ :=
  -Complex.I*(signValue (ε p.1)-signValue (ε p.2))

def denominatorRaySlope {q : ℕ} (η : Fin q → Sign) (p : Fin q × Fin q) : ℂ :=
  Complex.I*(signValue (η p.1)-signValue (η p.2))

def crossRaySlope {q : ℕ} (ε η : Fin q → Sign) (p : Fin q × Fin q) : ℂ :=
  -Complex.I*(signValue (ε p.1)+signValue (η p.2))

theorem numeratorRaySlope_ne_zero {q : ℕ} (ε : Fin q → Sign)
    {p : Fin q × Fin q} (hp : p ∈ oppositePairs ε) : numeratorRaySlope ε p ≠ 0 := by
  have hne := (Finset.mem_filter.mp hp).2.2
  cases h1 : ε p.1 <;> cases h2 : ε p.2 <;>
    simp [h1,h2] at hne ⊢ <;> norm_num [numeratorRaySlope,signValue,h1,h2]

theorem denominatorRaySlope_ne_zero {q : ℕ} (η : Fin q → Sign)
    {p : Fin q × Fin q} (hp : p ∈ oppositePairs η) : denominatorRaySlope η p ≠ 0 := by
  have hne := (Finset.mem_filter.mp hp).2.2
  cases h1 : η p.1 <;> cases h2 : η p.2 <;>
    simp [h1,h2] at hne ⊢ <;> norm_num [denominatorRaySlope,signValue,h1,h2]

theorem crossRaySlope_ne_zero {q : ℕ} (ε η : Fin q → Sign)
    {p : Fin q × Fin q} (hp : p ∈ crossSamePairs ε η) : crossRaySlope ε η p ≠ 0 := by
  have he := (Finset.mem_filter.mp hp).2
  rw [crossRaySlope,he]
  cases η p.2 <;> simp [signValue]

theorem equalHeightNumerators_sub {q : ℕ} (ξ : Fin q → ℝ) (ε : Fin q → Sign)
    (R : ℝ) (i j : Fin q) :
    equalHeightNumerators ξ ε R i-equalHeightNumerators ξ ε R j =
      ((ξ i:ℂ)-(ξ j:ℂ))+(R:ℂ)*numeratorRaySlope ε (i,j) := by
  simp only [equalHeightNumerators,numeratorRaySlope,ofReal_realSign]
  ring

theorem equalHeightDenominators_sub {q : ℕ} (ζ : Fin q → ℝ) (η : Fin q → Sign)
    (R : ℝ) (i j : Fin q) :
    equalHeightDenominators ζ η R i-equalHeightDenominators ζ η R j =
      ((ζ i:ℂ)-(ζ j:ℂ))+(R:ℂ)*denominatorRaySlope η (i,j) := by
  simp only [equalHeightDenominators,denominatorRaySlope,ofReal_realSign]
  ring

theorem equalHeight_cross_sub {q : ℕ} (ξ ζ : Fin q → ℝ) (ε η : Fin q → Sign)
    (R : ℝ) (i j : Fin q) :
    equalHeightNumerators ξ ε R i-equalHeightDenominators ζ η R j =
      ((ξ i:ℂ)-(ζ j:ℂ))+(R:ℂ)*crossRaySlope ε η (i,j) := by
  simp only [equalHeightNumerators,equalHeightDenominators,crossRaySlope,ofReal_realSign]
  ring

def crossSameProduct {q : ℕ} (ε η : Fin q → Sign) (u v : Point q) : ℂ :=
  ∏ p ∈ crossSamePairs ε η, (u p.1-v p.2)

theorem crossSameProduct_eq {q : ℕ} (ε η : Fin q → Sign) (u v : Point q) :
    crossSameProduct ε η u v = ∏ i, ∏ j, if ε i = η j then u i-v j else 1 := by
  simp only [crossSameProduct,crossSamePairs,Finset.prod_filter,Fintype.prod_prod_type]

def equalHeightDegree {q : ℕ} (ε η : Fin q → Sign) : ℕ :=
  (crossSamePairs ε η).card-((oppositePairs ε).card+(oppositePairs η).card)

theorem equalHeightDegree_eq_square {q : ℕ} (ε η : Fin q → Sign) :
    (equalHeightDegree ε η:ℤ) = ((signCount ε false:ℤ)-(signCount η true:ℤ))^2 :=
  crossSamePairs_degree_square ε η

def equalHeightLeadingCoefficient {q : ℕ} (ξ ζ : Fin q → ℝ) (ε η : Fin q → Sign) : ℂ :=
  Complex.exp (phase ε (fun j => (ξ j:ℂ))+phase η (fun j => (ζ j:ℂ))) *
    (∏ p ∈ oppositePairs ε,(numeratorRaySlope ε p)⁻¹) *
    (∏ p ∈ oppositePairs η,(denominatorRaySlope η p)⁻¹) *
    (∏ p ∈ crossSamePairs ε η,crossRaySlope ε η p)

theorem equalHeightLeadingCoefficient_ne_zero {q : ℕ} (ξ ζ : Fin q → ℝ)
    (ε η : Fin q → Sign) : equalHeightLeadingCoefficient ξ ζ ε η ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ?_) ?_) ?_
  · exact Finset.prod_ne_zero_iff.mpr (fun p hp => inv_ne_zero (numeratorRaySlope_ne_zero ε hp))
  · exact Finset.prod_ne_zero_iff.mpr (fun p hp => inv_ne_zero (denominatorRaySlope_ne_zero η hp))
  · exact Finset.prod_ne_zero_iff.mpr (fun p hp => crossRaySlope_ne_zero ε η hp)

theorem tendsto_scaled_delta_numerator {q : ℕ} (ξ : Fin q → ℝ) (ε : Fin q → Sign) :
    Tendsto (fun R : ℝ => (R:ℂ)^(oppositePairs ε).card*delta ε (equalHeightNumerators ξ ε R))
      atTop (nhds (∏ p ∈ oppositePairs ε,(numeratorRaySlope ε p)⁻¹)) := by
  simpa only [delta,equalHeightNumerators_sub] using
    tendsto_pow_mul_affine_inv_product (oppositePairs ε)
      (fun p => (ξ p.1:ℂ)-(ξ p.2:ℂ)) (numeratorRaySlope ε)
      (fun p hp => numeratorRaySlope_ne_zero ε hp)

theorem tendsto_scaled_delta_denominator {q : ℕ} (ζ : Fin q → ℝ) (η : Fin q → Sign) :
    Tendsto (fun R : ℝ => (R:ℂ)^(oppositePairs η).card*delta η (equalHeightDenominators ζ η R))
      atTop (nhds (∏ p ∈ oppositePairs η,(denominatorRaySlope η p)⁻¹)) := by
  simpa only [delta,equalHeightDenominators_sub] using
    tendsto_pow_mul_affine_inv_product (oppositePairs η)
      (fun p => (ζ p.1:ℂ)-(ζ p.2:ℂ)) (denominatorRaySlope η)
      (fun p hp => denominatorRaySlope_ne_zero η hp)

theorem tendsto_scaled_crossSameProduct {q : ℕ} (ξ ζ : Fin q → ℝ) (ε η : Fin q → Sign) :
    Tendsto (fun R : ℝ => crossSameProduct ε η
      (equalHeightNumerators ξ ε R) (equalHeightDenominators ζ η R)/(R:ℂ)^(crossSamePairs ε η).card)
      atTop (nhds (∏ p ∈ crossSamePairs ε η,crossRaySlope ε η p)) := by
  simpa only [crossSameProduct,equalHeight_cross_sub] using
    tendsto_affine_product_div_pow (crossSamePairs ε η)
      (fun p => (ξ p.1:ℂ)-(ζ p.2:ℂ)) (crossRaySlope ε η)

theorem originalBranch_equalHeightRay_formula {q : ℕ} (ξ ζ : Fin q → ℝ)
    (ε η τ : Fin q → Sign) (hξζ : Function.Injective (Fin.append ξ ζ)) (R : ℝ) :
    originalBranch (n := q) (m := q) (Fin.append τ η) (equalHeightRay ξ ζ ε η R) =
      Complex.exp (phase τ (fun j => (ξ j:ℂ))+phase η (fun j => (ζ j:ℂ))+
        ((R*(equalHeightRate ε τ-q):ℝ):ℂ)) *
      delta τ (equalHeightNumerators ξ ε R)*delta η (equalHeightDenominators ζ η R)*
      crossSameProduct τ η (equalHeightNumerators ξ ε R) (equalHeightDenominators ζ η R) := by
  have hc := ((collisionFree_append (equalHeightNumerators ξ ε R)
    (equalHeightDenominators ζ η R)).mp (equalHeightRay_collisionFree ξ ζ ε η hξζ R)).2.2
  rw [equalHeightRay,originalBranch_append,liftedExplicitSolution_eq_formula61 τ η _ _ hc]
  unfold formula61
  rw [← crossSameProduct_eq]
  have hphase := phase_equalHeightRay ξ ζ ε η τ R
  rw [equalHeightRay,phase_append] at hphase
  rw [hphase]

/-- The dominant branch has the stated nonzero leading coefficient after
normalization by exactly the square-imbalance polynomial degree. -/
theorem tendsto_equalHeight_dominant_branch {q : ℕ} (ξ ζ : Fin q → ℝ)
    (ε η : Fin q → Sign) (hξζ : Function.Injective (Fin.append ξ ζ)) :
    Tendsto (fun R : ℝ =>
      originalBranch (n := q) (m := q) (Fin.append ε η) (equalHeightRay ξ ζ ε η R) /
        (R:ℂ)^equalHeightDegree ε η) atTop (nhds (equalHeightLeadingCoefficient ξ ζ ε η)) := by
  have h := (((tendsto_scaled_delta_numerator ξ ε).const_mul
    (Complex.exp (phase ε (fun j => (ξ j:ℂ))+phase η (fun j => (ζ j:ℂ))))).mul
      (tendsto_scaled_delta_denominator ζ η)).mul (tendsto_scaled_crossSameProduct ξ ζ ε η)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have hRc : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hcard : (crossSamePairs ε η).card =
      (oppositePairs ε).card+(oppositePairs η).card+equalHeightDegree ε η := by
    have hle := oppositePairs_add_le_crossSamePairs ε η
    dsimp [equalHeightDegree]
    omega
  have hpow : (R:ℂ)^(crossSamePairs ε η).card =
      (R:ℂ)^(oppositePairs ε).card*(R:ℂ)^(oppositePairs η).card*(R:ℂ)^equalHeightDegree ε η := by
    rw [hcard,pow_add,pow_add]
  rw [originalBranch_equalHeightRay_formula ξ ζ ε η ε hξζ R]
  simp only [equalHeightRate_self,sub_self,mul_zero,Complex.ofReal_zero,add_zero]
  rw [hpow]
  field_simp
  ring

end PolynomialWigner.CMS
