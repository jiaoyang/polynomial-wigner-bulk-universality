import PolynomialWigner.LoopEquations
import PolynomialWigner.RatioGrowthGeometry
import PolynomialWigner.CMS.EqualHeightSelection

/-! Actual elimination of unbalanced numerator coefficients: the true ratio
expectation is uniformly bounded on equal-height rays, whereas each unbalanced
dominant CMS branch has a nonzero positive-degree polynomial asymptotic. -/
noncomputable section
open scoped Topology BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
open CMS

def denominatorChamberSigns {q : ℕ} (η : Fin q → CMS.Sign) : Fin (q+q) → CMS.Sign :=
  Fin.append (fun _ => false) η

def canonicalNumeratorOffsets (q : ℕ) (j : Fin q) : ℝ := j.val

def canonicalDenominatorOffsets (q : ℕ) (j : Fin q) : ℝ := q+j.val

lemma canonical_offsets_append (q : ℕ) :
    Fin.append (canonicalNumeratorOffsets q) (canonicalDenominatorOffsets q) =
      (fun j : Fin (q+q) => (j.val:ℝ)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun a => ?_) j
  · simp only [Fin.append_left,canonicalNumeratorOffsets,Fin.coe_castAdd]
  · simp only [Fin.append_right,canonicalDenominatorOffsets,Fin.coe_natAdd,Nat.cast_add]

lemma canonical_offsets_injective (q : ℕ) :
    Function.Injective (Fin.append (canonicalNumeratorOffsets q) (canonicalDenominatorOffsets q)) := by
  rw [canonical_offsets_append]
  intro i j h
  change (i.val:ℝ) = (j.val:ℝ) at h
  exact Fin.ext (by exact_mod_cast h)

lemma equalHeightRay_mem_denominatorChamber {q : ℕ} (ε η : Fin q → CMS.Sign)
    {R : ℝ} (hR : 0 < R) :
    equalHeightRay (canonicalNumeratorOffsets q) (canonicalDenominatorOffsets q) ε η R ∈
      OrderedMixedDomain (q+q) (ratioDenominatorIndices q) (denominatorChamberSigns η) := by
  have hre (j : Fin (q+q)) :
      (equalHeightRay (canonicalNumeratorOffsets q) (canonicalDenominatorOffsets q) ε η R j).re = j.val := by
    refine Fin.addCases (fun i => ?_) (fun a => ?_) j
    · simp only [equalHeightRay,Fin.append_left,equalHeightNumerators_re,canonicalNumeratorOffsets,Fin.coe_castAdd]
    · simp only [equalHeightRay,Fin.append_right,equalHeightDenominators_re,canonicalDenominatorOffsets,Fin.coe_natAdd,Nat.cast_add]
  constructor
  · intro i j hij
    rw [hre,hre]
    exact_mod_cast hij
  · intro k hk
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
    simp only [denominatorChamberSigns,equalHeightRay,Fin.append_right]
    cases hj : η j <;> simpa [equalHeightDenominators,realSign,signValue,hj] using hR

lemma sum_originalBranches_of_denominator_support {q : ℕ}
    (η : Fin q → CMS.Sign) (c : (Fin (q+q) → CMS.Sign) → ℂ)
    (hsupport : ∀ ε' η',η' ≠ η → c (Fin.append ε' η') = 0)
    (z : CMS.Point (q+q)) :
    (∑ σ, c σ*originalBranch (n := q) (m := q) σ z) =
      ∑ τ, c (Fin.append τ η)*originalBranch (n := q) (m := q) (Fin.append τ η) z := by
  rw [← (Fin.appendEquiv (α := CMS.Sign) q q).sum_comp
    (fun σ => c σ*originalBranch (n := q) (m := q) σ z)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro τ _
  change (∑ θ, c (Fin.append τ θ)*originalBranch (n := q) (m := q) (Fin.append τ θ) z) = _
  apply Finset.sum_eq_single η
  · intro θ _ hθη
    rw [hsupport τ θ hθη,zero_mul]
  · intro hnot
    exact (hnot (Finset.mem_univ η)).elim

/-- Once the wrong denominator signs have been removed, every unbalanced
numerator coefficient of the genuine expected ratio expansion vanishes. -/
theorem expectedEntireRatio_unbalanced_coefficient_eq_zero {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin q → CMS.Sign) (c : (Fin (q+q) → CMS.Sign) → ℂ)
    (hexp : Set.EqOn (expectedEntireRatioFunction ν)
      (fun z => ∑ σ,c σ*originalBranch (n := q) (m := q) σ z)
      (OrderedMixedDomain (q+q) (ratioDenominatorIndices q) (denominatorChamberSigns η)))
    (hsupport : ∀ ε' η',η' ≠ η → c (Fin.append ε' η') = 0)
    (ε : Fin q → CMS.Sign) (hne : signCount ε false ≠ signCount η true) :
    c (Fin.append ε η) = 0 := by
  have hq : 0 < q := by
    by_contra h
    have hzero : q = 0 := Nat.eq_zero_of_not_pos h
    subst q
    simp [signCount] at hne
  let ξ := canonicalNumeratorOffsets q
  let ζ := canonicalDenominatorOffsets q
  let F : ℝ → ℂ := fun R => expectedEntireRatioFunction ν (equalHeightRay ξ ζ ε η R)
  apply unbalanced_coefficient_eq_zero_of_bounded_ray ξ ζ ε η (canonical_offsets_injective q)
    (fun τ => c (Fin.append τ η)) F _ _ hne
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    have h := hexp (equalHeightRay_mem_denominatorChamber ε η hR)
    exact h.trans (sum_originalBranches_of_denominator_support η c hsupport _)
  · refine ⟨6*(q:ℝ)*Real.exp ((3*(q:ℝ)*(q:ℝ))^2/(4*bulkExponentialScale)),?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    have hRp : 0 < R := zero_lt_one.trans_le hR
    dsimp only [F,equalHeightRay]
    rw [expectedEntireRatioFunction_append]
    apply expectedEntireCharacteristicRatios_equal_height_bound hq ν hh ha he _ _ hR (Nat.cast_nonneg q)
    · intro j
      cases hj : ε j <;> simp [equalHeightNumerators,realSign,signValue,hj,abs_of_pos hRp]
    · intro j
      cases hj : η j <;> simp [equalHeightDenominators,realSign,signValue,hj,abs_of_pos hRp]
    · intro j
      rw [equalHeightNumerators_re,equalHeightDenominators_re]
      change |(j.val:ℝ)-((q:ℝ)+(j.val:ℝ))| ≤ q
      rw [show (j.val:ℝ)-((q:ℝ)+(j.val:ℝ)) = -(q:ℝ) by ring,abs_neg,abs_of_nonneg (Nat.cast_nonneg q)]

end PolynomialWigner
