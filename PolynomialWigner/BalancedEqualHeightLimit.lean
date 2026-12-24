import PolynomialWigner.LoopEquations
import PolynomialWigner.EqualHeightObservableLimit
import PolynomialWigner.CMS.EqualHeightSelection

/-! The true observable limit on every balanced equal-height ray, obtained by
an actual permutation matching its upper and lower half-plane coordinates. -/
noncomputable section
open scoped Topology BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
open CMS

lemma signValue_not (b : CMS.Sign) : signValue (!b) = -signValue b := by
  cases b <;> norm_num [signValue]

lemma matched_equalHeight_phase {q : ℕ} (ξ ζ : Fin q → ℝ) (ε η : Fin q → CMS.Sign)
    (p : Equiv.Perm (Fin q)) (hp : ∀ j,η (p j) = !(ε j)) :
    -(∑ j,signValue (!(ε j))*((ξ j-ζ (p j):ℝ):ℂ)*Complex.I) =
      phase ε (fun j => (ξ j:ℂ))+phase η (fun j => (ζ j:ℂ)) := by
  have hs : (∑ j,signValue (!(ε j))*(ζ (p j):ℂ)) =
      ∑ j,signValue (η j)*(ζ j:ℂ) := by
    simp_rw [← hp]
    exact Equiv.sum_comp p (fun j => signValue (η j)*(ζ j:ℂ))
  calc
    _ = Complex.I*(∑ j,signValue (ε j)*(ξ j:ℂ))+
        Complex.I*(∑ j,signValue (!(ε j))*(ζ (p j):ℂ)) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [signValue_not,Complex.ofReal_sub]
      ring
    _ = _ := by rw [hs]; rfl

/-- Balance alone is enough for the deterministic limit; no order or
noncollision assumption is needed on the real offsets. -/
theorem tendsto_expectedEntireCharacteristicRatios_equalHeight_balanced {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (ξ ζ : Fin q → ℝ) (ε η : Fin q → CMS.Sign)
    (hbalance : signCount ε false = signCount η true) :
    Tendsto (fun R : ℝ => expectedEntireCharacteristicRatios ν
      (equalHeightNumerators ξ ε R) (equalHeightDenominators ζ η R)) atTop
      (nhds (Complex.exp (phase ε (fun j => (ξ j:ℂ))+phase η (fun j => (ζ j:ℂ))))) := by
  obtain ⟨p,hp⟩ := exists_balanced_signMatching ε η hbalance
  have hu (R : ℝ) : (fun j => signedHeightPoint (!(ε j)) (ξ j) R) =
      equalHeightNumerators ξ ε R := by
    funext j
    simp only [signedHeightPoint,equalHeightNumerators,ofReal_realSign,signValue_not]
    ring
  have hv (R : ℝ) : (fun j => signedHeightPoint (!(ε j)) (ζ (p j)) R) =
      (fun j => equalHeightDenominators ζ η R (p j)) := by
    funext j
    rw [← hp j]
    simp only [signedHeightPoint,equalHeightDenominators,ofReal_realSign]
  have h := tendsto_expectedEntireCharacteristicRatios_equalHeight_matched ν hh ha he
    (fun j => !(ε j)) ξ (fun j => ζ (p j))
  simpa only [hu,hv,expectedEntireCharacteristicRatios_permute_denominators,
    matched_equalHeight_phase ξ ζ ε η p hp] using h

end PolynomialWigner
