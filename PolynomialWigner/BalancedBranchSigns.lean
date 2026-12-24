import PolynomialWigner.BalancedCoefficientSelection

/-! The exact finite sign hidden in the equal-height ray slopes. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
open CMS

/-- Number of true-before-false inversions in the ordered Boolean word. -/
def boolInversions {q : ℕ} (σ : Fin q → Bool) : ℕ :=
  ((oppositePairs σ).filter (fun p => σ p.1=true)).card

theorem boolInversions_eq {q : ℕ} (σ : Fin q → Bool) :
    boolInversions σ =
      (Finset.univ.filter (fun p : Fin q × Fin q => p.1<p.2 ∧ σ p.1=true ∧ σ p.2=false)).card := by
  unfold boolInversions
  congr 1
  ext p
  cases h1 : σ p.1 <;> cases h2 : σ p.2 <;> simp [boolInversions,oppositePairs,h1,h2]

lemma prod_numeratorRaySlope {q : ℕ} (ε : Fin q → Bool) :
    (∏p∈oppositePairs ε,numeratorRaySlope ε p) =
      (2*Complex.I)^(oppositePairs ε).card * (-1:ℂ)^boolInversions ε := by
  classical
  have he (p : Fin q × Fin q) (hp : p∈oppositePairs ε) :
      numeratorRaySlope ε p = (2*Complex.I)*(if ε p.1=true then (-1:ℂ) else 1) := by
    have hne := (Finset.mem_filter.mp hp).2.2
    cases h1 : ε p.1 <;> cases h2 : ε p.2 <;>
      simp [h1,h2] at hne ⊢ <;> simp [numeratorRaySlope,signValue,h1,h2] <;> ring
  rw [Finset.prod_congr rfl he,Finset.prod_mul_distrib]
  simp [Finset.prod_ite,boolInversions]

lemma prod_denominatorRaySlope {q : ℕ} (η : Fin q → Bool) :
    (∏p∈oppositePairs η,denominatorRaySlope η p) =
      (2*Complex.I)^(oppositePairs η).card *
        (-1:ℂ)^((oppositePairs η).card+boolInversions η) := by
  have he : (fun p => denominatorRaySlope η p) = fun p => (-1:ℂ)*numeratorRaySlope η p := by
    funext p
    unfold denominatorRaySlope numeratorRaySlope
    ring
  rw [he,Finset.prod_mul_distrib,prod_numeratorRaySlope,Finset.prod_const,pow_add]
  ring

lemma true_crossSamePairs_card {q : ℕ} (ε η : Fin q → Bool) :
    ((crossSamePairs ε η).filter (fun p => ε p.1=true)).card =
      signCount ε true*signCount η true := by
  classical
  have he : (crossSamePairs ε η).filter (fun p => ε p.1=true) =
      (Finset.univ.filter (fun i => ε i=true)).product
        (Finset.univ.filter (fun j => η j=true)) := by
    ext p
    cases h1 : ε p.1 <;> cases h2 : η p.2 <;> simp [crossSamePairs,h1,h2]
  rw [he]
  exact Finset.card_product _ _

lemma prod_crossRaySlope {q : ℕ} (ε η : Fin q → Bool) :
    (∏p∈crossSamePairs ε η,crossRaySlope ε η p) =
      (2*Complex.I)^(crossSamePairs ε η).card *
        (-1:ℂ)^(signCount ε true*signCount η true) := by
  classical
  have he (p : Fin q × Fin q) (hp : p∈crossSamePairs ε η) :
      crossRaySlope ε η p = (2*Complex.I)*(if ε p.1=true then (-1:ℂ) else 1) := by
    have hsame := (Finset.mem_filter.mp hp).2
    cases h1 : ε p.1 <;> cases h2 : η p.2 <;>
      simp [h1,h2] at hsame ⊢ <;> simp [crossRaySlope,signValue,h1,h2] <;> ring
  rw [Finset.prod_congr rfl he,Finset.prod_mul_distrib]
  simp only [Finset.prod_ite,Finset.prod_const,one_pow,mul_one,true_crossSamePairs_card]

/-- The slope-defined balanced coefficient is precisely the parity of the two
stable Boolean sorting permutations. -/
theorem balancedBranchCoefficient_eq_sign {q : ℕ} (ε η : Fin q → Bool)
    (hbalance : signCount ε false=signCount η true) :
    balancedBranchCoefficient ε η = (-1:ℂ)^(boolInversions ε+boolInversions η) := by
  have hother : signCount ε true=signCount η false := by
    have hε := signCount_false_add_true ε
    have hη := signCount_false_add_true η
    omega
  have ha : (oppositePairs ε).card=signCount ε true*signCount η true := by
    rw [card_oppositePairs,hbalance,Nat.mul_comm]
  have hb : (oppositePairs η).card=signCount ε true*signCount η true := by
    rw [card_oppositePairs,← hother]
  have hc : (crossSamePairs ε η).card=
      (signCount ε true*signCount η true)+(signCount ε true*signCount η true) := by
    rw [card_crossSamePairs,hbalance,← hother]
    ac_rfl
  unfold balancedBranchCoefficient
  simp only [Finset.prod_inv_distrib]
  rw [prod_numeratorRaySlope,prod_denominatorRaySlope,prod_crossRaySlope,ha,hb,hc]
  simp only [mul_inv_rev,inv_pow,inv_neg,inv_one,pow_add]
  have hs : (2*Complex.I:ℂ)≠0 := by simp
  field_simp
  ring

end PolynomialWigner
