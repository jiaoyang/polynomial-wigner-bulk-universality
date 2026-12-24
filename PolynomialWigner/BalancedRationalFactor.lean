import PolynomialWigner.BalancedBranchSigns

/-! Orient all opposite-sign differences from false to true. The ordering
signs in the two CMS delta factors exactly cancel the balanced coefficient. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
open CMS
variable {q : ℕ}

def falseTruePairs (σ : Fin q → Bool) : Finset (Fin q × Fin q) :=
  Finset.univ.filter (fun p => σ p.1=false ∧ σ p.2=true)

def falseTrueDifference (σ : Fin q → Bool) (z : Fin q → ℂ) : ℂ :=
  ∏ p ∈ falseTruePairs σ, (z p.1-z p.2)

theorem falseTrueDifference_eq_signed_product (σ : Fin q → Bool) (z : Fin q → ℂ) :
    falseTrueDifference σ z = (-1:ℂ)^boolInversions σ *
      ∏ p ∈ oppositePairs σ, (z p.1-z p.2) := by
  classical
  have he : (∏ p ∈ oppositePairs σ,
      (if σ p.1=true then (-1:ℂ) else 1)*(z p.1-z p.2)) = falseTrueDifference σ z := by
    apply Finset.prod_bij (fun p _ => if σ p.1=false then p else p.swap)
    · intro p hp
      have hh : p.1<p.2 ∧ σ p.1≠σ p.2 := by simpa [oppositePairs] using hp
      cases h1 : σ p.1 <;> cases h2 : σ p.2 <;>
        simp_all [falseTruePairs]
    · intro p hp r hr heq
      have hp' : p.1<p.2 := (Finset.mem_filter.mp hp).2.1
      have hr' : r.1<r.2 := (Finset.mem_filter.mp hr).2.1
      split_ifs at heq with h1 h2 h2
      · exact heq
      · have hf := congrArg Prod.fst heq
        have hs := congrArg Prod.snd heq
        simp only [Prod.fst_swap, Prod.snd_swap] at hf hs
        omega
      · have hf := congrArg Prod.fst heq
        have hs := congrArg Prod.snd heq
        simp only [Prod.fst_swap, Prod.snd_swap] at hf hs
        omega
      · exact Prod.swap_injective heq
    · intro p hp
      have hf : σ p.1=false := (Finset.mem_filter.mp hp).2.1
      have ht : σ p.2=true := (Finset.mem_filter.mp hp).2.2
      have hne : p.1≠p.2 := by intro heq; rw [heq, ht] at hf; contradiction
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · exact ⟨p, by simp [oppositePairs,hlt,hf,ht], by simp [hf]⟩
      · exact ⟨p.swap, by simp [oppositePairs,hgt,hf,ht], by simp [ht]⟩
    · intro p hp
      cases h1 : σ p.1 <;> simp [h1]
  rw [Finset.prod_mul_distrib] at he
  have hs : (∏ p ∈ oppositePairs σ, if σ p.1=true then (-1:ℂ) else 1) =
      (-1:ℂ)^boolInversions σ := by simp [Finset.prod_ite, boolInversions]
  rw [hs] at he
  exact he.symm

theorem delta_eq_falseTrueDifference (σ : Fin q → Bool) (z : Fin q → ℂ) :
    delta σ z = (-1:ℂ)^boolInversions σ / falseTrueDifference σ z := by
  rw [falseTrueDifference_eq_signed_product, div_eq_mul_inv, mul_inv_rev, mul_comm]
  rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0)), mul_one]
  exact Finset.prod_inv_distrib

theorem balanced_rational_factor {ε η : Fin q → Bool}
    (hbalance : signCount ε false=signCount η true) (u v : Fin q → ℂ) :
    balancedBranchCoefficient ε η * (delta ε u * delta η v * crossSameProduct ε η u v) =
      crossSameProduct ε η u v / (falseTrueDifference ε u * falseTrueDifference η v) := by
  rw [balancedBranchCoefficient_eq_sign ε η hbalance, delta_eq_falseTrueDifference,
    delta_eq_falseTrueDifference, pow_add]
  have hs (n : ℕ) : (-1:ℂ)^n * (-1:ℂ)^n = 1 := by
    rw [← mul_pow]
    simp
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = ((-1:ℂ)^boolInversions ε*(-1:ℂ)^boolInversions ε) *
        ((-1:ℂ)^boolInversions η*(-1:ℂ)^boolInversions η) *
        (crossSameProduct ε η u v * ((falseTrueDifference η v)⁻¹*(falseTrueDifference ε u)⁻¹)) := by ring
    _ = _ := by rw [hs,hs,one_mul,one_mul]

end PolynomialWigner
