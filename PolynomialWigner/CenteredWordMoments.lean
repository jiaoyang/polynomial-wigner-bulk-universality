import PolynomialWigner.CenteredProducts

/-! Uniform joint centered-word moments from the original independent entry
moments, without any independence assumption between the words. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι α : Type*} [DecidableEq ι] [DecidableEq α]

theorem integrable_prod_mixedWord {n : ℕ}
    (X : ι→Ω→ℂ) (hX : ∀i,Measurable (X i)) (hi : iIndepFun X μ)
    (s : Finset α) (hm : ∀i r,r≤s.card*n→Integrable (fun ω=>‖X i ω‖^r) μ)
    (f : α→Fin n→ι) (ε : α→Fin n→Bool) :
    Integrable (fun ω=>∏a∈s,mixedWord (f a) (ε a) (fun i=>X i ω)) μ := by
  simp_rw [finset_prod_mixedWord_eq_finiteMixedWord]
  apply integrable_finiteMixedWord X hX hi
  intro i r hr
  exact hm i r (by simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using hr)

theorem norm_integral_prod_mixedWord_le {n : ℕ}
    (X : ι→Ω→ℂ) (hX : ∀i,Measurable (X i)) (hi : iIndepFun X μ)
    (s : Finset α) (B : ℝ) (hB : 0≤B)
    (hm : ∀i r,r≤s.card*n→(∫ω,‖X i ω‖^r ∂μ)≤B^r)
    (f : α→Fin n→ι) (ε : α→Fin n→Bool) :
    ‖∫ω,∏a∈s,mixedWord (f a) (ε a) (fun i=>X i ω) ∂μ‖≤B^(s.card*n) := by
  simp_rw [finset_prod_mixedWord_eq_finiteMixedWord]
  have hh := norm_integral_finiteMixedWord_le X hX hi B hB
    (fun i r hr=>hm i r (by simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using hr))
    (fun p : ↥s×Fin n=>f p.1.val p.2) (fun p=>ε p.1.val p.2)
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using hh

/-- Centering each word costs at most 2 per word while retaining the exact
entry normalization scale. -/
theorem norm_integral_centered_mixedWords_le {n : ℕ}
    (X : ι→Ω→ℂ) (hX : ∀i,Measurable (X i)) (hi : iIndepFun X μ)
    (s : Finset α)
    (hInt : ∀i r,r≤s.card*n→Integrable (fun ω=>‖X i ω‖^r) μ)
    (B : ℝ) (hB : 0≤B)
    (hm : ∀i r,r≤s.card*n→(∫ω,‖X i ω‖^r ∂μ)≤B^r)
    (f : α→Fin n→ι) (ε : α→Fin n→Bool) :
    ‖∫ω,centeredProduct (μ:=μ) s
      (fun a ω=>mixedWord (f a) (ε a) (fun i=>X i ω)) ω ∂μ‖≤(2*B^n)^s.card := by
  refine norm_integral_centeredProduct_le s _ ?_ (B^n) (pow_nonneg hB _) ?_
  · intro t ht
    exact integrable_prod_mixedWord X hX hi t
      (fun i r hr=>hInt i r (hr.trans (Nat.mul_le_mul_right n (Finset.card_le_card ht)))) f ε
  · intro t ht
    have hh := norm_integral_prod_mixedWord_le X hX hi t B hB
      (fun i r hr=>hm i r (hr.trans (Nat.mul_le_mul_right n (Finset.card_le_card ht)))) f ε
    simpa only [pow_mul,mul_comm t.card n] using hh

theorem integrable_centered_mixedWords {n : ℕ}
    (X : ι→Ω→ℂ) (hX : ∀i,Measurable (X i)) (hi : iIndepFun X μ)
    (s : Finset α)
    (hInt : ∀i r,r≤s.card*n→Integrable (fun ω=>‖X i ω‖^r) μ)
    (f : α→Fin n→ι) (ε : α→Fin n→Bool) :
    Integrable (centeredProduct (μ:=μ) s
      (fun a ω=>mixedWord (f a) (ε a) (fun i=>X i ω))) μ := by
  apply centeredProduct_integrable
  intro t ht
  exact integrable_prod_mixedWord X hX hi t
    (fun i r hr=>hInt i r (hr.trans (Nat.mul_le_mul_right n (Finset.card_le_card ht)))) f ε

end PolynomialWigner
