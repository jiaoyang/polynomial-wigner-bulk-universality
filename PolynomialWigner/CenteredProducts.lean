import PolynomialWigner.FiniteMixedWord

/-! Exact centering expansion and moment bounds for overlapping random words.
No independence among the words is assumed. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : Type*} [DecidableEq α]

def centeredProduct (s : Finset α) (Y : α→Ω→ℂ) (ω : Ω) : ℂ :=
  ∏a∈s,(Y a ω-∫x,Y a x ∂μ)

 theorem centeredProduct_expansion (s : Finset α) (Y : α→Ω→ℂ) (ω : Ω) :
    centeredProduct (μ:=μ) s Y ω=
      ∑t∈s.powerset,(∏a∈t,Y a ω)*(∏a∈s\t,-∫x,Y a x ∂μ) := by
  simp only [centeredProduct,sub_eq_add_neg,Finset.prod_add]

 theorem centeredProduct_integrable (s : Finset α) (Y : α→Ω→ℂ)
    (hInt : ∀t⊆s,Integrable (fun ω=>∏a∈t,Y a ω) μ) :
    Integrable (centeredProduct (μ:=μ) s Y) μ := by
  change Integrable (fun ω=>centeredProduct (μ:=μ) s Y ω) μ
  simp_rw [centeredProduct_expansion]
  apply integrable_finset_sum
  intro t ht
  exact (hInt t (Finset.mem_powerset.mp ht)).mul_const _

 theorem integral_centeredProduct (s : Finset α) (Y : α→Ω→ℂ)
    (hInt : ∀t⊆s,Integrable (fun ω=>∏a∈t,Y a ω) μ) :
    (∫ω,centeredProduct (μ:=μ) s Y ω ∂μ)=
      ∑t∈s.powerset,(∫ω,∏a∈t,Y a ω ∂μ)*(∏a∈s\t,-∫x,Y a x ∂μ) := by
  simp_rw [centeredProduct_expansion]
  rw [integral_finset_sum]
  · simp only [integral_mul_const]
  · intro t ht
    exact (hInt t (Finset.mem_powerset.mp ht)).mul_const _

/-- Raw joint moment bounds survive centering with only a factor 2 per word. -/
theorem norm_integral_centeredProduct_le (s : Finset α) (Y : α→Ω→ℂ)
    (hInt : ∀t⊆s,Integrable (fun ω=>∏a∈t,Y a ω) μ)
    (B : ℝ) (hB : 0≤B)
    (hMom : ∀t⊆s,‖∫ω,∏a∈t,Y a ω ∂μ‖≤B^t.card) :
    ‖∫ω,centeredProduct (μ:=μ) s Y ω ∂μ‖≤(2*B)^s.card := by
  rw [integral_centeredProduct s Y hInt]
  calc
    _ ≤ ∑t∈s.powerset,‖(∫ω,∏a∈t,Y a ω ∂μ)*(∏a∈s\t,-∫x,Y a x ∂μ)‖ := norm_sum_le _ _
    _ ≤ ∑t∈s.powerset,B^s.card := by
      apply Finset.sum_le_sum
      intro t ht
      have hts := Finset.mem_powerset.mp ht
      rw [norm_mul,norm_prod]
      calc
        _ ≤ B^t.card * ∏a∈s\t,B := by
          apply mul_le_mul (hMom t hts) _ (Finset.prod_nonneg (fun _ _=>norm_nonneg _)) (pow_nonneg hB _)
          apply Finset.prod_le_prod (fun _ _=>norm_nonneg _)
          intro a ha
          have hh := hMom {a} (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp ha).1)
          simpa only [Finset.prod_singleton,Finset.card_singleton,pow_one,norm_neg] using hh
        _ = B^s.card := by
          rw [Finset.prod_const,← pow_add,Finset.card_sdiff hts]
          congr 1
          have := Finset.card_le_card hts
          omega
    _ = (2*B)^s.card := by
      rw [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]

end PolynomialWigner
