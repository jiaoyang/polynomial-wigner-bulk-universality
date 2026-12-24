import PolynomialWigner.IndependentWordMoments
import PolynomialWigner.WalkSupport

/-! Trace-word bounds retaining the second-moment factor once per distinct
edge. This is the uniform-in-order estimate used in Gaussian comparison. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [DecidableEq ι]

theorem integral_mixedWord_zero_of_odd_multiplicity {n : ℕ}
    (X : ι → Ω → ℂ) (hX : ∀i,Measurable (X i)) (hi : iIndepFun X μ)
    (hodd : ∀i p q,Odd (p+q) → (∫ω,X i ω^p*star (X i ω)^q ∂μ)=0)
    (f : Fin n → ι) (ε : Fin n → Bool) (i : ι) (hi' : i∈wordSupport f)
    (ho : Odd (wordMultiplicity f i)) :
    (∫ω,mixedWord f ε (fun j=>X j ω) ∂μ)=0 := by
  simp_rw [mixedWord_eq_monomial]
  rw [integral_mixed_monomial X hX hi]
  apply Finset.prod_eq_zero hi'
  apply hodd
  simpa only [mixed_multiplicity_sum] using ho

theorem norm_integral_mixedWord_le_edge_factors {n : ℕ}
    (X : ι → Ω → ℂ) (hX : ∀i,Measurable (X i)) (hi : iIndepFun X μ)
    (b a : ℝ) (hb : 0≤b) (ha : 0≤a)
    (hm : ∀i p,2≤p → p≤n → (∫ω,‖X i ω‖^p ∂μ)≤a*b^p)
    (f : Fin n → ι) (ε : Fin n → Bool)
    (hf : ∀i∈wordSupport f,2≤wordMultiplicity f i) :
    ‖∫ω,mixedWord f ε (fun j=>X j ω) ∂μ‖≤a^(wordSupport f).card*b^n := by
  simp_rw [mixedWord_eq_monomial]
  rw [integral_mixed_monomial X hX hi,norm_prod]
  calc
    _ ≤ ∏i∈wordSupport f,a*b^wordMultiplicity f i := by
      apply Finset.prod_le_prod (fun _ _=>norm_nonneg _)
      intro i hi'
      calc
        _ ≤ ∫ω,‖X i ω^nonstarMultiplicity f ε i*star (X i ω)^starMultiplicity f ε i‖ ∂μ :=
          norm_integral_le_integral_norm _
        _ = ∫ω,‖X i ω‖^wordMultiplicity f i ∂μ := by
          congr 1
          funext ω
          simp only [norm_mul,norm_pow,norm_star,←pow_add,mixed_multiplicity_sum]
        _ ≤ _ := hm i _ (hf i hi') (wordMultiplicity_le_length f i)
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow_eq_pow_sum,sum_wordMultiplicity]

/-- Connectivity of a walk turns one variance factor per edge into one per
new vertex. The base is at most one, as ensured by the truncation scale. -/
theorem edge_factor_le_vertex_factor {α : Type*} [LinearOrder α] {n : ℕ}
    (w : Fin (n+1) → α) {a : ℝ} (ha : 0≤a) (ha1 : a≤1) :
    a^(walkEdges w).card ≤ a^((wordSupport w).card-1) := by
  apply pow_le_pow_of_le_one ha ha1
  have h := walk_vertex_card_le_edge_card_add_one w
  omega

end PolynomialWigner
