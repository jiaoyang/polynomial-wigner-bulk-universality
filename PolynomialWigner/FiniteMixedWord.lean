import PolynomialWigner.IndependentWordMoments

/-! Independent mixed words on arbitrary finite position sets, including
products of several trace walks. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι κ : Type*} [DecidableEq ι] [Fintype κ]

def finiteMixedWord (f : κ→ι) (ε : κ→Bool) (X : ι→ℂ) : ℂ :=
  ∏j,conjugateChoice (ε j) (X (f j))

theorem finiteMixedWord_eq_mixedWord (f : κ→ι) (ε : κ→Bool) (X : ι→ℂ) :
    finiteMixedWord f ε X=mixedWord (f ∘ (Fintype.equivFin κ).symm)
      (ε ∘ (Fintype.equivFin κ).symm) X := by
  unfold finiteMixedWord mixedWord
  exact ((Fintype.equivFin κ).symm.prod_comp (fun j=>conjugateChoice (ε j) (X (f j)))).symm

theorem integrable_finiteMixedWord
    (X : ι→Ω→ℂ) (hX : ∀i,Measurable (X i)) (hi : iIndepFun X μ)
    (hm : ∀i r,r≤Fintype.card κ→Integrable (fun ω=>‖X i ω‖^r) μ)
    (f : κ→ι) (ε : κ→Bool) :
    Integrable (fun ω=>finiteMixedWord f ε (fun i=>X i ω)) μ := by
  simp_rw [finiteMixedWord_eq_mixedWord]
  exact integrable_mixedWord X hX hi hm _ _

theorem norm_integral_finiteMixedWord_le
    (X : ι→Ω→ℂ) (hX : ∀i,Measurable (X i)) (hi : iIndepFun X μ)
    (B : ℝ) (hB : 0≤B)
    (hm : ∀i r,r≤Fintype.card κ→(∫ω,‖X i ω‖^r ∂μ)≤B^r)
    (f : κ→ι) (ε : κ→Bool) :
    ‖∫ω,finiteMixedWord f ε (fun i=>X i ω) ∂μ‖≤B^(Fintype.card κ) := by
  simp_rw [finiteMixedWord_eq_mixedWord]
  exact norm_integral_mixedWord_le X hX hi B hB hm _ _

/-- Several possibly overlapping words are still one independent-entry word. -/
theorem prod_mixedWord_eq_finiteMixedWord {α : Type*} [Fintype α] {n : ℕ}
    (f : α→Fin n→ι) (ε : α→Fin n→Bool) (X : ι→ℂ) :
    (∏a,mixedWord (f a) (ε a) X)=
      finiteMixedWord (fun p : α×Fin n=>f p.1 p.2) (fun p=>ε p.1 p.2) X := by
  simp only [mixedWord,finiteMixedWord,Fintype.prod_prod_type]

/-- A selected subfamily has degree exactly the sum of its word lengths. -/
theorem finset_prod_mixedWord_eq_finiteMixedWord {α : Type*} [DecidableEq α] {n : ℕ}
    (s : Finset α) (f : α→Fin n→ι) (ε : α→Fin n→Bool) (X : ι→ℂ) :
    (∏a∈s,mixedWord (f a) (ε a) X)=
      finiteMixedWord (fun p : ↥s×Fin n=>f p.1.val p.2) (fun p=>ε p.1.val p.2) X := by
  rw [← prod_mixedWord_eq_finiteMixedWord (fun a : ↥s=>f a.val) (fun a : ↥s=>ε a.val)]
  exact (Finset.prod_coe_sort s _).symm

end PolynomialWigner
