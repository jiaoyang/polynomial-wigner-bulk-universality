import PolynomialWigner.CenteredWordMoments

/-! A coordinate occurring only once in the whole family cancels from its
centered joint moment. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι α κ : Type*} [DecidableEq ι] [DecidableEq α] [Fintype κ]

theorem integral_finiteMixedWord_zero_of_unique
    (X : ι→Ω→ℂ) (hX : ∀i,Measurable (X i)) (hi : iIndepFun X μ)
    (hzero : ∀i,(∫ω,X i ω ∂μ)=0)
    (f : κ→ι) (ε : κ→Bool) (j : κ) (hunique : ∀l,f l=f j→l=j) :
    (∫ω,finiteMixedWord f ε (fun i=>X i ω) ∂μ)=0 := by
  classical
  let e := Fintype.equivFin κ
  have hm : wordMultiplicity (f ∘ e.symm) (f j)=1 := by
    change (Finset.univ.filter (fun l=>f (e.symm l)=f j)).card=1
    have he : Finset.univ.filter (fun l=>f (e.symm l)=f j)={e j} := by
      ext l
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro h
        have hh := congrArg e (hunique (e.symm l) h)
        simpa only [e.apply_symm_apply] using hh
      · rintro rfl
        simp only [e.symm_apply_apply]
    rw [he,Finset.card_singleton]
  simp_rw [finiteMixedWord_eq_mixedWord]
  apply integral_mixedWord_zero_of_singleton X hX hi hzero _ _ (f j) _ hm
  exact Finset.mem_image.mpr ⟨e j,Finset.mem_univ _,by simp [e]⟩

 theorem integral_centered_mixedWords_zero_of_singleton {n : ℕ}
    (X : ι→Ω→ℂ) (hX : ∀i,Measurable (X i)) (hi : iIndepFun X μ)
    (hzero : ∀i,(∫ω,X i ω ∂μ)=0)
    (s : Finset α)
    (hInt : ∀i r,r≤s.card*n→Integrable (fun ω=>‖X i ω‖^r) μ)
    (f : α→Fin n→ι) (ε : α→Fin n→Bool)
    (a : α) (ha : a∈s) (j : Fin n)
    (hunique : ∀b∈s,∀l,f b l=f a j→b=a∧l=j) :
    (∫ω,centeredProduct (μ:=μ) s
      (fun a ω=>mixedWord (f a) (ε a) (fun i=>X i ω)) ω ∂μ)=0 := by
  rw [integral_centeredProduct]
  · apply Finset.sum_eq_zero
    intro t ht
    have hts := Finset.mem_powerset.mp ht
    by_cases hat : a∈t
    · have hz : (∫ω,∏b∈t,mixedWord (f b) (ε b) (fun i=>X i ω) ∂μ)=0 := by
        simp_rw [finset_prod_mixedWord_eq_finiteMixedWord]
        apply integral_finiteMixedWord_zero_of_unique X hX hi hzero _ _ (⟨a,hat⟩,j)
        rintro ⟨b,l⟩ h
        obtain ⟨hb,hl⟩ := hunique b.val (hts b.property) l h
        apply Prod.ext
        · exact Subtype.ext hb
        · exact hl
      rw [hz,zero_mul]
    · have hz : (∫ω,mixedWord (f a) (ε a) (fun i=>X i ω) ∂μ)=0 := by
        exact integral_finiteMixedWord_zero_of_unique X hX hi hzero (f a) (ε a) j
          (fun l h=>(hunique a ha l h).2)
      have hp : (∏b∈s\t,-∫ω,mixedWord (f b) (ε b) (fun i=>X i ω) ∂μ)=0 :=
        Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨ha,hat⟩) (by rw [hz,neg_zero])
      rw [hp,mul_zero]
  · intro t ht
    exact integrable_prod_mixedWord X hX hi t
      (fun i r hr=>hInt i r (hr.trans (Nat.mul_le_mul_right n (Finset.card_le_card ht)))) f ε

end PolynomialWigner
