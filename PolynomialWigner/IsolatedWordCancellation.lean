import PolynomialWigner.CenteredProducts

/-! A centered factor depending on coordinates disjoint from every other
factor cancels exactly, even when all the other factors overlap. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- Centered functions of disjoint entry blocks have a zero joint moment. -/
theorem integral_centeredProduct_zero_of_isolated_support
    (X : ι→Ω→ℂ) (hX : ∀i,Measurable (X i)) (hi : iIndepFun X μ)
    (S : α→Finset ι) (φ : ∀a,(↥(S a)→ℂ)→ℂ) (hφ : ∀a,Measurable (φ a))
    (s : Finset α) (a : α) (ha : a∈s)
    (hdis : Disjoint (S a) ((s.erase a).biUnion S))
    (hInt : Integrable (fun ω=>φ a (fun i=>X i.val ω)) μ) :
    (∫ω,centeredProduct (μ:=μ) s (fun b ω=>φ b (fun i=>X i.val ω)) ω ∂μ)=0 := by
  let Y : α→Ω→ℂ := fun b ω=>φ b (fun i=>X i.val ω)
  let T := (s.erase a).biUnion S
  have hmem (b : ↥(s.erase a)) (i : ↥(S b.val)) : i.val∈T :=
    Finset.mem_biUnion.mpr ⟨b.val,b.property,i.property⟩
  let F : (↥(S a)→ℂ)→ℂ := fun u=>φ a u-∫ω,Y a ω ∂μ
  let G : (↥T→ℂ)→ℂ := fun u=>∏b : ↥(s.erase a),
    (φ b.val (fun i=>u ⟨i.val,hmem b i⟩)-∫ω,Y b.val ω ∂μ)
  have hF : Measurable F := (hφ a).sub measurable_const
  have hG : Measurable G := by
    apply Finset.measurable_prod
    intro b _
    apply Measurable.sub _ measurable_const
    apply (hφ b.val).comp
    apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply (⟨i.val,hmem b i⟩ : ↥T) : Measurable (fun u : ↥T→ℂ=>u ⟨i.val,hmem b i⟩))
  have hind := (hi.indepFun_finset (S a) T hdis hX).comp hF hG
  have hmeasY (b : α) : Measurable (Y b) :=
    (hφ b).comp (measurable_pi_lambda _ (fun i=>hX i.val))
  have hmeasRest : Measurable (fun ω=>∏b∈s.erase a,(Y b ω-∫x,Y b x ∂μ)) := by
    apply Finset.measurable_prod
    intro b _
    exact (hmeasY b).sub measurable_const
  have hind' : IndepFun (fun ω=>Y a ω-∫x,Y a x ∂μ)
      (fun ω=>∏b∈s.erase a,(Y b ω-∫x,Y b x ∂μ)) μ := by
    convert hind using 1
    funext ω
    exact (Finset.prod_coe_sort (s.erase a) _).symm
  change (∫ω,∏b∈s,(Y b ω-∫x,Y b x ∂μ) ∂μ)=0
  simp_rw [← Finset.mul_prod_erase s (fun b=>Y b _-∫x,Y b x ∂μ) ha]
  rw [integral_mul_complex_of_indep ((hmeasY a).sub measurable_const) hmeasRest hind']
  have hz : (∫ω,(Y a ω-∫x,Y a x ∂μ) ∂μ)=0 := by
    rw [integral_sub hInt (integrable_const _)]
    simp [Y]
  rw [hz,zero_mul]

/-- A mixed word is a measurable function of precisely its occurring labels. -/
def mixedWordOnSupport {n : ℕ} (f : Fin n→ι) (ε : Fin n→Bool) : (↥(wordSupport f)→ℂ)→ℂ :=
  fun u=>∏j,conjugateChoice (ε j) (u ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩)

 theorem measurable_mixedWordOnSupport {n : ℕ} (f : Fin n→ι) (ε : Fin n→Bool) :
    Measurable (mixedWordOnSupport f ε) := by
  apply Finset.measurable_prod
  intro j _
  by_cases h : ε j=true
  · simp only [mixedWordOnSupport,conjugateChoice,h,↓reduceIte]
    exact (continuous_star.measurable : Measurable (star : ℂ→ℂ)).comp (measurable_pi_apply _)
  · simp only [mixedWordOnSupport,conjugateChoice,h,↓reduceIte]
    exact measurable_pi_apply _

 theorem integral_centered_mixedWords_zero_of_isolated {n : ℕ}
    (X : ι→Ω→ℂ) (hX : ∀i,Measurable (X i)) (hi : iIndepFun X μ)
    (s : Finset α) (f : α→Fin n→ι) (ε : α→Fin n→Bool)
    (a : α) (ha : a∈s)
    (hdis : Disjoint (wordSupport (f a)) ((s.erase a).biUnion (fun b=>wordSupport (f b))))
    (hInt : ∀i r,r≤n→Integrable (fun ω=>‖X i ω‖^r) μ) :
    (∫ω,centeredProduct (μ:=μ) s
      (fun a ω=>mixedWord (f a) (ε a) (fun i=>X i ω)) ω ∂μ)=0 := by
  exact integral_centeredProduct_zero_of_isolated_support X hX hi (fun b=>wordSupport (f b))
    (fun b=>mixedWordOnSupport (f b) (ε b))
    (fun b=>measurable_mixedWordOnSupport (f b) (ε b)) s a ha hdis
    (integrable_mixedWord X hX hi hInt (f a) (ε a))

end PolynomialWigner
