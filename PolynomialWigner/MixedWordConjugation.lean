import PolynomialWigner.CenteredWordMoments
import PolynomialWigner.LinearMomentExpansion

/-! Conjugation marks commute with centering and preserve the entry support
of every word. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

@[simp] theorem conjugateChoice_sub (b : Bool) (z w : ℂ) :
    conjugateChoice b (z-w)=conjugateChoice b z-conjugateChoice b w := by
  cases b <;> simp [conjugateChoice]

@[simp] theorem conjugateChoice_comp (b c : Bool) (z : ℂ) :
    conjugateChoice b (conjugateChoice c z)=conjugateChoice (b.xor c) z := by
  cases b <;> cases c <;> simp [conjugateChoice]

 theorem conjugateChoice_integral (b : Bool) (Y : Ω→ℂ) :
    conjugateChoice b (∫ω,Y ω ∂μ)=∫ω,conjugateChoice b (Y ω) ∂μ := by
  cases b
  · rfl
  · exact integral_conj.symm

 theorem conjugateChoice_mixedWord {ι : Type*} {n : ℕ}
    (b : Bool) (f : Fin n→ι) (ε : Fin n→Bool) (X : ι→ℂ) :
    conjugateChoice b (mixedWord f ε X)=mixedWord f (fun j=>b.xor (ε j)) X := by
  unfold mixedWord
  calc
    _ = ∏j,conjugateChoice b (conjugateChoice (ε j) (X (f j))) := by
      cases b <;> simp [conjugateChoice]
    _ = _ := by simp only [conjugateChoice_comp]

 theorem conjugateChoice_centered_mixedWord {ι : Type*} {n : ℕ}
    (b : Bool) (f : Fin n→ι) (ε : Fin n→Bool) (X : ι→Ω→ℂ) (ω : Ω) :
    conjugateChoice b (mixedWord f ε (fun i=>X i ω)-∫x,mixedWord f ε (fun i=>X i x) ∂μ)=
      mixedWord f (fun j=>b.xor (ε j)) (fun i=>X i ω)-
        ∫x,mixedWord f (fun j=>b.xor (ε j)) (fun i=>X i x) ∂μ := by
  simp only [conjugateChoice_sub,conjugateChoice_integral,conjugateChoice_mixedWord]

/-- A marked product of centered words is a centered product of marked words. -/
theorem mixedWord_centered_words {ι α : Type*} {n r : ℕ}
    (f : α→Fin n→ι) (ε : α→Fin n→Bool) (X : ι→Ω→ℂ)
    (w : Fin r→α) (δ : Fin r→Bool) (ω : Ω) :
    mixedWord w δ (fun a=>mixedWord (f a) (ε a) (fun i=>X i ω)-
      ∫x,mixedWord (f a) (ε a) (fun i=>X i x) ∂μ)=
      centeredProduct (μ:=μ) Finset.univ
        (fun a x=>mixedWord (f (w a)) (fun j=>(δ a).xor (ε (w a) j)) (fun i=>X i x)) ω := by
  change (∏a,conjugateChoice (δ a)
    (mixedWord (f (w a)) (ε (w a)) (fun i=>X i ω)-
      ∫x,mixedWord (f (w a)) (ε (w a)) (fun i=>X i x) ∂μ))=_
  apply Finset.prod_congr rfl
  intro a _
  exact conjugateChoice_centered_mixedWord (δ a) (f (w a)) (ε (w a)) X ω

end PolynomialWigner
