import PolynomialWigner.EvenWalkPatterns
import PolynomialWigner.PatternDimensionComparison

/-! Exact regrouping of finite walk sums by their canonical pattern. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

local instance patternSums_decidable (m : ℕ) (s : Fin (2*m+1) → Fin (2*m+1)) :
    Decidable (EvenClosedPattern m s) := Classical.propDecidable _

set_option maxHeartbeats 400000

 theorem sum_words_by_pattern {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (g : (Fin n → Fin n) → ℝ) :
    (∑w : Fin n → α,g (wordPattern w))=
      ∑s : Fin n → Fin n,if wordPattern s=s then
        (Fintype.card α).descFactorial (wordSupport s).card*g s else 0 := by
  classical
  rw [←Fintype.sum_fiberwise (wordPattern : (Fin n → α) → (Fin n → Fin n))]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : wordPattern s=s
  · rw [if_pos hs]
    have he (w : {w : Fin n → α // wordPattern w=s}) : g (wordPattern w.val)=g s :=
      congrArg g w.property
    simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_pattern_fiber s hs]
  · rw [if_neg hs]
    haveI : IsEmpty {w : Fin n → α // wordPattern w=s} := ⟨by
      intro w
      apply hs
      have h := wordPattern_idempotent w.val
      simpa only [w.property] using h⟩
    exact Finset.sum_eq_zero (fun w _=>isEmptyElim w)

 theorem evenClosedPattern_wordPattern_iff {m : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin (2*m+1) → α) :
    EvenClosedPattern m (wordPattern w) ↔ w 0=w (Fin.last (2*m)) ∧ EvenWalk w := by
  have he := evenWalk_pattern_fiber_iff (α := α) (n := 2*m) (wordPattern w) (wordPattern_idempotent w)
    (⟨w,rfl⟩ : {w' : Fin (2*m+1) → α // wordPattern w'=wordPattern w})
  simp only [EvenClosedPattern,wordPattern_idempotent,true_and,wordPattern_eq_iff]
  exact and_congr_right (fun _=>he.symm)

 theorem sum_even_pattern_weights (N m : ℕ) (g : (Fin (2*m+1) → Fin (2*m+1)) → ℝ) :
    (∑w : Fin (2*m+1) → Fin N,
      if EvenClosedPattern m (wordPattern w) then g (wordPattern w) else 0)=
    ∑s∈Finset.univ.filter (EvenClosedPattern m),
      (N.descFactorial (wordSupport s).card:ℝ)*g s := by
  classical
  rw [sum_words_by_pattern (α := Fin N) (fun s => if EvenClosedPattern m s then g s else 0)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : EvenClosedPattern m s
  · simp only [if_pos hs,if_pos hs.1,Fintype.card_fin]
  · by_cases hc : wordPattern s=s <;> simp [hs,hc]

 theorem sum_le_even_pattern_bound (N m : ℕ)
    (F : (Fin (2*m+1) → Fin N) → ℝ) (g : (Fin (2*m+1) → Fin (2*m+1)) → ℝ)
    (h : ∀w,F w≤(if EvenClosedPattern m (wordPattern w) then g (wordPattern w) else 0)) :
    (∑w,F w)≤∑s∈Finset.univ.filter (EvenClosedPattern m),
      (N.descFactorial (wordSupport s).card:ℝ)*g s := by
  rw [←sum_even_pattern_weights]
  exact Finset.sum_le_sum (fun w _=>h w)

end PolynomialWigner
