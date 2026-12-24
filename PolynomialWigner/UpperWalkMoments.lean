import PolynomialWigner.BoundedWordMoments
import PolynomialWigner.PatternSums
import PolynomialWigner.MatrixWalkExpansion

/-! Pattern bounds for actual upper-triangular independent matrix entries.
The argument retains one variance factor per edge, uniformly in trace order. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner

local instance upperWalkMoments_decidable (m : ℕ) (s : Fin (2*m+1) → Fin (2*m+1)) :
    Decidable (EvenClosedPattern m s) := Classical.propDecidable _

set_option maxHeartbeats 600000

abbrev UpperEntryIndex (N : ℕ) := {ij : Fin N×Fin N // ij.1 ≤ ij.2}

def upperEntryMatrix {N : ℕ} (x : UpperEntryIndex N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j=>conjugateChoice (decide (j < i)) (x ⟨orderedEdge i j,min_le_max⟩)

def upperWalkLabel {N n : ℕ} (w : Fin (n+1) → Fin N) (j : Fin n) : UpperEntryIndex N :=
  ⟨orderedEdge (w j.castSucc) (w j.succ),min_le_max⟩

def upperWalkConjugation {N n : ℕ} (w : Fin (n+1) → Fin N) (j : Fin n) : Bool :=
  decide (w j.succ < w j.castSucc)

theorem matrixWalkWeight_upperEntryMatrix {N n : ℕ} (x : UpperEntryIndex N → ℂ)
    (w : Fin (n+1) → Fin N) :
    matrixWalkWeight (upperEntryMatrix x) w=mixedWord (upperWalkLabel w) (upperWalkConjugation w) x := rfl

theorem upperWalkLabel_multiplicity {N n : ℕ} (w : Fin (n+1) → Fin N) (i : Fin n) :
    wordMultiplicity (upperWalkLabel w) (upperWalkLabel w i)=
      wordMultiplicity (fun j : Fin n=>orderedEdge (w j.castSucc) (w j.succ))
        (orderedEdge (w i.castSucc) (w i.succ)) := by
  unfold wordMultiplicity
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,upperWalkLabel,Subtype.mk.injEq]

theorem card_upperWalkLabel_support {N n : ℕ} (w : Fin (n+1) → Fin N) :
    (wordSupport (upperWalkLabel w)).card=(walkEdges w).card := by
  rw [←Finset.card_image_of_injective _ (Subtype.val_injective : Function.Injective
    (Subtype.val : UpperEntryIndex N → Fin N×Fin N))]
  congr 1
  simp only [wordSupport,Finset.image_image,walkEdges]
  have hd : (fun a b : Fin N => LinearOrder.toDecidableEq a b) =
      (inferInstance : DecidableEq (Fin N)) := Subsingleton.elim _ _
  rw [hd]
  rfl

section Trace
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : UpperEntryIndex N → Ω → ℂ) (hX : ∀i,Measurable (X i)) (hi : iIndepFun X μ)

include hX hi

 theorem integral_upperWalk_zero_of_not_even {m : ℕ} (w : Fin (2*m+1) → Fin N)
    (hodd : ∀i p q,Odd (p+q) → (∫ω,X i ω^p*star (X i ω)^q ∂μ)=0)
    (hw : ¬EvenWalk w) :
    (∫ω,matrixWalkWeight (upperEntryMatrix (fun i=>X i ω)) w ∂μ)=0 := by
  classical
  unfold EvenWalk at hw
  push_neg at hw
  obtain ⟨i,hi'⟩ := hw
  simp_rw [matrixWalkWeight_upperEntryMatrix]
  apply integral_mixedWord_zero_of_odd_multiplicity X hX hi hodd
    (upperWalkLabel w) (upperWalkConjugation w) (upperWalkLabel w i)
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  rw [upperWalkLabel_multiplicity]
  have hd : (fun a b : Fin N => LinearOrder.toDecidableEq a b) =
      (inferInstance : DecidableEq (Fin N)) := Subsingleton.elim _ _
  rw [hd] at hi'
  exact Nat.not_even_iff_odd.mp hi'

 theorem norm_integral_upperWalk_le {m : ℕ} (w : Fin (2*m+1) → Fin N)
    (b a : ℝ) (hb : 0≤b) (ha : 0≤a) (ha1 : a≤1)
    (hm : ∀i p,2≤p → p≤2*m → (∫ω,‖X i ω‖^p ∂μ)≤a*b^p)
    (hw : EvenWalk w) :
    ‖∫ω,matrixWalkWeight (upperEntryMatrix (fun i=>X i ω)) w ∂μ‖≤
      a^((wordSupport w).card-1)*b^(2*m) := by
  simp_rw [matrixWalkWeight_upperEntryMatrix]
  have hmul (i) (hi' : i∈wordSupport (upperWalkLabel w)) :
      2≤wordMultiplicity (upperWalkLabel w) i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi'
    rw [upperWalkLabel_multiplicity]
    have hh := hw.singletonFree
    have hd : (fun a b : Fin N => LinearOrder.toDecidableEq a b) =
        (inferInstance : DecidableEq (Fin N)) := Subsingleton.elim _ _
    unfold SingletonFreeWalk walkEdges at hh
    rw [hd] at hh
    exact hh _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  apply (norm_integral_mixedWord_le_edge_factors X hX hi b a hb ha hm
    (upperWalkLabel w) (upperWalkConjugation w) hmul).trans
  rw [card_upperWalkLabel_support]
  have hh := edge_factor_le_vertex_factor w ha ha1
  have hd : (fun a b : Fin N => LinearOrder.toDecidableEq a b) =
      (inferInstance : DecidableEq (Fin N)) := Subsingleton.elim _ _
  rw [hd] at hh
  exact mul_le_mul_of_nonneg_right hh (pow_nonneg hb _)

 theorem norm_integral_trace_upper_le_patterns (m : ℕ)
    (b a : ℝ) (hb : 0≤b) (ha : 0≤a) (ha1 : a≤1)
    (hm : ∀i p,2≤p → p≤2*m → (∫ω,‖X i ω‖^p ∂μ)≤a*b^p)
    (hInt : ∀i p,p≤2*m → Integrable (fun ω=>‖X i ω‖^p) μ)
    (hodd : ∀i p q,Odd (p+q) → (∫ω,X i ω^p*star (X i ω)^q ∂μ)=0) :
    ‖∫ω,Matrix.trace ((upperEntryMatrix (fun i=>X i ω))^(2*m)) ∂μ‖≤
      ∑s∈Finset.univ.filter (EvenClosedPattern m),
        (N.descFactorial (wordSupport s).card:ℝ)*(a^((wordSupport s).card-1)*b^(2*m)) := by
  classical
  let T (w : Fin (2*m+1) → Fin N) : ℂ :=
    ∫ω,if w 0=w (Fin.last (2*m)) then
      matrixWalkWeight (upperEntryMatrix (fun i=>X i ω)) w else 0 ∂μ
  have ht : (∫ω,Matrix.trace ((upperEntryMatrix (fun i=>X i ω))^(2*m)) ∂μ)=∑w,T w := by
    simp_rw [matrix_trace_pow_eq_walk_sum]
    apply integral_finset_sum
    intro w _
    by_cases hc : w 0=w (Fin.last (2*m))
    · simp only [hc,↓reduceIte,matrixWalkWeight_upperEntryMatrix]
      exact integrable_mixedWord X hX hi hInt _ _
    · simp only [hc,↓reduceIte]
      exact integrable_zero _ _ _
  rw [ht]
  apply (norm_sum_le _ _).trans
  apply sum_le_even_pattern_bound
  intro w
  have hh := evenClosedPattern_wordPattern_iff w
  have hd : (fun a b : Fin N => LinearOrder.toDecidableEq a b) =
      (inferInstance : DecidableEq (Fin N)) := Subsingleton.elim _ _
  rw [hd] at hh
  by_cases he : EvenClosedPattern m (wordPattern w)
  · rw [if_pos he]
    have hw := hh.mp he
    have hbound := norm_integral_upperWalk_le X hX hi w b a hb ha ha1 hm hw.2
    have hcard := card_wordSupport_pattern_fiber (α := Fin N) (n := 2*m+1)
      (wordPattern w) (wordPattern_idempotent w)
    rw [hd] at hcard
    have hcard' := hcard ⟨w,rfl⟩
    simpa only [T,hw.1,↓reduceIte,hcard'] using hbound
  · rw [if_neg he]
    by_cases hc : w 0=w (Fin.last (2*m))
    · have hw : ¬EvenWalk w := fun h=>he (hh.mpr ⟨hc,h⟩)
      simp only [T,hc,↓reduceIte,integral_upperWalk_zero_of_not_even X hX hi w hodd hw,norm_zero,le_refl]
    · simp [T,hc]
end Trace
end PolynomialWigner
