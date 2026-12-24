import PolynomialWigner_Paper.Differentiate

noncomputable section
open Matrix
namespace PolynomialWigner.Paper45
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {N d k : ℕ}
set_option maxHeartbeats 1100000

abbrev Allocation := List Bool × List Bool

def left (s : Bool) (a : Allocation) : Allocation := (s::a.1,a.2)
def right (s : Bool) (a : Allocation) : Allocation := (a.1,s::a.2)

def splits : List Bool → List Allocation
  | [] => [([],[])]
  | s::l => (splits l).map (left s) ++ (splits l).map (right s)

def proper : List Bool → List Allocation
  | [] => []
  | s::l => if l = [] then [] else
    ([s],l) :: (l,[s]) :: ((proper l).map (left s) ++ (proper l).map (right s))

theorem splitsSum (l : List Bool) (hl : 0 < l.length) (φ : Allocation → ℂ) :
    ((splits l).map φ).sum = φ (l,[]) + φ ([],l) + ((proper l).map φ).sum := by
  induction l generalizing φ with
  | nil => simp at hl
  | cons s l ih =>
    by_cases hh : l = []
    · simp [hh,splits,proper,left,right]
    have he := List.length_pos_of_ne_nil hh
    rw [splits,List.map_append,List.sum_append,List.map_map,List.map_map,
      ih he (φ ∘ left s),ih he (φ ∘ right s),proper,if_neg hh]
    simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,List.map_map,
      Function.comp_apply,left,right]
    abel

theorem properSize (l : List Bool) : (proper l).length + 2 ≤ 2^(l.length+1) := by
  induction l with
  | nil => simp [proper]
  | cons s l ih =>
    rw [proper,List.length_cons,pow_succ]
    split <;> simp only [List.length_cons,List.length_nil,List.length_append,List.length_map] <;> omega

theorem properData (l : List Bool) :
    ∀ a ∈ proper l, 0 < a.1.length ∧ 0 < a.2.length ∧ a.1.length+a.2.length=l.length := by
  induction l with
  | nil => simp [proper]
  | cons s l ih =>
    rw [proper]
    split
    · simp
    next h =>
      have hh := List.length_pos_of_ne_nil h
      intro a ha
      simp only [List.mem_cons,List.mem_append,List.mem_map] at ha
      rcases ha with rfl|rfl|⟨b,hb,rfl⟩|⟨b,hb,rfl⟩
      · simp; omega
      · simp; omega
      · have := ih b hb; simp only [left,List.length_cons]; omega
      · have := ih b hb; simp only [right,List.length_cons]; omega

theorem crossD (P : Pencil k d) (B : InternalMatrix d)
    {f g : ℝ → InternalMatrix d} {u v : InternalMatrix d} (hf : HasDerivAt f u 0)
    (hg : HasDerivAt g v 0) :
    HasDerivAt (fun t => cross P B (f t) (g t))
      (cross P B u (g 0) + cross P B (f 0) v) 0 := by
  let φ := ((varianceMap P.K).restrictScalars ℝ).toContinuousLinearMap
  have hh := traceD ((φ.hasFDerivAt.comp_hasDerivAt 0 hf).mul (hg.mul_const B))
  rw [trace_add] at hh
  exact hh

def splitVal (P : Pencil k d) (A B : InternalMatrix d) (U : PairMatrix d N)
    (e f : SupportedResolventWord) (L : PairMatrix d N) (a : Allocation) :=
  cross P B (mean (value A U e a.1 L)) (mean (value A U f a.2 L))

theorem splitValD (P : Pencil k d) (A B : InternalMatrix d) (U : PairMatrix d N)
    (e f : SupportedResolventWord) (L : PairMatrix d N) (h : Valid L) (s : Bool)
    (a : Allocation) :
    HasDerivAt (fun t => splitVal P A B U e f (shifted L (U s) t) a)
      (splitVal P A B U e f L (left s a) + splitVal P A B U e f L (right s a)) 0 := by
  have hh := crossD P B (meanD (valueD L h A U s e a.1)) (meanD (valueD L h A U s f a.2))
  rw [show shifted L (U s) 0 = L by funext r; simp [shifted]] at hh
  exact hh

theorem splitListD (P : Pencil k d) (A B : InternalMatrix d) (U : PairMatrix d N)
    (e f : SupportedResolventWord) (L : PairMatrix d N) (h : Valid L) (s : Bool)
    (l : List Allocation) :
    HasDerivAt (fun t => (l.map (splitVal P A B U e f (shifted L (U s) t))).sum)
      (((l.map (left s) ++ l.map (right s)).map (splitVal P A B U e f L)).sum) 0 := by
  induction l with
  | nil => simpa using hasDerivAt_const (0:ℝ) (0:ℂ)
  | cons a l ih =>
    have hh := (splitValD P A B U e f L h s a).add ih
    simp only [List.map_cons,List.map_append,List.sum_append,List.sum_cons] at hh ⊢
    rw [add_add_add_comm] at hh
    exact hh

#print axioms splitListD
end PolynomialWigner.Paper45
