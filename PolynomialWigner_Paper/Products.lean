import PolynomialWigner_Paper.SmoothTest

noncomputable section
open Matrix
namespace PolynomialWigner.Paper45
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {d N k : ℕ} {f g : PairMatrix d N → ℂ} {U L : PairMatrix d N}
set_option maxHeartbeats 900000

def productPiece (U : PairMatrix d N) (f g : PairMatrix d N → ℂ)
    (L : PairMatrix d N) (a : Allocation) := along U f a.1 L * along U g a.2 L

theorem productListD (hf : SmoothPair ℝ f) (hg : SmoothPair ℝ g) (h : Valid L)
    (U : PairMatrix d N) (s : Bool) (l : List Allocation) :
    HasDerivAt (fun t => (l.map (productPiece U f g (shifted L (U s) t))).sum)
      (((l.map (left s) ++ l.map (right s)).map (productPiece U f g L)).sum) 0 := by
  induction l with
  | nil => simpa using hasDerivAt_const (0:ℝ) (0:ℂ)
  | cons a l ih =>
    have hd := (alongD hf U a.1 L h s).mul (alongD hg U a.2 L h s)
    rw [show shifted L (U s) 0 = L by funext r; simp [shifted]] at hd
    have hh := hd.add ih
    simp only [List.map_cons,List.map_append,List.sum_append,List.sum_cons] at hh ⊢
    rw [add_add_add_comm] at hh
    exact hh

theorem productAlong (hf : SmoothPair ℝ f) (hg : SmoothPair ℝ g) (h : Valid L)
    (U : PairMatrix d N) (l : List Bool) :
    along U (fun T => f T * g T) l L = ((splits l).map (productPiece U f g L)).sum := by
  apply alongOfRule _ _ (fun u T => ((splits u).map (productPiece U f g T)).sum) _ _ l L h
  · intro T _
    simp [splits,productPiece,along]
  intro T ht s u
  exact productListD hf hg ht U s (splits u)

theorem splitsData (l : List Bool) :
    (splits l).length = 2^l.length ∧ ∀ a ∈ splits l, a.1.length+a.2.length=l.length := by
  induction l with
  | nil => simp [splits]
  | cons s l ih =>
    constructor
    · simp [splits,ih.1,pow_succ]; omega
    intro a ha
    simp only [splits,List.mem_append,List.mem_map] at ha
    rcases ha with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩ <;> have := ih.2 _ hu <;>
      simp only [left,right,List.length_cons] <;> omega

structure JetBound (L U : PairMatrix d N) (r : ℕ) (C : ℝ) (f : PairMatrix d N → ℂ) : Prop where
  smooth : SmoothPair ℝ f
  bound : ∀ l : List Bool, l.length ≤ r → ‖along U f l L‖ ≤ C

variable {r : ℕ} {C D : ℝ}

theorem JetBound.nonneg (hf : JetBound L U r C f) : 0 ≤ C :=
  (norm_nonneg _).trans (hf.bound [] (Nat.zero_le _))

theorem JetBound.mul (hf : JetBound L U r C f) (hg : JetBound L U r D g) (h : Valid L) :
    JetBound L U r (2^r*(C*D)) (fun T => f T * g T) := by
  refine ⟨hf.smooth.mul hg.smooth,?_⟩
  intro l hl
  rw [productAlong hf.smooth hg.smooth h]
  have hc := hf.nonneg
  have hd := hg.nonneg
  apply (listNormBound _ _ (C*D) ?_).trans
  · rw [(splitsData l).1,Nat.cast_pow,Nat.cast_ofNat]
    gcongr
    norm_num
  intro a ha
  have := (splitsData l).2 a ha
  rw [productPiece,norm_mul]
  exact mul_le_mul (hf.bound _ (by omega)) (hg.bound _ (by omega)) (norm_nonneg _) hc

theorem JetBound.pow (hf : JetBound L U r C f) (h : Valid L) (n : ℕ) :
    JetBound L U r ((2^r*C)^n) (fun T => f T ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    refine ⟨contDiffOn_const,?_⟩
    intro l _
    have he (l : List Bool) (T : PairMatrix d N) :
        along U (fun _ => 1) l T = if l = [] then 1 else 0 := by
      induction l generalizing T with
      | nil => rfl
      | cons s l ih => simp only [along,ih,deriv_const',List.cons_ne_nil,if_false]
    rw [he]
    split <;> simp
  | succ n ih =>
    simp only [pow_succ]
    rw [mul_left_comm]
    exact ih.mul hf h

theorem JetBound.star (hf : JetBound L U r C f) :
    JetBound L U r C (fun T => star (f T)) := by
  refine ⟨Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hf.smooth,?_⟩
  intro l hl
  rw [alongStar,norm_star]
  exact hf.bound _ hl

#print axioms productAlong
end PolynomialWigner.Paper45
