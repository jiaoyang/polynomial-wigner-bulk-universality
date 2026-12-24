import PolynomialWigner_Paper.SiteBound
import PolynomialWigner_Paper.Products

noncomputable section
open Matrix
namespace PolynomialWigner.Paper45
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {N d : ℕ} {η b c : ℝ} {r p t : ℕ} {L : PairMatrix d N}
    {U : Upper N → PairMatrix d N} {f g : Upper N → PairMatrix d N → ℂ}
set_option maxHeartbeats 1050000

structure SiteJet (L : PairMatrix d N) (U : Upper N → PairMatrix d N)
    (η : ℝ) (r p : ℕ) (b : ℝ) (f : Upper N → PairMatrix d N → ℂ) : Prop where
  smooth : ∀ j, SmoothPair ℝ (f j)
  bound : ∀ l : List Bool, l.length ≤ r →
    SiteBound η l.length p b (fun j => along (U j) (f j) l L)

theorem SiteJet.mul (hf : SiteJet L U η r p b f) (hg : SiteJet L U η r t c g)
    (h : Valid L) : SiteJet L U η r (p+t) (2^r*(b*c)) (fun j T => f j T * g j T) := by
  refine ⟨fun j => (hf.smooth j).mul (hg.smooth j),?_⟩
  intro l hl
  have he (a : Allocation) (ha : a ∈ splits l) :
      SiteBound η l.length (p+t) (b*c) (fun j => productPiece (U j) (f j) (g j) L a) := by
    have hn := (splitsData l).2 a ha
    rw [← hn]
    exact (hf.bound a.1 (by omega)).mul (hg.bound a.2 (by omega))
  have hh := siteList (splits l) _ he
  have hd (j) := productAlong (hf.smooth j) (hg.smooth j) h (U j) l
  simp only [hd]
  apply hh.mono
  rw [(splitsData l).1,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl)
    (mul_nonneg (hf.bound [] (by simp)).pos (hg.bound [] (by simp)).pos)

theorem SiteJet.star (hf : SiteJet L U η r p b f) :
    SiteJet L U η r p b (fun j T => star (f j T)) := by
  refine ⟨fun j => Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hf.smooth j),?_⟩
  intro l hl
  simp only [alongStar]
  exact (hf.bound l hl).star

theorem SiteJet.pow (hf : SiteJet L U η r 0 b f) (h : Valid L) (n : ℕ) :
    SiteJet L U η r 0 ((2^r*b)^n) (fun j T => f j T ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    refine ⟨fun _ => contDiffOn_const,?_⟩
    intro l _
    have he (l : List Bool) (j : Upper N) (T : PairMatrix d N) :
        along (U j) (fun _ => 1) l T = if l = [] then 1 else 0 := by
      induction l generalizing T with
      | nil => rfl
      | cons s l ih => simp only [along,ih,deriv_const',List.cons_ne_nil,if_false]
    simp only [he]
    by_cases hh : l = []
    · subst l; constructor <;> simp
    · have := show 0 ≤ siteGain N η by unfold siteGain; positivity
      constructor <;> simp [hh,this]
  | succ n ih =>
    simp only [pow_succ]
    rw [mul_left_comm]
    exact ih.mul hf h

#print axioms SiteJet.mul
end PolynomialWigner.Paper45
