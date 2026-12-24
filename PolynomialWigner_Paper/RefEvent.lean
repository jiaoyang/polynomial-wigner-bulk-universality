import PolynomialWigner_Paper.MicroDomain

noncomputable section
open Matrix Filter MeasureTheory
namespace PolynomialWigner.Paper45
variable {k d N : ℕ} {P : Pencil k d} {D : DysonData P} {b : BoundaryData d}
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : ℝ}
set_option maxHeartbeats 1100000

section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem verticalAt (hr : PaperRegular D E b) (hh : UpperHolomorphic D) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, 0 < t → maxEntry (D.M (upper E t)-b.plus) ≤ L*t := by
  obtain ⟨δ,C,hd,hc,h⟩ := hr.1.1
  have he := dysonBoundaryValue_eq_of_tendsto D E hr.1.2.2
  refine ⟨C^3,by positivity,?_⟩
  intro t ht
  rw [← he]
  exact verticalBound D hc h hh (by simpa using hd : |E-E| < δ) t ht
end

open scoped Matrix.L2OpNorm

def tenth (N : ℕ) := (N:ℝ)^(-(1:ℝ)/10)

theorem refScale (hn : 0 < N) :
    (N:ℝ)^((1:ℝ)/5)/((N:ℝ)*refHeight N) = tenth N := by
  have hn' : 0 < (N:ℝ) := by positivity
  have he : (N:ℝ)*refHeight N = (N:ℝ)^((3:ℝ)/10) := by
    rw [show (3:ℝ)/10 = 1+(-(7:ℝ)/10) by norm_num,Real.rpow_add hn',Real.rpow_one]
    rfl
  rw [he,← Real.rpow_sub hn',tenth]
  norm_num

theorem refEvent [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) {b : BoundaryData (Fintype.card κ)}
    (hr : PaperRegular (S.fockSchurRealization hp).dysonData E b) :
    ∃ L : ℝ, 0 < L ∧ ∃ G, HighProbability μ G ∧ ∀ N, 0 < N → ∀ ω ∈ G N,
      ‖P.resolventMean (refPoint E N) (fun i => W.X N i ω)-b.plus‖ ≤ L*tenth N := by
  let U := S.fockSchurRealization hp
  obtain ⟨C,hc,h⟩ := verticalAt hr U.upperHolomorphic
  obtain ⟨r,hr',hl⟩ := oneLaw S hp W E hr.1.1
  obtain ⟨G,hG,hG',hg⟩ := hl (3/10) (1/5) (by norm_num) (by norm_num) (by norm_num)
  have hd := blockConstant_nonneg (d:=Fintype.card κ)
  refine ⟨1+blockConstant (Fintype.card κ)*C,by positivity,G,⟨hG,hG'⟩,?_⟩
  intro N hn ω hω
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have he : 0 < refHeight N := Real.rpow_pos_of_pos (by positivity) _
  have hs : refHeight N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num)
  have hh : refHeight N ≤ tenth N := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have him : |(refPoint E N).im| = refHeight N := by simp [refPoint,upper,abs_of_pos he]
  have hm := (hg N ω hω (refPoint E N) (by simpa [refPoint,upper] using hr'.le)
    (by rw [him,refHeight,show (3:ℝ)/10-1 = -7/10 by norm_num]) (him.le.trans hs)).2
  rw [him,refScale hn] at hm
  have ht := (opNorm_le _).trans (mul_le_mul_of_nonneg_left ((h _ he).trans
    (mul_le_mul_of_nonneg_left hh hc.le)) hd)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hm ht).trans_eq (by ring))

#print axioms refEvent
end PolynomialWigner.Paper45
