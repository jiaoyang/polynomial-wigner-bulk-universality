import PolynomialWigner_Paper.QuadraticPoint

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) {b : BoundaryData (Fintype.card κ)}
    (hr : PaperRegular (S.fockSchurRealization hp).dysonData E b)
set_option maxHeartbeats 1800000


variable {T : Set ℂ} {ξ R C M L J A B : ℝ} {ω : Ω}

def quadraticCost (P : Pencil k d) (E : ℝ) (b : BoundaryData d) (C M B : ℝ) :=
  lipCost P E (descentCost d M C)
    (‖b.U‖+scalarCost b (descentCost d M C)*‖b.P‖) B

def Reduced (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (T : Set ℂ) (ξ K : ℝ) (N : ℕ) (ω : Ω) : Prop :=
  ∀ w ∈ T, let X := fun i => W.X N i ω
    let z := spectralParameter N E b.sigma w
    let s := scalar (eigen hp X (W.hermitian N · ω)) E b w
    ‖trace (quad P z (P.resolventMean z X)) - mode P b * (s^2+1)‖ ≤
      K*(N:ℝ)^(2*ξ)*(Real.sqrt (actualError S hp W E b.P N ω)+tenth N)

omit [IsProbabilityMeasure μ] in
include hr in
theorem Profiles.reduction (hx : 0 < ξ) (hx' : ξ < 1/10) (hb : 0 ≤ B)
    (g : Profiles S hp W E b T ξ R C M L J A B N ω) :
    Reduced S hp W E b T ξ (quadraticCost P E b C M B) N ω := by
  intro w hw X z s
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from g.1.pos)
  have ht : 0 ≤ tenth N := by unfold tenth; positivity
  have he := Real.one_le_rpow hn hx.le
  have hs := g.1.stieltjes w hw
  have hh : ‖b.U+s • b.P‖ ≤
      (‖b.U‖+scalarCost b (descentCost (Fintype.card κ) M C)*‖b.P‖)*(N:ℝ)^ξ := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,add_mul,mul_right_comm _ ‖b.P‖]
    exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) he)
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  let Y := Real.sqrt (actualError S hp W E b.P N ω)
  have hy : 0 ≤ Y := Real.sqrt_nonneg _
  have hd : ‖P.resolventMean z X - (b.U+s • b.P)‖ ≤ B*(N:ℝ)^ξ*(Y+tenth N) := by
    rw [← sub_sub]
    have a := g.2.2 w hw
    apply (a.2.1.trans a.2.2).trans
    rw [mul_assoc, mul_add ((N:ℝ)^ξ)]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn (by linarith : ξ/2 ≤ ξ)) hy)
      (le_mul_of_one_le_left ht he)) hb
  have hz : ‖z-(E:ℂ)‖ ≤ Y+tenth N :=
    (g.1.displacement hx' hw).trans ((show refHeight N ≤ tenth N from
      Real.rpow_le_rpow_of_exponent_le hn (by norm_num)).trans (le_add_of_nonneg_left hy))
  have a := quadEstimate (P:=P) he (add_nonneg hy ht) (g.1.average w hw) hh hd hz
  rw [boundaryQuadratic hr,trace_smul,smul_eq_mul,mul_comm (s^2+1),
      ← Real.rpow_mul_natCast (by positivity : 0 ≤ (N:ℝ)), Nat.cast_ofNat, mul_comm ξ] at a
  exact a

include hr in
theorem quadraticReduction (T : Set ℂ) (ht : IsCompact T) (hoff : ∀ w ∈ T, w.im ≠ 0)
    {ξ : ℝ} (hx : 0 < ξ) (hx' : ξ < 1/10) :
    (∀ s : ℂ, quad P E (b.U+s • b.P) = (s^2+1) • (P.variance b.P*b.P)) ∧
    ∃ R C M L J A B : ℝ, 0 < R ∧ 1 ≤ C ∧ 0 < M ∧ 0 < L ∧ 0 < J ∧ 0 ≤ A ∧ 0 ≤ B ∧
    ∃ G, HighProbability μ G ∧ ∀ᶠ N in atTop, ∀ ω ∈ G N,
      Profiles S hp W E b T ξ R C M L J A B N ω ∧
      Reduced S hp W E b T ξ (quadraticCost P E b C M B) N ω := by
  obtain ⟨R,C,M,L,J,A,B,hR,hC,hM,hL,hJ,hA,hB,G,hG,h⟩ := profile S hp W E hr T ht hoff hx hx'
  refine ⟨boundaryQuadratic hr,R,C,M,L,J,A,B,hR,hC,hM,hL,hJ,hA,hB,G,hG,?_⟩
  filter_upwards [h] with N a ω hω
  exact ⟨a ω hω, Profiles.reduction S hp W E hr hx hx' hB (a ω hω)⟩

#print axioms quadraticReduction
end PolynomialWigner.Paper45
