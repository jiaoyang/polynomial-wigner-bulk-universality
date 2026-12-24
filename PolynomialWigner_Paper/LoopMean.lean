import PolynomialWigner_Paper.LoopRough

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

variable {n : ℕ} (L : SpectralRealization W p)

theorem lossMean {A ξ : ℝ} {Y : Ω → ℝ} (hn : 0 < N) (hx : 0 < ξ)
    (hi : Integrable Y μ) (h : (∫ ω, Y ω ∂μ) ≤ A*(N:ℝ)^(-(1:ℝ)/5+ξ)) :
    Integrable (fun ω => loopLoss N (Y ω)) μ ∧
    (∫ ω, loopLoss N (Y ω) ∂μ) ≤ (A+1)*(N:ℝ)^(-(1:ℝ)/10+ξ) := by
  have ht := hi.const_mul ((N:ℝ)^((1:ℝ)/10))
  unfold loopLoss
  refine ⟨ht.add (integrable_const _),?_⟩
  rw [integral_add ht (integrable_const _),integral_const,show μ.real Set.univ = 1 by simp,one_smul,
    integral_const_mul,add_mul,one_mul]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N:ℝ)^((1:ℝ)/10))).trans_eq
    rw [mul_left_comm,←Real.rpow_add (by positivity : 0 < (N:ℝ))]
    congr 2
    ring
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_add_of_nonneg_right hx.le)

include hr in
theorem gapMean (hreal : β = .one → RealCoefficients p) (n : ℕ)
    (T : Set ℂ) (ht : IsCompact T) (hoff : ∀ w ∈ T, w.im ≠ 0)
    (c : ℝ) (hc : 0 < c) (hc' : c < 1/10) :
    ∀ᶠ N in atTop, ∀ w ∈ T, ∀ v : Fin n → ℂ, (∀ j, v j ∈ T) →
      ‖∫ ω, loopGap P hp W E b L N w v ω ∂μ‖ ≤ 2*(N:ℝ)^(-c) := by
  let ξ := (1/10-c)/(2*((n:ℝ)+3))
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have hx : 0 < ξ := div_pos (by linarith) (by positivity)
  have hx' : ξ < 1/10 := (div_lt_iff₀ (by positivity : 0 < 2*((n:ℝ)+3))).mpr (by linarith)
  have he : ((n:ℝ)+2)*ξ+(-(1:ℝ)/10+ξ) < -c := by
    have hp : ξ*(2*((n:ℝ)+3)) = 1/10-c := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨R,C,M,D,H,K,_,hC,hM,_,G,hG,h⟩ := corrections S hp W E hr hreal T ht hoff hx hx'
  obtain ⟨hi,hque⟩ := weakQUE S hp W E hr
  obtain ⟨A,ha,hY⟩ := hque ξ hx
  obtain ⟨B,hb,s,hB⟩ := gapRough S hp W E hr L n T ht hoff
  let U := 1+scalarCost b (descentCost (Fintype.card κ) M C)
  let Z := gapPrice n H K U
  have hz : 0 ≤ Z := by
    have := scalarCostPos b hM hC
    unfold Z gapPrice U
    positivity
  filter_upwards [uniformTail W hG hb s 1,h,hB,growPower he (Z*(A+1)),eventually_gt_atTop 0]
    with N tail g hN hs hn w hw v hv
  let Y := actualError S hp W E b.P N
  let J := Z*(N:ℝ)^(((n:ℝ)+2)*ξ)
  have hj : 0 ≤ J := by unfold J; positivity
  obtain ⟨h1,h2⟩ := lossMean hn hx (hi N) (hY N hn)
  have hg (ω : Ω) (hω : ω ∈ G N) :
      ‖loopGap P hp W E b L N w v ω‖ ≤ J*loopLoss N (Y ω) := by
    obtain ⟨a,e,f⟩ := g ω hω
    exact loopPoint S hp W E L hC hM hx a e f w hw v hv
  have ht' := tail _ (gapMeasurable S hp W E L hn w (hoff _ hw) v (fun j => hoff _ (hv j)))
    (hN w hw v hv) _ (h1.const_mul J) (fun ω => mul_nonneg hj (lossNonneg
      (actualError_nonneg S hp W E b.P N ω) _)) hg
  rw [integral_const_mul,pow_one] at ht'
  apply ht'.trans
  rw [two_mul]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left h2 hj).trans
    apply le_trans _ hs
    rw [Real.rpow_add (by positivity : 0 < (N:ℝ)) (((n:ℝ)+2)*ξ)]
    unfold J
    exact le_of_eq (by ring)
  rw [←Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

#print axioms gapMean
end PolynomialWigner.Paper45
