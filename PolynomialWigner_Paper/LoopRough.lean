import PolynomialWigner_Paper.LoopPoint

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

omit [IsProbabilityMeasure μ] in
include S in
theorem gapMeasurable (hn : 0 < N) (w : ℂ) (hw : w.im ≠ 0)
    (v : Fin n → ℂ) (hv : ∀ j, (v j).im ≠ 0) :
    Measurable (loopGap P hp W E b L N w v) :=
  (sdMeasurable S hp W E hn w hw v hv).sub (measurable_const.mul
    (BourgadeHuang.measurable_loopIntegrand (measurable_scaledParticles L E b.sigma N)
      β b.center hw v hv))

include hr in
theorem gapRough (n : ℕ) (T : Set ℂ) (ht : IsCompact T) (hoff : ∀ w ∈ T, w.im ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ s : ℕ, ∀ᶠ N in atTop, ∀ w ∈ T, ∀ v : Fin n → ℂ, (∀ j, v j ∈ T) →
      ∀ ω, ‖loopGap P hp W E b L N w v ω‖ ≤ A*scaledEntryEnvelope N (W.entryTuple N ω)^s := by
  obtain ⟨A,_,ha,_,s,_,_,g⟩ := sdControl S hp W E hr n T ht hoff
    (by norm_num : (0:ℝ)<1/20) (by norm_num)
  obtain ⟨B,hb,h⟩ := compact_loopIntegrand_polynomial_bound (n:=n) β b.center ht hoff
  refine ⟨2*A+‖mode P b‖*B*2^(n+3),by positivity,s+(n+3),?_⟩
  filter_upwards [g,eventually_gt_atTop 0] with N a hn w hw v hv ω
  let Z := scaledEntryEnvelope N (W.entryTuple N ω)
  have hz : 1 ≤ Z := scaledEntryEnvelope_one_le hn _
  have he : (N:ℝ)+1 ≤ 2*Z := by linarith [show (N:ℝ) ≤ Z from natCast_le_scaledEntryEnvelope _]
  rw [add_mul]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · exact ((a w hw v hv).2.1 ω).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hz (Nat.le_add_right _ _)) (by positivity))
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (h _ _ w hw v hv) (norm_nonneg (mode P b))).trans
  have hi : ((N:ℝ)+1)^(n+3) ≤ 2^(n+3)*Z^(s+(n+3)) := by
    apply (pow_le_pow_left₀ (by positivity) he (n+3)).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (Nat.le_add_left _ _)) (by positivity)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hb) (norm_nonneg _)).trans_eq
    (by unfold Z; ring)

#print axioms gapRough
end PolynomialWigner.Paper45
