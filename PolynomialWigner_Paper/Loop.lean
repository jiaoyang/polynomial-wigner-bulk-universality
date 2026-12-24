import PolynomialWigner_Paper.LoopMean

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

include hr in
/-- Proposition 6.1. Any measurable enumeration of the roots gives the same
estimate. There are n auxiliary arguments and one distinguished argument. -/
theorem loopRate (hreal : β = .one → RealCoefficients p) :
    LoopRate μ β (scaledParticles L E b.sigma) b.center := by
  have hi := scaledParticles_hierarchyIntegrable L E b.sigma b.center
  refine ⟨hi,?_⟩
  intro n T ht hoff c hc hc'
  have hm : mode P b ≠ 0 := by
    have hp' : 0 < (mode P b).re := hr.1.2.1.2.2.1
    intro he
    rw [he] at hp'
    exact lt_irrefl _ hp'
  have hn := norm_pos_iff.mpr hm
  refine ⟨5/‖mode P b‖,by positivity,?_⟩
  filter_upwards [schwingerDyson S hp W E hr hreal n T ht hoff c (by linarith),
    gapMean S hp W E hr L hreal n T ht hoff c hc hc'] with N h g w hw v hv
  have hh := hi N n w (hoff _ hw) v (fun j => hoff _ (hv j))
  obtain ⟨ha,hb⟩ := h w hw v hv
  have he := g w hw v hv
  unfold loopGap at he
  rw [integral_sub ha (hh.const_mul _),integral_const_mul] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ hn,mul_comm _ ‖mode P b‖,← norm_mul]
  have aux (x y : ℂ) : ‖y‖ ≤ ‖x-y‖+‖x‖ := by
    have h := norm_sub_le x (x-y)
    rw [sub_sub_cancel,add_comm] at h
    exact h
  apply (aux (∫ ω, sdAt P hp W E b N w v ω ∂μ) _).trans
  exact (add_le_add he hb).trans_eq (by ring)

#print axioms loopRate
end PolynomialWigner.Paper45
