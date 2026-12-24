import PolynomialWigner_Paper.Persistence

/-! A single closed interval and height cutoff for the four perturbation estimates. -/
noncomputable section
namespace PolynomialWigner.Paper45
open Matrix Filter
open scoped Matrix ComplexOrder Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 900000
variable {k d : ℕ} {P : Pencil k d} {D : DysonData P} {b : BoundaryData d} {E : ℝ}

def upper (x η : ℝ) : ℂ := x + η * Complex.I

structure UniformControl (D : DysonData P) (E r h C L : ℝ) : Prop where
  radius : 0 < r
  height : 0 < h
  small : h ≤ 1
  bound : 0 < C
  stability : 0 < L
  regular : ∀ x, |x-E| ≤ r → ∃ b, PaperRegular D x b
  upperNorm : ∀ x, |x-E| ≤ r → ∀ η, 0 < η → ‖D.M (upper x η)‖ ≤ C
  vertical : ∀ x, |x-E| ≤ r → ∀ η, 0 < η →
    ‖D.M (upper x η) - dysonBoundaryValue D x‖ ≤ C^3 * η
  pairs : ∀ x, |x-E| ≤ r → ∀ η θ, 0 < η → η ≤ h → 0 < θ → θ ≤ h →
    Four P (D.M (upper x η)) (D.M (upper x θ)) L

theorem scalarPos (M : InternalMatrix d) (h : (hermitianImag M).PosDef) :
    0 < (M 0 0).im := by
  have h0 : (Pi.single 0 1 : Fin (d+1) → ℂ) ≠ 0 := by
    intro he
    simpa using congrFun he 0
  have he := h.2 _ h0
  rw [← Pi.single_star,star_one,Matrix.mulVec_single_one,single_dotProduct,one_mul,
    Matrix.transpose_apply] at he
  rw [← hermitianImag_diagonal_re]
  exact (Complex.pos_iff.mp he).1

theorem uniformControl (hreg : PaperRegular D E b) (hh : UpperHolomorphic D)
    (hp : ∀ z : ℂ, 0 < z.im → (hermitianImag (D.M z)).PosSemidef) :
    ∃ r h C L, UniformControl D E r h C L := by
  obtain ⟨δ,C,hδ,hC,hr⟩ := hreg.1.1
  obtain ⟨L,ρ,hL,hρ,hctrl⟩ := controlsAt hreg.1
  obtain ⟨τ,hτ,hpos⟩ := positiveNear hreg
  have he : |E-E| < δ := by simpa using hδ
  have ha := (boundaryAnalytic D hC hr hh he).continuousAt
  have heq := dysonBoundaryValue_eq_of_tendsto D E hreg.1.2.2
  have hd : Tendsto (dysonBoundaryValue D) (𝓝 E) (𝓝 b.plus) := heq ▸ ha
  obtain ⟨a,ha,hclose⟩ := Metric.eventually_nhds_iff.mp
    (hd.eventually (Metric.ball_mem_nhds _ (show 0 < min (ρ/2) τ by positivity)))
  let r := min δ a / 2
  let h := min 1 (ρ/(2*C^3))
  have hstrip (x) (hx : |x-E| ≤ r) : |x-E| < δ :=
    hx.trans_lt (by unfold r; linarith [min_le_left δ a,lt_min hδ ha])
  have hnear (x) (hx : |x-E| ≤ r) :
      ‖dysonBoundaryValue D x - b.plus‖ < ρ/2 ∧ ‖dysonBoundaryValue D x - b.plus‖ < τ := by
    have hx' : dist x E < a := by
      rw [Real.dist_eq]
      exact hx.trans_lt (by unfold r; linarith [min_le_right δ a,lt_min hδ ha])
    have hs := Metric.mem_ball.mp (hclose hx')
    rw [dist_eq_norm] at hs
    exact lt_min_iff.mp hs
  have hv (x) (hx : |x-E| ≤ r) (η) (hη : 0 < η) (hle : η ≤ h) :
      ‖D.M (upper x η) - b.plus‖ < ρ := by
    have hη' := (le_div_iff₀ (show 0 < 2*C^3 by positivity)).mp (hle.trans (min_le_right _ _))
    have hh' : ‖D.M (upper x η) - dysonBoundaryValue D x‖ ≤ C^3*η :=
      verticalBound D hC hr hh (hstrip x hx) η hη
    apply (norm_sub_le_norm_sub_add_norm_sub _ (dysonBoundaryValue D x) _).trans_lt
    linarith [(hnear x hx).1]
  refine ⟨r,h,C,L,by unfold r; positivity,by unfold h; positivity,min_le_left _ _,hC,hL,?_,?_,
    fun x hx => verticalBound D hC hr hh (hstrip x hx),?_⟩
  · intro x hx
    have hxR := stripRegular D hC hr (hstrip x hx)
    have hp' := conditionR_boundaryValue_posSemidef D x hxR hh hp
    have hpd := hpos _ (hnear x hx).2 hp'
    let c := boundaryDataOfMatrix _ hp' (scalarPos _ hpd)
    have hc : c.plus = dysonBoundaryValue D x := boundaryDataOfMatrix_plus _ _ _
    refine ⟨c,regularFromControl (C:=L) hxR ?_ hpd ?_⟩
    · rw [hc]
      exact conditionR_tendsto_boundaryValue D x hxR hh
    · rw [hc]
      exact hctrl _ _ ((hnear x hx).1.trans (by linarith)) ((hnear x hx).1.trans (by linarith))
  · intro x hx η hη
    exact (hr (upper x η) (by simpa [upper] using hstrip x hx) (by simpa [upper] using hη)).1
  · intro x hx η θ hη hη' hθ hθ'
    exact hctrl _ _ (hv x hx η hη hη') (hv x hx θ hθ hθ')

#print axioms uniformControl
end PolynomialWigner.Paper45
