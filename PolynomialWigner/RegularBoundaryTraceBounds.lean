import PolynomialWigner.DysonIFT
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Quantitative scalar boundary consequences of regularity. The linear
boundary error and uniform derivative bound are derived from the analytic
Dyson continuations, rather than assumed as extra local-law estimates. -/
noncomputable section
open scoped Topology BigOperators
open Filter Set
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- A genuine analytic boundary germ yields linear error and derivative bounds
for a physical function agreeing with it on an open side of the boundary. -/
theorem analytic_germ_side_bounds {f F : ℂ → ℂ} {z₀ : ℂ} {U : Set ℂ}
    (hF : AnalyticAt ℂ F z₀) (hU : IsOpen U)
    (heq : ∀ᶠ z in nhds z₀, z ∈ U → f z = F z) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ z : ℂ, ‖z-z₀‖ < δ → z ∈ U →
      AnalyticAt ℂ f z ∧ ‖f z-F z₀‖ ≤ C*‖z-z₀‖ ∧ ‖deriv f z‖ ≤ C := by
  obtain ⟨c,hc,hlin⟩ := hF.differentiableAt.isBigO_sub.exists_pos
  let C := c+‖deriv F z₀‖+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hderiv : ∀ᶠ z in nhds z₀, ‖deriv F z‖ < ‖deriv F z₀‖+1 :=
    hF.deriv.continuousAt.norm.tendsto.eventually_lt_const (lt_add_one _)
  have hb : ∀ᶠ z in nhds z₀, z ∈ U →
      AnalyticAt ℂ f z ∧ ‖f z-F z₀‖ ≤ C*‖z-z₀‖ ∧ ‖deriv f z‖ ≤ C := by
    filter_upwards [hlin.bound,hF.eventually_analyticAt,hderiv,heq.eventually_nhds] with z hz ha hd he
    intro hzU
    have hlocal : f =ᶠ[nhds z] F := by
      filter_upwards [he,hU.mem_nhds hzU] with w hw hwU
      exact hw hwU
    refine ⟨ha.congr hlocal.symm,?_,?_⟩
    · rw [hlocal.eq_of_nhds]
      exact hz.trans (mul_le_mul_of_nonneg_right
        (show c ≤ C by dsimp [C]; linarith [norm_nonneg (deriv F z₀)]) (norm_nonneg _))
    · rw [hlocal.deriv_eq]
      exact hd.le.trans (show ‖deriv F z₀‖+1 ≤ C by dsimp [C]; linarith)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨δ,C,hδ,hC,fun z hz => hball ?_⟩
  simpa only [Metric.mem_ball,dist_eq_norm] using hz

/-- Taking the trace after multiplication by a fixed internal matrix is a
continuous complex-linear functional in the entrywise matrix norm. -/
def internalTraceLeftCLM {d : ℕ} (B : InternalMatrix d) : InternalMatrix d →L[ℂ] ℂ :=
  ((Matrix.traceLinearMap (Fin (d+1)) ℂ ℂ).comp (LinearMap.mulLeft ℂ B)).toContinuousLinearMap

@[simp] theorem internalTraceLeftCLM_apply {d : ℕ} (B T : InternalMatrix d) :
    internalTraceLeftCLM B T = Matrix.trace (B*T) := rfl

/-- Regular boundary values control the scalar physical trace on both half
balls, including its actual complex derivative and local holomorphy. -/
theorem regular_boundary_trace_bounds {k d : ℕ} {L : Pencil k d}
    (D : DysonData L) (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b)
    (hHol : UpperHolomorphic D) (B : InternalMatrix d) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ z : ℂ, ‖z-(E:ℂ)‖ < δ →
      (0 < z.im → AnalyticAt ℂ (fun w => Matrix.trace (B*D.M w)) z ∧
        ‖Matrix.trace (B*D.M z)-Matrix.trace (B*b.plus)‖ ≤ C*‖z-(E:ℂ)‖ ∧
        ‖deriv (fun w => Matrix.trace (B*D.M w)) z‖ ≤ C) ∧
      (z.im < 0 → AnalyticAt ℂ (fun w => Matrix.trace (B*D.M w)) z ∧
        ‖Matrix.trace (B*D.M z)-Matrix.trace (B*b.minus)‖ ≤ C*‖z-(E:ℂ)‖ ∧
        ‖deriv (fun w => Matrix.trace (B*D.M w)) z‖ ≤ C) := by
  obtain ⟨⟨Fp,Fm,hp,hm,hpE,hmE,hpa,hma⟩,_,_⟩ :=
    boundary_analyticity_and_density_direction D E b hR.1 hHol hR.2.2
  have hsp : AnalyticAt ℂ (fun z => Matrix.trace (B*Fp z)) E :=
    (internalTraceLeftCLM B).analyticAt _ |>.comp hp
  have hsm : AnalyticAt ℂ (fun z => Matrix.trace (B*Fm z)) E :=
    (internalTraceLeftCLM B).analyticAt _ |>.comp hm
  have hpa' : ∀ᶠ z in nhds (E:ℂ), 0 < z.im → Matrix.trace (B*D.M z) = Matrix.trace (B*Fp z) :=
    hpa.mono (fun z hz hzi => by rw [hz hzi])
  have hma' : ∀ᶠ z in nhds (E:ℂ), z.im < 0 → Matrix.trace (B*D.M z) = Matrix.trace (B*Fm z) :=
    hma.mono (fun z hz hzi => by rw [hz hzi])
  obtain ⟨δp,Cp,hδp,hCp,hbp⟩ := analytic_germ_side_bounds hsp
    (isOpen_lt continuous_const Complex.continuous_im) hpa'
  obtain ⟨δm,Cm,hδm,hCm,hbm⟩ := analytic_germ_side_bounds hsm
    (isOpen_lt Complex.continuous_im continuous_const) hma'
  refine ⟨min δp δm,Cp+Cm,lt_min hδp hδm,add_pos hCp hCm,fun z hz => ?_⟩
  constructor
  · intro hzi
    obtain ⟨ha,hb,hd⟩ := hbp z (hz.trans_le (min_le_left _ _)) hzi
    rw [hpE] at hb
    exact ⟨ha,hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCm.le) (norm_nonneg _)),
      hd.trans (le_add_of_nonneg_right hCm.le)⟩
  · intro hzi
    obtain ⟨ha,hb,hd⟩ := hbm z (hz.trans_le (min_le_right _ _)) hzi
    rw [hmE] at hb
    exact ⟨ha,hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCp.le) (norm_nonneg _)),
      hd.trans (le_add_of_nonneg_left hCp.le)⟩

/-- The vertical upper and lower traces approach their regular boundary values
with order-η error and uniformly bounded complex derivatives. -/
theorem regular_boundary_trace_vertical_bounds {k d : ℕ} {L : Pencil k d}
    (D : DysonData L) (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b)
    (hHol : UpperHolomorphic D) (B : InternalMatrix d) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ η : ℝ, 0 < η → η < δ →
      (AnalyticAt ℂ (fun w => Matrix.trace (B*D.M w)) ((E:ℂ)+(η:ℂ)*Complex.I) ∧
        ‖Matrix.trace (B*D.M ((E:ℂ)+(η:ℂ)*Complex.I))-Matrix.trace (B*b.plus)‖ ≤ C*η ∧
        ‖deriv (fun w => Matrix.trace (B*D.M w)) ((E:ℂ)+(η:ℂ)*Complex.I)‖ ≤ C) ∧
      (AnalyticAt ℂ (fun w => Matrix.trace (B*D.M w)) ((E:ℂ)-(η:ℂ)*Complex.I) ∧
        ‖Matrix.trace (B*D.M ((E:ℂ)-(η:ℂ)*Complex.I))-Matrix.trace (B*b.minus)‖ ≤ C*η ∧
        ‖deriv (fun w => Matrix.trace (B*D.M w)) ((E:ℂ)-(η:ℂ)*Complex.I)‖ ≤ C) := by
  obtain ⟨δ,C,hδ,hC,hb⟩ := regular_boundary_trace_bounds D E b hR hHol B
  refine ⟨δ,C,hδ,hC,fun η hη hηδ => ?_⟩
  have hp : ‖((E:ℂ)+(η:ℂ)*Complex.I)-(E:ℂ)‖ = η := by
    simp [norm_mul,abs_of_pos hη]
  have hm : ‖((E:ℂ)-(η:ℂ)*Complex.I)-(E:ℂ)‖ = η := by
    rw [sub_sub_cancel_left, norm_neg]
    simp [norm_mul,abs_of_pos hη]
  have hbp := (hb _ (hp ▸ hηδ)).1 (by simpa using hη)
  have hbm := (hb _ (hm ▸ hηδ)).2 (by simpa using neg_neg_of_pos hη)
  exact ⟨by simpa only [hp] using hbp,by simpa only [hm] using hbm⟩

end PolynomialWigner
