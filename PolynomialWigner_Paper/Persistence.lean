import PolynomialWigner_Paper.TraceStability

/-! Simultaneous perturbation of all four sign pairs, and persistence of (S). -/
noncomputable section
namespace PolynomialWigner.Paper45
open Matrix Filter
open scoped Matrix ComplexOrder Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000
variable {k d : ℕ} {P : Pencil k d} {D : DysonData P} {b : BoundaryData d} {E : ℝ}

theorem Control.mono {M N : InternalMatrix d} {a : ℂ} {C L : ℝ} (h : Control P M N a C)
    (hl : C ≤ L) : Control P M N a L :=
  fun T => (h T).trans (mul_le_mul_of_nonneg_right hl (add_nonneg (norm_nonneg _) (norm_nonneg _)))

def Four (P : Pencil k d) (M N : InternalMatrix d) (C : ℝ) :=
  Control P M N 0 C ∧ Control P Mᴴ Nᴴ 0 C ∧ Control P M Nᴴ 1 C ∧ Control P Mᴴ N 1 C

theorem controlsAt (h : RegularAt D E b) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ M N : InternalMatrix d,
      ‖M - b.plus‖ < ρ → ‖N - b.plus‖ < ρ → Four P M N C := by
  obtain ⟨r,hr,hs⟩ := conditionR_boundary_stable D E h.1 h.2.2
  obtain ⟨u,hu,h₁⟩ := controlSame _ hs
  obtain ⟨v,hv,h₂⟩ := controlSame _ (stableWithBound_adjoint P b.plus hs)
  obtain ⟨s,hs,h₃⟩ := controlMixed _ _ b h.2.1.1
  obtain ⟨t,ht,h₄⟩ := controlMixed _ _ b h.2.1.2.1
  rw [← b.plus_adjoint] at h₃ h₄
  let C := max (max u v) (max s t)
  have hf : ∀ᶠ p : InternalMatrix d × InternalMatrix d in 𝓝 (b.plus,b.plus),
      Four P p.1 p.2 C := by
    have ha : Continuous (fun p : InternalMatrix d × InternalMatrix d => (p.1ᴴ,p.2ᴴ)) :=
      continuous_fst.matrix_conjTranspose.prodMk continuous_snd.matrix_conjTranspose
    have hb : Continuous (fun p : InternalMatrix d × InternalMatrix d => (p.1,p.2ᴴ)) :=
      continuous_fst.prodMk continuous_snd.matrix_conjTranspose
    have hc : Continuous (fun p : InternalMatrix d × InternalMatrix d => (p.1ᴴ,p.2)) :=
      continuous_fst.matrix_conjTranspose.prodMk continuous_snd
    filter_upwards [h₁,(ha.tendsto _).eventually h₂,(hb.tendsto _).eventually h₃,
      (hc.tendsto _).eventually h₄] with p h1 h2 h3 h4
    exact ⟨h1.mono (by unfold C; exact le_max_of_le_left (le_max_left _ _)),
      h2.mono (by unfold C; exact le_max_of_le_left (le_max_right _ _)),
      h3.mono (by unfold C; exact le_max_of_le_right (le_max_left _ _)),
      h4.mono (by unfold C; exact le_max_of_le_right (le_max_right _ _))⟩
  obtain ⟨ρ,hρ,hb⟩ := Metric.eventually_nhds_iff.mp hf
  refine ⟨C,ρ,by unfold C; positivity,hρ,fun M N hm hn => hb (y:=(M,N)) ?_⟩
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  exact max_lt hm hn

theorem imagPlus (b : BoundaryData d) : hermitianImag b.plus = b.P := by
  rw [hermitianImag,b.plus_adjoint,b.jump,inv_smul_smul₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]

theorem regularFromControl {x : ℝ} {C : ℝ} (hr : ConditionR D x)
    (hl : Tendsto (fun η : ℝ => D.M ((x:ℂ) + η * Complex.I)) (𝓝[>] 0) (𝓝 b.plus))
    (hpd : b.P.PosDef) (h : Four P b.plus b.plus C) : PaperRegular D x b := by
  obtain ⟨_,_,h₁,h₂⟩ := h
  rw [b.plus_adjoint] at h₁ h₂
  obtain ⟨hf,hg⟩ := boundary_density_fixed P x b (boundaryDyson_of_tendsto P D x b hl)
  have hn : b.P 0 0 ≠ 0 := fun hz => by simpa [hz] using b.sigma_pos
  have hne : ∃ r, P.K r ≠ 0 := by
    by_contra! hz
    apply b.density_ne_zero
    simpa [Pencil.variance,hz] using hf
  have ht : 0 < trace (P.variance b.P * b.P) := by
    simpa only [Pencil.variance,Finset.sum_mul,Matrix.trace_sum] using
      mixed_trace_sum_pos P.K b.P P.hermitian hpd hne
  exact ⟨⟨hr,⟨kernelPersistence _ _ _ h₁ (sub_eq_zero.mpr hf) hn,
    kernelPersistence _ _ _ h₂ (sub_eq_zero.mpr hg) hn,
    (Complex.pos_iff.mp ht).1,(Complex.pos_iff.mp ht).2.symm⟩,hl⟩,hpd⟩

theorem positiveNear (h : PaperRegular D E b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ M : InternalMatrix d, ‖M - b.plus‖ < ρ →
      (hermitianImag M).PosSemidef → (hermitianImag M).PosDef := by
  have hc : Continuous (fun M : InternalMatrix d => (hermitianImag M).det) :=
    continuous_hermitianImag.matrix_det
  have hn : (hermitianImag b.plus).det ≠ 0 := by rw [imagPlus]; exact h.2.det_pos.ne'
  obtain ⟨ρ,hρ,he⟩ := Metric.eventually_nhds_iff.mp ((hc.tendsto b.plus).eventually
    (eventually_ne_nhds hn))
  refine ⟨ρ,hρ,fun M hm hp => ⟨hp.1,?_⟩⟩
  intro x hx
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (hermitianImag M)).mpr (isUnit_iff_ne_zero.mpr
      (he (by rw [dist_eq_norm]; exact hm))))
  refine lt_of_le_of_ne (hp.2 x) ?_
  intro e
  exact hx (hi (((hp.dotProduct_mulVec_zero_iff x).mp e.symm).trans (Matrix.mulVec_zero _).symm))

#print axioms controlsAt
#print axioms regularFromControl
#print axioms positiveNear
end PolynomialWigner.Paper45
