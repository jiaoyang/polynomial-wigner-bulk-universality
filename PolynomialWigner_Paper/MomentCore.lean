import PolynomialWigner_Paper.Absorb

noncomputable section
open Filter MeasureTheory Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) (hr : ConditionR (S.fockSchurRealization hp).dysonData E)
set_option maxHeartbeats 1500000

theorem closeStep (T U : ℂ) (C H x y a b e : ℝ) (j : ℕ) (hh : 0 ≤ H) (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hy : y ≤ x) (he : e ≤ x^(j+2))
    (ht : ‖T-U‖ ≤ H*y*(a+x^(j+1)) + 2*e)
    (hu : ‖U‖ ≤ C*(x*a+x^2*b)+e) :
    ‖T‖ ≤ C*(x*a+x^2*b) + H*x*(a+x^(j+1)) + 3*x^(j+2) := by
  have h0 := norm_add_le (T-U) U
  rw [sub_add_cancel] at h0
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hh)
    (by positivity : 0 ≤ a+x^(j+1))
  linarith only [h0,h1,ht,hu,he]

include hr in
theorem momentCore :
    ∃ r : ℝ, 0 < r ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ M : ℝ, ∀ j : ℕ,
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    ∀ z w : ℂ, Pair E r 1 γ N z w → ∀ A B, ‖A‖ ≤ 1 → ‖B‖ ≤ M →
      Integrable (fun ω => ‖Yobs W P N z w A B ω‖^(2*j)) μ ∧
      moment W P N z w A B (2*j) ≤ K * psi N (height z w) ^ (2*j) := by
  obtain ⟨r,ha,h⟩ := momentIdentity S hp W E hr
  obtain ⟨t,hb,ht⟩ := leadingMean S hp W E hr
  refine ⟨min r t,lt_min ha hb,?_⟩
  intro γ hg hg' M j
  cases j with
  | zero =>
    refine ⟨1,zero_lt_one,Eventually.of_forall ?_⟩
    intro N z w hz A B hA hB
    simp [moment]
  | succ j =>
    let D := 2*j+2
    obtain ⟨H,hH,hh⟩ := h γ hg hg' M j (j+1) D
    obtain ⟨C,hC,hc⟩ := ht γ hg hg' M j (j+1)
    refine ⟨closedCost C H (2*j),by unfold closedCost youngCost; positivity,?_⟩
    filter_upwards [hh,hc D,eventually_gt_atTop 0] with N h1 h2 hn
    intro z w hz A B hA hB
    have h3 := (h1 z w (hz.weaken (min_le_left _ _) le_rfl) A B hA hB).2
    have h4 := h2 z w (hz.weaken (min_le_right _ _) le_rfl) A B hA hB
    rcases hz with ⟨_,hz,hz0,hw0,hη,hz',hw'⟩
    have hi := observablePowers W S hp hn (heightScale hn hg.le hη) hz' hw'
      (constantCap P M z hz hz') hA (hB.trans (le_max_left _ _))
    have he : 0 < height z w := lt_min (abs_pos.mpr hz0) (abs_pos.mpr hw0)
    have hu : height z w ≤ 1 := (min_le_left _ _).trans hz'
    have hx : 0 ≤ psi N (height z w) := by unfold psi; positivity
    have hg0 := gainRate_le he hu N
    have had : 0 ≤ moment W P N z w A B (2*j+1) := integral_nonneg fun _ => by positivity
    have heb : ((N:ℝ)^D)⁻¹ ≤ psi N (height z w)^D := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) ((invN_le_gainRate _ he hu).trans hg0) D
    rw [show j+(j+1)=2*j+1 by omega] at h3 h4
    rw [Nat.add_sub_cancel] at h4
    have h5 := closeStep _ _ _ _ _ _ _ _ _ (2*j) hH hx had hg0 heb h3 h4
    rw [evenMean] at h5
    rw [show 2*(j+1)=2*j+2 by omega] at h5 ⊢
    exact ⟨hi _,absorbEven _ hi hx hC hH _ h5⟩

#print axioms momentCore
end PolynomialWigner.Paper45
