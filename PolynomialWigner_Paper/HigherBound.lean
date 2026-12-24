import PolynomialWigner_Paper.ObservableMoments

noncomputable section
open Filter MeasureTheory Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) (hr : ConditionR (S.fockSchurRealization hp).dysonData E)
set_option maxHeartbeats 1250000

include hr in
theorem pairEvent :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
    ∃ G : ℕ → Set Ω, HighProbability μ G ∧ ∀ N, ∀ ω ∈ G N,
      ∀ z w : ℂ, Pair E r 1 γ N z w →
      ∀ i, Point (invs (input P z w (W.entryTuple N ω)) i) (height z w) C := by
  obtain ⟨r,_,C,ha,_,hc,h⟩ := priorEvent S hp W E hr
  refine ⟨r,C,ha,hc,?_⟩
  intro γ hg hg'
  obtain ⟨G,hg0,hh⟩ := h γ hg hg'
  refine ⟨G,hg0,?_⟩
  rintro N ω hω z w ⟨hre,hz,h1,h2,he,hz',hw'⟩ i
  have ht := (hh N ω hω).2.2
  have hv : 0 < height z w := lt_min (abs_pos.mpr h1) (abs_pos.mpr h2)
  rw [input,W.hermitianMatricesFromEntries_entryTuple]
  cases i
  · exact (ht z hz (he.trans (min_le_left _ _)) hz').lower hv (min_le_left _ _)
  · exact (ht w (by rwa [← hre]) (he.trans (min_le_right _ _)) hw').lower hv (min_le_right _ _)

theorem maxPower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    max x y ^m ≤ x^m+y^m := by
  rcases le_total x y with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

include hr in
theorem higherBound :
    ∃ r : ℝ, 0 < r ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ M : ℝ, ∀ m n L : ℕ,
    ∃ H : ℝ, 0 ≤ H ∧ ∀ D : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ z w : ℂ, Pair E r 1 γ N z w → ∀ A B, ‖A‖ ≤ 1 → ‖B‖ ≤ M →
      ‖nonlinear W L (tests (N:=N) P z w A B m n)‖ ≤
        H * gainRate N (height z w) *
          (moment W P N z w A B (m+n) + psi N (height z w) ^ (m+n)) + ((N:ℝ)^D)⁻¹ := by
  obtain ⟨r,C,ha,_,h⟩ := pairEvent S hp W E hr
  refine ⟨r,ha,?_⟩
  intro γ hg hg' M m n L
  obtain ⟨G,hG,hpt⟩ := h γ hg hg'
  let M' := spectralCap P E r M
  let H := |channelCost W L * productCost P C M' L m n|
  obtain ⟨b,hb,s,hs⟩ := testsRough S hp M' L m n
  refine ⟨H,abs_nonneg _,?_⟩
  intro D
  have ht := uniformTail W hG (mul_nonneg (channelCost_nonneg W L) hb) (2+s) D
  filter_upwards [ht,eventually_gt_atTop 0] with N hu hn
  intro z w hzw A B hA hB
  have hpt' ω (hω : ω ∈ G N) := hpt N ω hω z w hzw
  rcases hzw with ⟨_,hz,h1,h2,hη,hz',hw'⟩
  let η := height z w
  have he : 0 < η := lt_min (abs_pos.mpr h1) (abs_pos.mpr h2)
  have hc := constantCap P M z hz hz'
  have hB' : ‖B‖ ≤ M' := hB.trans (le_max_left _ _)
  have hN := heightScale hn hg.le hη
  have hpol := hs N hn z w hN hz' hw' hc A B hA hB'
  let F := tests (N:=N) P z w A B m n
  have hf := genuineTests (N:=N) P z w (S.realizes hp) h1 h2 A B m n
  rw [← channelIntegral W L hf hpol]
  have hi := observablePowers W S hp hn hN hz' hw' hc hA hB' (m+n)
  have hi' := (hi.add (integrable_const (μ:=μ) (psi N η ^ (m+n)))).const_mul (H * gainRate N η)
  have hpsi : 0 ≤ psi N η := by unfold psi; positivity
  have hg0 : 0 ≤ gainRate N η := by unfold gainRate rho; positivity
  have hH : 0 ≤ H := abs_nonneg _
  have hh := hu _ ((continuousChannel W L hf).measurable.comp (W.measurable_entryTuple N))
    (fun ω => channelRough W L F _ hn hb (fun v q hq => hpol v q hq _))
    _ hi' (fun ω => by dsimp; positivity)
  have hh' : ∀ ω ∈ G N, ‖channel W L F (W.entryTuple N ω)‖ ≤
      H * gainRate N η * (‖Yobs W P N z w A B ω‖^(m+n) + psi N η^(m+n)) := by
    intro ω hω
    apply (channelPoint W P z w A B m n L _ hn
      (inputValid P z w (S.realizes hp) h1 h2 _) (hpt' ω hω) hN hA hB' hc).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hg0)
      (maxPower (norm_nonneg _) hpsi _) (by positivity) (mul_nonneg hH hg0)
  specialize hh hh'
  simp only [Pi.add_apply,integral_const_mul,integral_add hi (integrable_const _),
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hh
  exact hh

#print axioms higherBound
end PolynomialWigner.Paper45
