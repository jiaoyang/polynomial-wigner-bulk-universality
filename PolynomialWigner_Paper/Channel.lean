import PolynomialWigner_Paper.SiteActual
import PolynomialWigner.CumulantChannelMoments

noncomputable section
open Matrix MeasureTheory
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N d k : ℕ} {η C M : ℝ} {β : Beta} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (W : WignerInput k β Ω μ)
set_option maxHeartbeats 1050000

def gainRate (N : ℕ) (η : ℝ) := rho N η / Real.sqrt η

theorem SiteBound.cumulant {f : Upper N → ℂ} {b : ℝ} {n : ℕ}
    (h : SiteBound η n 1 b f) (hn : 2 ≤ n) (hN : 0 < N) (he : 0 < η) (hu : η ≤ 1) :
    (Real.sqrt N)⁻¹^(n+1) * ∑ j, ‖f j‖ ≤ b / Real.sqrt η := by
  have hb := h.pos
  have h' : 0 < (N:ℝ) := by positivity
  have hr := Real.sq_sqrt h'.le
  by_cases hl : n=2
  · subst n
    apply (mul_le_mul_of_nonneg_left (h.gain le_rfl rfl) (by positivity)).trans_eq
    unfold siteGain
    rw [Real.sqrt_div h'.le]
    field_simp
    rw [pow_succ,hr]
    ring
  have hm := pow_le_pow_of_le_one (inverse_sqrt_entry_scale N hN).1
    (inverse_sqrt_entry_scale N hN).2 (show 4 ≤ n+1 by omega)
  apply (mul_le_mul hm h.all (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans
  rw [inv_pow,show (Real.sqrt N)^4 = (N:ℝ)^2 by rw [show 4=2*2 by rfl,pow_mul,hr],
    inv_mul_cancel_left₀ (by positivity)]
  exact le_div_self hb (by positivity) (Real.sqrt_le_one.mpr hu)

theorem gainRate_le (he : 0 < η) (hu : η ≤ 1) (N : ℕ) : gainRate N η ≤ psi N η := by
  unfold psi gainRate rho
  by_cases h0 : N = 0
  · simp [h0]
  have hn : 0 < (N:ℝ) := by positivity
  field_simp
  have h : η ≤ Real.sqrt η := by
    rw [Real.le_sqrt he.le he.le]
    nlinarith
  apply one_div_le_one_div_of_le (by positivity)
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

def channel (L : ℕ) (F : Family k N) (x : Config k N) :=
  ∑ v : Coord k N, ∑ q ∈ cumulantNonlinearOrders L,
    W.entryCumulantCoefficient N v.1 v.2 q * F v q x

def channelCost (L : ℕ) :=
  ∑ q ∈ cumulantNonlinearOrders L, ∑ _ : Fin k, ∑ _ : Bool, W.entryCumulantBudget q

theorem channelCost_nonneg (L : ℕ) : 0 ≤ channelCost W L :=
  Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => W.entryCumulantBudget_nonneg q

theorem channelLe (L : ℕ) (F : Family k N) (x : Config k N) (hN : 0 < N)
    {b : ℝ} (h : ∀ q ∈ cumulantNonlinearOrders L, ∀ a : Fin k, ∀ s : Bool,
    (Real.sqrt N)⁻¹^(q.1+q.2+1) * ∑ j : Upper N, ‖F ((a,j),s) q x‖ ≤ b) :
    ‖channel W L F x‖ ≤ channelCost W L * b := by
  unfold channel channelCost
  rw [Finset.sum_comm,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Fintype.sum_prod_type]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.sum_comm,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro s _
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (h q hq a s) (W.entryCumulantBudget_nonneg q))
  rw [← mul_assoc,mul_comm (W.entryCumulantBudget q),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (W.entryCumulantCoefficient_bound _ hN _ _ _) (norm_nonneg _)

theorem nonlinearData {L : ℕ} {q : ℕ × ℕ} (hq : q ∈ cumulantNonlinearOrders L) :
    q ∈ cumulantRectangle (L,L) ∧ q.1+q.2 ≤ L ∧ 2 ≤ q.1+q.2 := by
  simp only [cumulantNonlinearOrders,cumulantTotalOrders,Finset.mem_filter] at hq
  exact ⟨hq.1.1,hq.1.2,hq.2⟩

#print axioms channelLe
end PolynomialWigner.Paper45
