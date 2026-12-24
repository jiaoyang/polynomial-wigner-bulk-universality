import PolynomialWigner.ActualMomentEvent
import PolynomialWigner.HighMoment

/-! The actual integrated high-moment inequality and its Young absorption. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Passing from the exact complex energy identity to the sum of channel
norms does not lose a physical-dimension factor. -/
theorem real_energy_balance_le {n : ℕ} (a b : ℝ) (u v w e : Fin n → ℂ)
    (h : ((a-b : ℝ) : ℂ) = (∑ i, u i)+(∑ i, v i)+(∑ i, w i)+∑ i, e i) :
    a ≤ b+∑ i, (‖u i‖+‖v i‖+‖w i‖+‖e i‖) := by
  have hh : a-b ≤ ‖(∑ i, u i)+(∑ i, v i)+(∑ i, w i)+∑ i, e i‖ := by
    rw [←h]
    exact Complex.re_le_norm ((a-b : ℝ) : ℂ)
  have hn : ‖(∑ i, u i)+(∑ i, v i)+(∑ i, w i)+∑ i, e i‖ ≤
      (∑ i, ‖u i‖)+(∑ i, ‖v i‖)+(∑ i, ‖w i‖)+∑ i, ‖e i‖ := by
    calc
      _ ≤ ‖(∑ i, u i)+(∑ i, v i)+(∑ i, w i)‖+‖∑ i, e i‖ := norm_add_le _ _
      _ ≤ (‖(∑ i, u i)+(∑ i, v i)‖+‖∑ i, w i‖)+‖∑ i, e i‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ((‖∑ i, u i‖+‖∑ i, v i‖)+‖∑ i, w i‖)+‖∑ i, e i‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by gcongr <;> exact norm_sum_le _ _
  simp only [Finset.sum_add_distrib]
  linarith

namespace ActualMomentEvent
variable {k d n m R : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {W : WignerInput k β Ω μ} {P : Pencil k d} {T : ℕ → Fin n → TwoResolventTraceData d}
variable (H : ActualMomentEvent W P T m R)

def totalLeading (N : ℕ) := ∑ i, H.leading N i
def totalLower (N : ℕ) := 1+∑ i, (H.lowerSource N i+H.second N i+H.higherLower N)
def totalHalf (N : ℕ) := ∑ i, (H.halfSource N i+H.higherHalf N)

/-- Equation (3.60) for the genuine resolvent trace energy. All cumulant
identities, differentiated tests, source estimates, expectation bounds,
exceptional-event removal and Taylor errors have been composed. The sole
inputs are the explicit undifferentiated original-event packet. -/
theorem integrated_moment_inequality [IsProbabilityMeasure μ] (p : NCPolynomial k) (hP : P.Realizes p) :
    ∀ᶠ N in atTop,
      (∫ ω, H.energy N ω^(2*m+2) ∂μ) ≤
      H.totalLeading N*(∫ ω, H.energy N ω^(2*m+2) ∂μ)+
      H.totalLower N*(∫ ω, H.energy N ω^(2*m+1) ∂μ)+
      H.totalHalf N*(∫ ω, H.energy N ω^((2*m+1 : ℕ)+(1/2 : ℝ)) ∂μ)+
      4*n*((N : ℝ)^R)⁻¹ := by
  filter_upwards [eventually_all.mpr (H.source_expectation p hP),
    eventually_all.mpr (H.second_expectation p hP),
    eventually_all.mpr (H.higher_expectation p hP),
    eventually_all.mpr (H.remainder_bound p hP),eventually_ge_atTop 1] with N hE hD hH hR hN
  have hNpos : 0 < N := by omega
  have he := W.integral_actualProjectedMoment_energy P p hP (T N) m H.truncation
    (H.functionalMap N) (H.rough_polynomial N hNpos)
  have hb := real_energy_balance_le _ _ _ _ _ _ he
  have hi (j : ℕ) : Integrable (fun ω => H.energy N ω^j) μ := by
    simpa only [Real.rpow_natCast] using W.integrable_actualTraceSize_rpow P p hP (T N)
      (H.rough_polynomial N hNpos) (j : ℝ) (Nat.cast_nonneg j)
  have hlow : (∫ ω, H.energy N ω^(2*m) ∂μ) ≤ ∫ ω, H.energy N ω^(2*m+1) ∂μ :=
    integral_mono (hi _) (hi _) (fun ω => pow_le_pow_right₀ (one_le_regularTraceSize _) (by omega))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
    add_le_add (add_le_add (add_le_add (hE i) (hD i)) (hH i)) (hR i))
  have hbound := hb.trans (add_le_add hlow hsum)
  apply hbound.trans_eq
  simp only [totalLeading,totalLower,totalHalf,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.sum_mul]
  ring

/-- The assembled lower-power coefficient is nonnegative by its concrete
finite formula. -/
theorem totalLower_nonneg (N : ℕ) : 0 ≤ H.totalLower N := by
  rcases H.nonneg with ⟨_hC,hK,_hCB,_hP,_hM,hCG,hCY,hCT,hV,hA⟩
  have hε := H.epsilon_nonneg N
  have hB := H.B_nonneg N
  have hη := H.eta_pos N
  have hκ₁ := W.entryCumulantBudget_nonneg (1,0)
  have hκ₂ := W.entryCumulantBudget_nonneg (0,1)
  unfold totalLower
  apply add_nonneg zero_le_one
  apply Finset.sum_nonneg
  intro i _
  have hc := nonlinearCutConstant_nonneg m n H.truncation (H.Ccut N)
    (zero_le_one.trans (H.cut_budget N i).one)
  dsimp only [lowerSource,second,higherLower,leading,WignerInput.projectedSourceLeading]
  positivity

/-- The half-order coefficient is nonnegative by its concrete finite formula. -/
theorem totalHalf_nonneg (N : ℕ) : 0 ≤ H.totalHalf N := by
  rcases H.nonneg with ⟨_hC,_hK,_hCB,_hP,_hM,hCG,hCY,_hCT,hV,_hA⟩
  have hη := H.eta_pos N
  unfold totalHalf
  apply Finset.sum_nonneg
  intro i _
  have hc := nonlinearCutConstant_nonneg m n H.truncation (H.Ccut N)
    (zero_le_one.trans (H.cut_budget N i).one)
  dsimp only [halfSource,higherHalf]
  positivity

/-- The finite sum of all Taylor and exceptional errors vanishes. -/
theorem error_eventually_le_one (hR : 0 < R) :
    ∀ᶠ N : ℕ in atTop, 4*n*((N : ℝ)^R)⁻¹ ≤ 1 := by
  filter_upwards [eventually_ge_atTop (max 1 (4*n))] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_left 1 (4*n)).trans hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hn : (4 : ℝ)*n ≤ N := by exact_mod_cast (le_max_right 1 (4*n)).trans hN
  have hp : (N : ℝ) ≤ (N : ℝ)^R := by
    simpa only [pow_one] using pow_le_pow_right₀ hN1 (show 1 ≤ R by omega)
  exact (mul_inv_le_iff₀ (pow_pos hNpos R)).mpr (by simpa using hn.trans hp)

/-- Fractional moments and the Young step for the actual energy require no
additional analytic or probabilistic hypotheses. -/
theorem moment_absorption [IsProbabilityMeasure μ] (p : NCPolynomial k) (hP : P.Realizes p)
    (hleading : ∀ᶠ N in atTop, H.totalLeading N ≤ 1/2)
    (hR : 0 < R) :
    ∀ᶠ N in atTop,
      (∫ ω, H.energy N ω^(2*m+2) ∂μ) ≤
        (4*(H.totalLower N+H.totalHalf N)+1)^((2*(2*m+2) : ℕ) : ℝ)+4 := by
  filter_upwards [H.integrated_moment_inequality p hP,hleading,error_eventually_le_one (n := n) hR,eventually_ge_atTop 1]
    with N hN hlead herr hpos
  have hNpos : 0 < N := by omega
  have hi (q : ℝ) (hq : 0 ≤ q) : Integrable (fun ω => H.energy N ω^q) μ :=
    W.integrable_actualTraceSize_rpow P p hP (T N) (H.rough_polynomial N hNpos) q hq
  have h₁ : ((2*m+2 : ℕ) : ℝ)-1 = ((2*m+1 : ℕ) : ℝ) := by push_cast; ring
  have h₂ : ((2*m+2 : ℕ) : ℝ)-1/2 = ((2*m+1 : ℕ) : ℝ)+(1/2 : ℝ) := by push_cast; ring
  have hp : (1 : ℝ) ≤ ((2*m+2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*m+2)
  have hh := high_moment_absorption_full (μ := μ) (Z := H.energy N)
    (fun ω => one_le_regularTraceSize _) hp hlead (H.totalLower_nonneg N) (H.totalHalf_nonneg N) herr
    (hi _ (by positivity)) (hi _ (by rw [h₁]; positivity)) (hi _ (by rw [h₂]; positivity)) ?_
  · simpa only [Real.rpow_natCast,Nat.cast_mul,h₁,h₂] using hh
  · simpa only [h₁,h₂,Real.rpow_natCast] using hN

end ActualMomentEvent
end PolynomialWigner
