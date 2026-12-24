import PolynomialWigner_Paper.LeadingMean

noncomputable section
open MeasureTheory
namespace PolynomialWigner.Paper45
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
set_option maxHeartbeats 1000000

def youngCost (C : ℝ) (j : ℕ) := 4*C*(1+4*C)^j

theorem scaledYoung {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ C)
    (j r : ℕ) (hr : 1 ≤ r) :
    4*C*x^r*y^j ≤ youngCost C j * x^(j+r) + y^(j+r) := by
  let R := 1+4*C
  have hR : 1 ≤ R := by unfold R; linarith
  rcases le_total y (R*x) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h j)
      (by positivity : 0 ≤ 4*C*x^r)).trans_eq (by unfold R youngCost; rw [mul_pow,pow_add]; ring)
  apply le_add_of_nonneg_of_le (by unfold youngCost; positivity)
  have hh : 4*C ≤ R^r := (show 4*C ≤ R by unfold R; linarith).trans
    ((pow_one R).symm.le.trans (pow_le_pow_right₀ hR hr))
  have ht := (mul_le_mul_of_nonneg_right hh (pow_nonneg hx r)).trans
    ((mul_pow R x r).symm.le.trans (pow_le_pow_left₀ (by unfold R; positivity) h r))
  exact (mul_le_mul_of_nonneg_right ht (pow_nonneg hy j)).trans_eq (by rw [pow_add,mul_comm])

theorem integratedYoung [IsProbabilityMeasure μ] (Y : Ω → ℂ)
    (hi : ∀ j : ℕ, Integrable (fun ω => ‖Y ω‖^j) μ) {x C : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ C)
    (j r : ℕ) (hr : 1 ≤ r) :
    4*C*x^r*(∫ ω, ‖Y ω‖^j ∂μ) ≤ youngCost C j * x^(j+r) + ∫ ω, ‖Y ω‖^(j+r) ∂μ := by
  let t := youngCost C j * x^(j+r)
  have hh : ∀ ω, 4*C*x^r*‖Y ω‖^j ≤ t + ‖Y ω‖^(j+r) :=
    fun ω => scaledYoung hx (norm_nonneg _) hc j r hr
  have ht := integral_mono ((hi j).const_mul (4*C*x^r)) ((integrable_const t).add (hi (j+r))) hh
  simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const t) (hi (j+r)),
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at ht
  exact ht

def closedCost (C H : ℝ) (j : ℕ) :=
  youngCost (C+H) (j+1) + youngCost C j + 4*H + 12

theorem absorbEven [IsProbabilityMeasure μ] (Y : Ω → ℂ)
    (hi : ∀ j : ℕ, Integrable (fun ω => ‖Y ω‖^j) μ) {x C H : ℝ} (hx : 0 ≤ x)
    (hc : 0 ≤ C) (hh : 0 ≤ H) (j : ℕ)
    (h : (∫ ω, ‖Y ω‖^(j+2) ∂μ) ≤
      C * (x * (∫ ω, ‖Y ω‖^(j+1) ∂μ) + x^2 * (∫ ω, ‖Y ω‖^j ∂μ)) +
      H * x * ((∫ ω, ‖Y ω‖^(j+1) ∂μ) + x^(j+1)) + 3 * x^(j+2)) :
    (∫ ω, ‖Y ω‖^(j+2) ∂μ) ≤ closedCost C H j * x^(j+2) := by
  have h1 := integratedYoung Y hi hx (add_nonneg hc hh) (j+1) 1 le_rfl
  have h2 := integratedYoung Y hi hx hc j 2 (by decide)
  rw [pow_one] at h1
  have he : x * x^(j+1) = x^(j+2) := by rw [mul_comm,← pow_succ]
  rw [mul_add (H*x),mul_assoc H x (x^(j+1)),he] at h
  unfold closedCost
  have hp : 0 ≤ ∫ ω, ‖Y ω‖^(j+2) ∂μ := integral_nonneg fun _ => by positivity
  linarith only [h,h1,h2,hp]

#print axioms absorbEven
end PolynomialWigner.Paper45
