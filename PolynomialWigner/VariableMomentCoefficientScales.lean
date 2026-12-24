import PolynomialWigner.VariableIntegratedMomentBound

/-! Numerical scale conversion for the actual integrated moment coefficients. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace VariableActualMomentEvent
variable {k d n m R : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {W : WignerInput k β Ω μ} {P : Pencil k d} {T : ℕ → Fin n → TwoResolventTraceData d}
variable (H : VariableActualMomentEvent W P T m R)

/-- The top coefficient has precisely the `eta + averaged error` scale,
with a deterministic constant independent of the moment order. -/
def leadingConstant (P₀ : ℝ) : ℝ :=
  (n : ℝ)*P₀*H.A*(2*(∑ r, ‖P.K r‖^2)+‖distinguished d‖)

theorem leadingConstant_nonneg (P₀ : ℝ) (hP₀ : 0 ≤ P₀) : 0 ≤ H.leadingConstant P₀ := by
  have hA := H.nonneg.2.2.2.2.2.2.2.2.2
  dsimp [leadingConstant]
  positivity

theorem totalLeading_scale (N : ℕ) (P₀ : ℝ) (hP₀ : 0 ≤ P₀)
    (hφ : ∀ i, ‖H.functionalMap N i‖ ≤ P₀) :
    H.totalLeading N ≤ H.leadingConstant P₀*(H.η N+H.ε N) := by
  have hA := H.nonneg.2.2.2.2.2.2.2.2.2
  have hε := H.epsilon_nonneg N
  have hη := (H.eta_pos N).le
  have hC : 0 ≤ ∑ r, ‖P.K r‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hh : 2*(∑ r, ‖P.K r‖^2)*H.ε N+H.η N*‖distinguished d‖ ≤
      (2*(∑ r, ‖P.K r‖^2)+‖distinguished d‖)*(H.η N+H.ε N) := by
    nlinarith [mul_nonneg hC hη,mul_nonneg (norm_nonneg (distinguished d)) hε]
  unfold totalLeading
  calc
    _ ≤ ∑ _i : Fin n, P₀*((2*(∑ r, ‖P.K r‖^2)+‖distinguished d‖)*(H.η N+H.ε N))*H.A := by
      apply Finset.sum_le_sum
      intro i _
      dsimp [leading,WignerInput.projectedSourceLeading]
      gcongr
      exact hφ i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,leadingConstant]; ring

/-- The mesoscopic lower height and a small fixed upper height absorb the
actual top coefficient, using only an averaged one-resolvent error bound. -/
theorem totalLeading_eventually_le_half (P₀ δ : ℝ) (hP₀ : 0 ≤ P₀) (hδ : δ < 1/3)
    (hφ : ∀ N i, ‖H.functionalMap N i‖ ≤ P₀)
    (hscale : ∀ᶠ N : ℕ in atTop,
      (N : ℝ)^(-(2/3 : ℝ)) ≤ H.η N ∧ H.η N ≤ 1/(4*(H.leadingConstant P₀+1)) ∧
      H.ε N ≤ (N : ℝ)^δ/((N : ℝ)*H.η N)) :
    ∀ᶠ N in atTop, H.totalLeading N ≤ 1/2 := by
  have hc := H.leadingConstant_nonneg P₀ hP₀
  have he := eventually_mesoscopic_top_coefficient_le_half (ε := δ) hc hδ
  filter_upwards [he,hscale] with N heN hN
  apply (H.totalLeading_scale N P₀ hP₀ (hφ N)).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hN.2.2 _) hc).trans
    (heN (H.η N) hN.1 hN.2.1)

/-- Absorption for actual trace moments under the article's mesoscopic
height and ordinary averaged one-resolvent error assumptions. -/
theorem moment_absorption_of_scale [IsProbabilityMeasure μ] (p : NCPolynomial k) (hP : P.Realizes p)
    (P₀ δ : ℝ) (hP₀ : 0 ≤ P₀) (hδ : δ < 1/3) (hR : 0 < R)
    (hφ : ∀ N i, ‖H.functionalMap N i‖ ≤ P₀)
    (hscale : ∀ᶠ N : ℕ in atTop,
      (N : ℝ)^(-(2/3 : ℝ)) ≤ H.η N ∧ H.η N ≤ 1/(4*(H.leadingConstant P₀+1)) ∧
      H.ε N ≤ (N : ℝ)^δ/((N : ℝ)*H.η N)) :
    ∀ᶠ N in atTop,
      (∫ ω, H.energy N ω^(2*m+2) ∂μ) ≤
        (4*(H.totalLower N+H.totalHalf N)+1)^((2*(2*m+2) : ℕ) : ℝ)+4 :=
  H.moment_absorption p hP (H.totalLeading_eventually_le_half P₀ δ hP₀ hδ hφ hscale) hR

end VariableActualMomentEvent
end PolynomialWigner
