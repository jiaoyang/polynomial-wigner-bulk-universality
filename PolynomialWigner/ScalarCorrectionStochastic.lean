import PolynomialWigner.ScalarInteractionDiagonalBounds
import PolynomialWigner.StochasticContractionBudget

/-! Stochastic N⁻¹ control of both genuine diagonal-variance corrections.
Only the original Wigner diagonal moment bound and single-resolvent entries
are used. -/
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem stochasticallyDominated_of_normalized_power
    (F : ℕ → Ω → ℂ) (M : ℕ → Ω → ℝ) (q : ℕ) (C : ℝ)
    (hC : 0≤C) (hMnonneg : ∀ N ω,0≤M N ω)
    (hM : StochasticallyDominated μ M (fun _ => 1))
    (hbound : ∀ᶠ N in atTop,∀ ω,‖F N ω‖≤C*(M N ω)^q/(N:ℝ)) :
    StochasticallyDominated μ (fun N ω => ‖F N ω‖) (fun N => (N:ℝ)^(-1:ℝ)) := by
  have hp : StochasticallyDominated μ (fun N ω => C*(M N ω)^q) (fun _ => 1) := by
    simpa only [one_pow] using (hM.pow q).const_mul C
  have hb := (stochasticallyDominated_nat_rpow (μ:=μ) (-1:ℝ)).mul_unit_rpow hp
  apply hb.mono _ (Eventually.of_forall (fun _ => le_rfl))
  filter_upwards [hbound] with N hN
  intro ω
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (mul_nonneg hC (pow_nonneg (hMnonneg N ω) q)))]
  simpa only [Real.rpow_neg_one,div_eq_mul_inv,mul_comm] using hN ω

namespace WignerInput
variable {k : ℕ} {β : Beta} (W : WignerInput k β Ω μ)

theorem scalarDiagonalCorrection_stochasticallyDominated {d : ℕ} (P : Pencil k d)
    (Q : ℝ) (hQ : 0≤Q) (hK : ∀ r,(∑ a,∑ b,‖P.K r a b‖)≤Q)
    (G : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) (InternalMatrix d))
    (M : ℕ → Ω → ℝ) (hMnonneg : ∀ N ω,0≤M N ω)
    (hM : StochasticallyDominated μ M (fun _ => 1))
    (hG : ∀ᶠ N in atTop,∀ ω i a b,‖G N ω i i a b‖≤M N ω) :
    StochasticallyDominated μ (fun N ω => ‖W.scalarDiagonalCorrection P (G N ω)‖)
      (fun N => (N:ℝ)^(-1:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := W.scalarDiagonalCorrection_bound P Q hQ hK
  apply stochasticallyDominated_of_normalized_power _ M 2 C hC hMnonneg hM
  filter_upwards [hG,eventually_ge_atTop 1] with N hGN hN
  intro ω
  exact hbound N hN (G N ω) (M N ω) (hMnonneg N ω) (hGN ω)

theorem scalarInteractionDiagonalCorrection_stochasticallyDominated {d : ℕ}
    (P : Pencil k d) (σ : ℂ)
    (Q : ℝ) (hQ : 0≤Q) (hK : ∀ r,(∑ a,∑ b,‖P.K r a b‖)≤Q)
    (G H : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) (InternalMatrix d))
    (M : ℕ → Ω → ℝ) (hMnonneg : ∀ N ω,0≤M N ω)
    (hM : StochasticallyDominated μ M (fun _ => 1))
    (hG : ∀ᶠ N in atTop,∀ ω i j a b,‖G N ω i j a b‖≤M N ω)
    (hH : ∀ᶠ N in atTop,∀ ω i j a b,‖H N ω i j a b‖≤M N ω) :
    StochasticallyDominated μ
      (fun N ω => ‖W.scalarInteractionDiagonalCorrection P σ (G N ω) (H N ω)‖)
      (fun N => (N:ℝ)^(-1:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := W.scalarInteractionDiagonalCorrection_bound P σ Q hQ hK
  apply stochasticallyDominated_of_normalized_power _ M 3 C hC hMnonneg hM
  filter_upwards [hG,hH,eventually_ge_atTop 1] with N hGN hHN hN
  intro ω
  exact hbound N hN (G N ω) (H N ω) (M N ω) (hMnonneg N ω) (hGN ω) (hHN ω)

end WignerInput
end PolynomialWigner
