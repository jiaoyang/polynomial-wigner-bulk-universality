import PolynomialWigner.ScalarDysonIdentity
import PolynomialWigner.ResolventJetBounds

/-! Dimension-independent diagonal corrections in the scalar loop equation. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

theorem norm_trace_KGKG_le {n : Type*} [Fintype n] [DecidableEq n]
    (K G : Matrix n n ℂ) (Q M : ℝ) (hQ : 0≤Q) (hM : 0≤M)
    (hK : (∑ i,∑ j,‖K i j‖)≤Q) (hG : ∀ i j, ‖G i j‖≤M) :
    ‖Matrix.trace (K*G*K*G)‖≤Q^2*M^2 := by
  have hT := norm_two_resolvent_entry_le G K G M Q hM hG hG hK
  have ht := norm_trace_pairing_le K (G*K*G) Q (M^2*Q) hK (by positivity) hT
  simpa only [Matrix.mul_assoc] using ht.trans_eq (by ring)

/-- The diagonal correction has the explicit N⁻¹ gain from its N terms
and two normalized traces/covariance factors. -/
theorem normalized_diagonal_correction_bound {k d N : ℕ}
    (K : Fin k → InternalMatrix d)
    (G : Matrix (Fin N) (Fin N) (InternalMatrix d)) (c : Fin k → Fin N → ℂ)
    (C Q M : ℝ) (hC : 0≤C) (hQ : 0≤Q) (hM : 0≤M)
    (hK : ∀ r, (∑ a,∑ b,‖K r a b‖)≤Q)
    (hG : ∀ i a b, ‖G i i a b‖≤M) (hc : ∀ r i, ‖c r i‖≤C) :
    ‖(N:ℂ)⁻¹ ^ 2 * ∑ r,∑ i, c r i * Matrix.trace (K r*G i i*K r*G i i)‖≤
      (k:ℝ)*C*Q^2*M^2/(N:ℝ) := by
  by_cases hN : N=0
  · subst N
    simp
  have hNr : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hN
  have ht (r : Fin k) (i : Fin N) :
      ‖c r i*Matrix.trace (K r*G i i*K r*G i i)‖≤C*(Q^2*M^2) :=
    (norm_mul_le _ _).trans (mul_le_mul (hc r i)
      (norm_trace_KGKG_le (K r) (G i i) Q M hQ hM (hK r) (hG i))
      (norm_nonneg _) hC)
  calc
    _ ≤ (N:ℝ)⁻¹ ^ 2 * ∑ r : Fin k,∑ i : Fin N,C*(Q^2*M^2) := by
      rw [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro r hr
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ht r i))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      <;> ring

end PolynomialWigner
