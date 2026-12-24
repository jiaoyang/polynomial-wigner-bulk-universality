import PolynomialWigner.ScalarInteractionCovariance
import PolynomialWigner.ActualScalarDiagonalBounds

/-! The interaction diagonal correction has the claimed N⁻¹ scale using
only microscopic single-resolvent entries, with no microscopic moment input. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

theorem physical_distinguished_sandwich_entry {d N : ℕ}
    (H : Matrix (Fin N) (Fin N) (InternalMatrix d)) (i j : Fin N)
    (a b : Fin (d+1)) :
    (H*physicalLift (n:=Fin N) (distinguished d)*H : Matrix (Fin N) (Fin N) (InternalMatrix d)) i j a b=
      ∑ p, H i p a 0*H p j 0 b := by
  simp [physicalLift,Matrix.mul_diagonal,Matrix.mul_apply,Matrix.sum_apply,Matrix.diagonal_apply,
    distinguished,Finset.sum_mul,ite_and]

theorem physical_distinguished_sandwich_bound {d N : ℕ}
    (H : Matrix (Fin N) (Fin N) (InternalMatrix d)) (M : ℝ) (hM : 0≤M)
    (hH : ∀ i j a b, ‖H i j a b‖≤M) (i j : Fin N) (a b : Fin (d+1)) :
    ‖(H*physicalLift (n:=Fin N) (distinguished d)*H : Matrix (Fin N) (Fin N) (InternalMatrix d)) i j a b‖≤(N:ℝ)*M^2 := by
  rw [physical_distinguished_sandwich_entry]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p : Fin N, M^2 := by
      apply Finset.sum_le_sum
      intro p hp
      exact (norm_mul_le _ _).trans (by
        simpa only [pow_two] using
          mul_le_mul (hH i p a 0) (hH p j 0 b) (norm_nonneg _) hM)
    _ = _ := by simp

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- Equation (4.31), with a fixed constant independent of N. -/
theorem scalarInteractionDiagonalCorrection_bound {d : ℕ} (P : Pencil k d) (σ : ℂ)
    (Q : ℝ) (hQ : 0≤Q) (hK : ∀ r, (∑ a,∑ b,‖P.K r a b‖)≤Q) :
    ∃ C : ℝ, 0≤C ∧ ∀ N, 0<N → ∀
      (G H : Matrix (Fin N) (Fin N) (InternalMatrix d)) (M : ℝ), 0≤M →
      (∀ i j a b, ‖G i j a b‖≤M) → (∀ i j a b, ‖H i j a b‖≤M) →
      ‖W.scalarInteractionDiagonalCorrection P σ G H‖≤C*M^3/(N:ℝ) := by
  obtain ⟨C,hC,hc⟩ := W.diagonalVarianceCorrection_uniform_bound
  refine ⟨(k:ℝ)*C*Q^2*‖σ‖⁻¹,by positivity,?_⟩
  intro N hN G H M hM hG hH
  have hNr : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hA (r : Fin k) (i : Fin N) : ‖P.internalTraceMatrix r G i i‖≤Q*M :=
    norm_trace_pairing_le (P.K r) (G i i) Q M (hK r) hM (hG i i)
  have hB (r : Fin k) (i : Fin N) :
      ‖P.internalTraceMatrix r (H*physicalLift (n:=Fin N) (distinguished d)*H : Matrix (Fin N) (Fin N) (InternalMatrix d)) i i‖≤Q*((N:ℝ)*M^2) :=
    norm_trace_pairing_le (P.K r) ((H*physicalLift (n:=Fin N) (distinguished d)*H : Matrix (Fin N) (Fin N) (InternalMatrix d)) i i)
      Q ((N:ℝ)*M^2) (hK r) (by positivity)
      (physical_distinguished_sandwich_bound H M hM hH i i)
  have ht (r : Fin k) (i : Fin N) :
      ‖((W.diagonalVarianceProfile N r i:ℂ)-2/β.value)*
        (P.internalTraceMatrix r G i i *
          P.internalTraceMatrix r (H*physicalLift (n:=Fin N) (distinguished d)*H : Matrix (Fin N) (Fin N) (InternalMatrix d)) i i)‖≤
      C*((Q*M)*(Q*((N:ℝ)*M^2))) := by
    apply (norm_mul_le _ _).trans
    exact mul_le_mul (hc N hN r i)
      ((norm_mul_le _ _).trans (mul_le_mul (hA r i) (hB r i) (norm_nonneg _) (by positivity)))
      (norm_nonneg _) hC
  unfold scalarInteractionDiagonalCorrection
  calc
    _ ≤ ((N:ℝ)⁻¹ ^ 3 / ‖σ‖) * ∑ r : Fin k,∑ i : Fin N,
        C*((Q*M)*(Q*((N:ℝ)*M^2))) := by
      rw [norm_mul,norm_div,norm_pow,norm_inv,Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro r hr
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ht r i))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv]
      have hcancel : (N:ℝ)^2*(N:ℝ)⁻¹ ^ 3=(N:ℝ)⁻¹ := by
        calc
          _ = ((N:ℝ)*(N:ℝ)⁻¹)^2*(N:ℝ)⁻¹ := by ring
          _ = _ := by rw [mul_inv_cancel₀ hNr]; simp
      calc
        _ = ((k:ℝ)*C*Q^2*M^3*‖σ‖⁻¹)*((N:ℝ)^2*(N:ℝ)⁻¹ ^ 3) := by ring
        _ = _ := by rw [hcancel]; ring

end WignerInput
end PolynomialWigner
