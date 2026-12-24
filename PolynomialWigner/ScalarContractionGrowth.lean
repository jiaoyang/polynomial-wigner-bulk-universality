import PolynomialWigner.ScalarInteractionDiagonalBounds
import PolynomialWigner.SingleTraceProductGrowth
import PolynomialWigner.ScalarHierarchyReduction

/-! Dimension-independent polynomial bounds for the actual scalar
quadratic, transpose, and interaction contractions. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1200000

/-- Normalized averaging preserves an entrywise bound. -/
theorem physicalBlockMean_entry_bound {d N : ℕ}
    (G : Matrix (Fin N) (Fin N) (InternalMatrix d)) (M : ℝ) (hN : 0<N)
    (hG : ∀ i a b,‖G i i a b‖≤M) (a b : Fin (d+1)) :
    ‖physicalBlockMean (N:ℂ)⁻¹ G a b‖≤M := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  simp only [physicalBlockMean,Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag_apply,Matrix.sum_apply]
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (N:ℝ)⁻¹*∑ _i : Fin N,M := mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>hG i a b))) (by positivity)
    _ = M := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp

namespace Pencil
variable {k d N : ℕ} (P : Pencil k d)

theorem quadraticDefect_entry_bound (ζ : ℂ)
    (G : Matrix (Fin N) (Fin N) (InternalMatrix d)) (Q₀ Q M : ℝ)
    (hQ : 0≤Q) (hM : 0≤M) (hN : 0<N)
    (hK₀ : (∑ a,∑ b,‖P.constant ζ a b‖)≤Q₀)
    (hK : ∀ r,(∑ a,∑ b,‖P.K r a b‖)≤Q)
    (hG : ∀ i a b,‖G i i a b‖≤M) :
    ‖quadraticDefect (d+1) (P.constant ζ) (varianceMap P.K) (physicalBlockMean (N:ℂ)⁻¹ G)‖≤
      (d+1:ℕ)+Q₀*M+(k:ℝ)*Q^2*M^2 := by
  let T := physicalBlockMean (N:ℂ)⁻¹ G
  have ht := physicalBlockMean_entry_bound G M hN hG
  have hlin := norm_trace_pairing_le (P.constant ζ) T Q₀ M hK₀ hM ht
  have hquad : ‖Matrix.trace (varianceMap P.K T*T)‖≤(k:ℝ)*Q^2*M^2 := by
    simp only [varianceMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,Matrix.trace_sum]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _r : Fin k,Q^2*M^2 := Finset.sum_le_sum (fun r _=>norm_trace_KGKG_le (P.K r) T Q M hQ hM (hK r) ht)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  apply (norm_add_le _ _).trans
  apply add_le_add _ hquad
  apply (norm_sub_le _ _).trans
  have hc : ‖(d:ℂ)+1‖=(d:ℝ)+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using Complex.norm_natCast (d+1)
  rw [hc]
  simpa only [Nat.cast_add,Nat.cast_one] using add_le_add_left hlin ((d:ℝ)+1)

theorem scalarTransposeContraction_sum
    (G : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
    P.scalarTransposeContraction G=(N:ℂ)⁻¹^2*∑ r,∑ i,∑ j,
      Matrix.trace (P.K r*G j i*P.K r*G j i) := by
  have hw (r : Fin k) : physicalScalarTrace (N:ℂ)⁻¹
      (physicalLift (P.K r)*G.transpose*physicalLift (P.K r)*G)=
        (N:ℂ)⁻¹*∑ i,∑ j,Matrix.trace (P.K r*G j i*P.K r*G j i) := by
    have ht : physicalLift (P.K r)*G.transpose*physicalLift (P.K r)=Matrix.of (fun i j=>P.K r*G j i*P.K r) := by
      ext i j a b
      simp [physicalLift,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.transpose_apply]
    rw [ht,physicalScalarTrace_apply,physicalBlockMean,Matrix.trace_smul]
    change (N:ℂ)⁻¹*Matrix.trace (∑ i,(Matrix.of (fun i j=>P.K r*G j i*P.K r)*G) i i)=_
    simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.trace_sum]
  unfold scalarTransposeContraction
  simp_rw [hw]
  rw [←Finset.mul_sum]
  ring

theorem scalarTransposeContraction_entry_bound
    (G : Matrix (Fin N) (Fin N) (InternalMatrix d)) (Q M : ℝ)
    (hQ : 0≤Q) (hM : 0≤M) (hN : 0<N)
    (hK : ∀ r,(∑ a,∑ b,‖P.K r a b‖)≤Q)
    (hG : ∀ i j a b,‖G i j a b‖≤M) :
    ‖P.scalarTransposeContraction G‖≤(k:ℝ)*Q^2*M^2 := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [P.scalarTransposeContraction_sum,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (N:ℝ)⁻¹^2*∑ _r : Fin k,∑ _i : Fin N,∑ _j : Fin N,Q^2*M^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro r _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>norm_trace_KGKG_le (P.K r) (G j i) Q M hQ hM (hK r) (hG j i)))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp [hn]; ring

theorem scalarInteraction_entry_bound (β : Beta) (σ : ℂ)
    (G H : Matrix (Fin N) (Fin N) (InternalMatrix d)) (Q M : ℝ)
    (hQ : 0≤Q) (hM : 0≤M) (hN : 0<N)
    (hK : ∀ r,(∑ a,∑ b,‖P.K r a b‖)≤Q)
    (hG : ∀ i j a b,‖G i j a b‖≤M) (hH : ∀ i j a b,‖H i j a b‖≤M) :
    ‖P.scalarInteraction β σ G H‖≤(2*k:ℝ)*Q^2*‖σ‖⁻¹*M^3 := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hA (r : Fin k) (i j : Fin N) : ‖P.internalTraceMatrix r G i j‖≤Q*M :=
    norm_trace_pairing_le (P.K r) (G i j) Q M (hK r) hM (hG i j)
  have hB (r : Fin k) (i j : Fin N) :
      ‖P.internalTraceMatrix r (H*physicalLift (n:=Fin N) (distinguished d)*H) i j‖≤Q*((N:ℝ)*M^2) :=
    norm_trace_pairing_le (P.K r) _ Q _ (hK r) (by positivity)
      (physical_distinguished_sandwich_bound H M hM hH i j)
  have hb : ‖(2:ℂ)/β.value‖≤2 := by cases β <;> norm_num [Beta.value]
  have he : (2:ℂ)/(β.value*(N:ℂ)^3*σ)=((2:ℂ)/β.value)*(N:ℂ)⁻¹^3*σ⁻¹ := by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]; ring
  unfold scalarInteraction
  rw [he,norm_mul,norm_mul,norm_mul,norm_pow,norm_inv,Complex.norm_natCast,norm_inv]
  calc
    _ ≤ (2*(N:ℝ)⁻¹^3*‖σ‖⁻¹)*∑ _r : Fin k,∑ _i : Fin N,∑ _j : Fin N,(Q*M)*(Q*((N:ℝ)*M^2)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)) _
        (norm_nonneg _) (by positivity)
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro r _
      unfold Matrix.trace
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      simp only [Matrix.diag_apply,Matrix.mul_apply]
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun j _=>(norm_mul_le _ _).trans
        (mul_le_mul (hA r i j) (hB r j i) (norm_nonneg _) (by positivity)))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hc : (N:ℝ)^3*(N:ℝ)⁻¹^3=1 := by rw [←mul_pow,mul_inv_cancel₀ hn,one_pow]
      calc
        _ = ((2*k:ℝ)*Q^2*‖σ‖⁻¹*M^3)*((N:ℝ)^3*(N:ℝ)⁻¹^3) := by ring
        _ = _ := by rw [hc,mul_one]

end Pencil
end PolynomialWigner
