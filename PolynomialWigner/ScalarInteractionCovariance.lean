import PolynomialWigner.ScalarCovarianceChannels

/-! The precise 2/β interaction coefficient in the scalar loop equation. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The omitted diagonal-variance contribution (4.31). -/
def scalarInteractionDiagonalCorrection {d N : ℕ} (P : Pencil k d) (σ : ℂ)
    (G H : Matrix (Fin N) (Fin N) (InternalMatrix d)) : ℂ :=
  (N:ℂ)⁻¹ ^ 3 / σ * ∑ r,∑ i, ((W.diagonalVarianceProfile N r i:ℂ)-2/β.value)*
    (P.internalTraceMatrix r G i i *
      P.internalTraceMatrix r (H*physicalLift (distinguished d)*H) i i)

/-- The real-class transpose term coincides with the direct contraction
under the required physical trace symmetry. No Hermitian-to-symmetric
identification is assumed. The complex case needs no such hypothesis. -/
theorem scalar_interaction_covariance {d N : ℕ} (P : Pencil k d)
    (hN : 0<N) (σ : ℂ) (G H : Matrix (Fin N) (Fin N) (InternalMatrix d))
    (hsym : β=.one → ∀ r,
      (P.internalTraceMatrix r (H*physicalLift (distinguished d)*H)).transpose=
        P.internalTraceMatrix r (H*physicalLift (distinguished d)*H)) :
    (∑ v : EntryIndex k N × Bool, W.entryCoordinateVariance N v *
      physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*G) *
      (σ⁻¹ * physicalScalarTrace (N:ℂ)⁻¹
        (physicalEntryDirection P.K v.1 v.2*(H*physicalLift (distinguished d)*H)))) =
      P.scalarInteraction β σ G H + W.scalarInteractionDiagonalCorrection P σ G H := by
  have hp : (∑ v : EntryIndex k N × Bool, W.entryCoordinateVariance N v *
      physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*G) *
      (σ⁻¹ * physicalScalarTrace (N:ℂ)⁻¹
        (physicalEntryDirection P.K v.1 v.2*(H*physicalLift (distinguished d)*H)))) =
      σ⁻¹ * ∑ v : EntryIndex k N × Bool, W.entryCoordinateVariance N v *
        (physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*G) *
          physicalScalarTrace (N:ℂ)⁻¹
            (physicalEntryDirection P.K v.1 v.2*(H*physicalLift (distinguished d)*H))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  rw [hp]
  cases β with
  | one =>
    rw [W.actual_bilinear_trace_covariance_real rfl P N hN]
    have ht := hsym rfl
    dsimp only [Pencil.internalTraceMatrix] at ht
    simp_rw [ht]
    simp only [Pencil.scalarInteraction,scalarInteractionDiagonalCorrection,
      Pencil.internalTraceMatrix,Beta.value,Finset.sum_add_distrib,
      div_eq_mul_inv,mul_inv_rev,inv_pow]
    ring
  | two =>
    rw [W.actual_bilinear_trace_covariance_complex rfl P N hN]
    simp only [Pencil.scalarInteraction,scalarInteractionDiagonalCorrection,
      Pencil.internalTraceMatrix,Beta.value,Finset.sum_add_distrib,
      div_eq_mul_inv,mul_inv_rev,inv_pow]
    ring

end WignerInput
end PolynomialWigner
