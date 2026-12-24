import PolynomialWigner.SchurBootstrapBounds
import PolynomialWigner.CoordinateSchurCentering

/-! Closing the averaged Dyson equation using the actual centered inverse
diagonal. The linear term is averaged before taking its norm; the remaining
diagonal error is quadratic in the sharp entrywise scale. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

theorem blockVectorMean_mul_const (A : Fin (N+1) → InternalMatrix d)
    (M : InternalMatrix d) :
    blockVectorMean (fun i => A i * M) = blockVectorMean A * M := by
  simp only [blockVectorMean, Finset.sum_mul, smul_mul_assoc]

/-- An exact decomposition separating the averaged fluctuation and the
quadratic product of the individual source and diagonal deviation. -/
theorem blockVectorMean_product_decomposition
    (A G : Fin (N+1) → InternalMatrix d) (M : InternalMatrix d) :
    blockVectorMean (fun i => A i * G i) =
      blockVectorMean A * M + blockVectorMean (fun i => A i * (G i - M)) := by
  calc
    _ = blockVectorMean ((fun i => A i * M) + (fun i => A i * (G i - M))) := by
      apply congrArg blockVectorMean
      funext i
      change A i * G i = A i * M + A i * (G i - M)
      noncomm_ring
    _ = _ := by rw [blockVectorMean_add, blockVectorMean_mul_const]

theorem norm_blockVectorMean_product_centered_le
    (A G : Fin (N+1) → InternalMatrix d) (M : InternalMatrix d)
    (a e v : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e) (hv : 0 ≤ v)
    (hmean : ‖blockVectorMean A‖ ≤ a)
    (hsource : ∀ i, ‖A i‖ ≤ e) (hdiag : ∀ i, ‖G i - M‖ ≤ v) :
    ‖blockVectorMean (fun i => A i * G i)‖ ≤
      (d+1 : ℝ) * (a * ‖M‖ + e * v) := by
  rw [blockVectorMean_product_decomposition]
  calc
    _ ≤ ‖blockVectorMean A * M‖ + ‖blockVectorMean (fun i => A i * (G i - M))‖ :=
      norm_add_le _ _
    _ ≤ (d+1 : ℝ) * a * ‖M‖ + (d+1 : ℝ) * e * v := by
      apply add_le_add
      · exact (internalMatrix_norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmean (by positivity))
            (norm_nonneg _))
      · exact norm_blockVectorMean_product_le A (fun i => G i - M) e v he hv hsource hdiag
    _ = _ := by ring

namespace WignerInput
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- Entrywise conditional centering of the actual inverse diagonal block,
written through its everywhere-defined Schur complement. -/
def centeredSchurInverse (L : Pencil k d) (z : ℂ) (i : Fin (N+1))
    (ω : Ω) : InternalMatrix d := fun α γ =>
  blockCentered (W.entryMarginal (N+1)) (incidentEntries i)
    (fun y => L.actualSchurComplement z (hermitianMatricesFromEntries y) i α γ)
    (W.entryTuple (N+1) ω)

theorem centeredSchurInverse_eq (L : Pencil k d) (z : ℂ) (i : Fin (N+1))
    (ω : Ω) : W.centeredSchurInverse L z i ω =
      -L.physicalRandomPart (fun r => W.X (N+1) r ω) i i -
        W.minorSelfEnergyFluctuation L z i ω := by
  ext α γ
  exact W.blockCentered_actualSchurComplement L z i α γ ω

theorem schurDysonError_eq_centered_inverse (L : Pencil k d) (z : ℂ)
    (i : Fin (N+1)) (ω : Ω) :
    L.schurDysonError z (fun r => W.X (N+1) r ω) i =
      -W.centeredSchurInverse L z i ω +
      L.variance (W.minorResolventMean L z i ω -
        L.resolventMean z (fun r => W.X (N+1) r ω)) := by
  rw [W.schurDysonError_decomposition, W.centeredSchurInverse_eq]
  abel

theorem averaged_schurDysonError_norm_le (L : Pencil k d) (z : ℂ) (ω : Ω)
    (a t : ℝ) (ht : 0 ≤ t)
    (hcenter : ‖blockVectorMean (fun i : Fin (N+1) => W.centeredSchurInverse L z i ω)‖ ≤ a)
    (htrace : ∀ i : Fin (N+1), ‖W.minorResolventMean L z i ω -
      L.resolventMean z (fun r => W.X (N+1) r ω)‖ ≤ t) :
    ‖blockVectorMean (L.schurDysonError z (fun r => W.X (N+1) r ω))‖ ≤
      a + ‖L.varianceCLM‖ * t := by
  have hmean : blockVectorMean (L.schurDysonError z (fun r => W.X (N+1) r ω)) =
      -blockVectorMean (fun i : Fin (N+1) => W.centeredSchurInverse L z i ω) +
      blockVectorMean (fun i : Fin (N+1) => L.variance (W.minorResolventMean L z i ω -
        L.resolventMean z (fun r => W.X (N+1) r ω))) := by
    simp only [blockVectorMean, W.schurDysonError_eq_centered_inverse,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, smul_add, smul_neg]
  rw [hmean]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · simpa only [norm_neg] using hcenter
  · apply (norm_blockVectorMean_le _).trans
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact (L.varianceCLM.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (htrace i) (norm_nonneg _))

/-- Actual averaged local-law closure. The averaged conditional inverse
source and trace removal are of order `ψ²`; individual errors multiply
diagonal deviations and therefore also contribute only at order `ψ²`. -/
theorem actual_resolventMean_averaged_source_bound (L : Pencil k d)
    {p : NCPolynomial k} (hL : L.Realizes p) (D : DysonData L)
    (z : ℂ) (hz : z.im ≠ 0) (ω : Ω)
    (C a t e v : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (he : 0 ≤ e) (hv : 0 ≤ v)
    (hStable : StableWithBound (L.stability (D.M z) (D.M z)) C)
    (hcenter : ‖blockVectorMean (fun i : Fin (N+1) => W.centeredSchurInverse L z i ω)‖ ≤ a)
    (htrace : ∀ i : Fin (N+1), ‖W.minorResolventMean L z i ω -
      L.resolventMean z (fun r => W.X (N+1) r ω)‖ ≤ t)
    (hsource : ∀ i, ‖L.schurDysonError z (fun r => W.X (N+1) r ω) i‖ ≤ e)
    (hdiag : ∀ i, ‖L.physicalResolvent z (fun r => W.X (N+1) r ω) i i - D.M z‖ ≤ v)
    (hsmall : (C * (d+1 : ℝ)^2 * ‖D.M z‖ * ‖L.varianceCLM‖) *
      ‖L.resolventMean z (fun r => W.X (N+1) r ω) - D.M z‖ ≤ 1/2) :
    ‖L.resolventMean z (fun r => W.X (N+1) r ω) - D.M z‖ ≤
      2*C*(d+1 : ℝ)^2*‖D.M z‖*((a+‖L.varianceCLM‖*t)*‖D.M z‖+e*v) := by
  apply (L.actual_resolventMean_small_error_bound hL D z hz _
    (fun r => W.hermitian (N+1) r ω) C hC hStable hsmall).trans
  have hprod := norm_blockVectorMean_product_centered_le
    (L.schurDysonError z (fun r => W.X (N+1) r ω))
    (fun i => L.physicalResolvent z (fun r => W.X (N+1) r ω) i i)
    (D.M z) (a+‖L.varianceCLM‖*t) e v (by positivity) he hv
    (W.averaged_schurDysonError_norm_le L z ω a t ht hcenter htrace) hsource hdiag
  exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring)

end WignerInput
end PolynomialWigner
