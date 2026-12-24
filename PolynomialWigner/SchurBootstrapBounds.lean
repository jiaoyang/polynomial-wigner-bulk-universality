import PolynomialWigner.BlockProfileStability
import PolynomialWigner.SchurLinearConcentration
import PolynomialWigner.MinorResolventComparison

/-! Quantitative source-to-resolvent estimates for the ordinary bootstrap.
Every source below is the actual Schur error, minor quadratic fluctuation,
row-linear source, or full/minor trace difference. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

/-- Averaging actual products costs only the fixed internal dimension. -/
theorem norm_blockVectorMean_product_le (A B : Fin (N+1) → InternalMatrix d)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hA : ∀ i, ‖A i‖≤a) (hB : ∀ i, ‖B i‖≤b) :
    ‖blockVectorMean (fun i => A i*B i)‖ ≤ (d+1 : ℝ)*a*b := by
  apply (norm_blockVectorMean_le _).trans
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact (internalMatrix_norm_mul_le _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hA i) (by positivity)) (hB i)
      (norm_nonneg _) (by positivity))

/-- Exact diagonal deviation identity around the physical Dyson solution. -/
theorem Pencil.actual_diagonal_deviation (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (D : DysonData L) (z : ℂ) (hz : z.im≠0)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose=X r) (i : Fin (N+1)) :
    L.physicalResolvent z X i i-D.M z = D.M z *
      (L.variance (L.resolventMean z X-D.M z)+L.schurDysonError z X i) * L.physicalResolvent z X i i := by
  have hM : D.M z*(L.constant z-L.variance (D.M z))=1 := by
    rw [← D.dyson z hz]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.invertible z hz))
  have hS : L.variance (L.resolventMean z X)=L.variance (D.M z)+L.variance (L.resolventMean z X-D.M z) := by
    have h := (varianceMap L.K).map_sub (L.resolventMean z X) (D.M z)
    change L.variance (L.resolventMean z X-D.M z)=L.variance (L.resolventMean z X)-L.variance (D.M z) at h
    rw [h]
    abel
  have h := congrArg (fun A => D.M z*A) (L.actual_diagonal_approximate_dyson hL z hz X hX i)
  have he : D.M z*((L.constant z-L.variance (L.resolventMean z X))*L.physicalResolvent z X i i) =
      L.physicalResolvent z X i i-D.M z*L.variance (L.resolventMean z X-D.M z)*L.physicalResolvent z X i i := by
    rw [hS]
    calc
      _ = (D.M z*(L.constant z-L.variance (D.M z)))*L.physicalResolvent z X i i -
          D.M z*L.variance (L.resolventMean z X-D.M z)*L.physicalResolvent z X i i := by noncomm_ring
      _ = _ := by rw [hM,one_mul]
  dsimp only at h
  rw [he,mul_add,mul_one] at h
  calc
    _ = (L.physicalResolvent z X i i-D.M z*L.variance (L.resolventMean z X-D.M z)*L.physicalResolvent z X i i) -
        D.M z + D.M z*L.variance (L.resolventMean z X-D.M z)*L.physicalResolvent z X i i := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

/-- Quantitative diagonal control from the averaged deviation and local source. -/
theorem Pencil.actual_diagonal_deviation_norm_le (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (D : DysonData L) (z : ℂ) (hz : z.im≠0)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose=X r) (i : Fin (N+1)) :
    ‖L.physicalResolvent z X i i-D.M z‖ ≤
      (d+1 : ℝ)^2*‖D.M z‖*‖L.physicalResolvent z X i i‖*
        (‖L.varianceCLM‖*‖L.resolventMean z X-D.M z‖+‖L.schurDysonError z X i‖) := by
  rw [L.actual_diagonal_deviation hL D z hz X hX i]
  calc
    _ ≤ (d+1 : ℝ)*((d+1 : ℝ)*‖D.M z‖*
      ‖L.variance (L.resolventMean z X-D.M z)+L.schurDysonError z X i‖)*‖L.physicalResolvent z X i i‖ :=
      (internalMatrix_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _))
    _ ≤ (d+1 : ℝ)*((d+1 : ℝ)*‖D.M z‖*
      (‖L.varianceCLM‖*‖L.resolventMean z X-D.M z‖+‖L.schurDysonError z X i‖))*‖L.physicalResolvent z X i i‖ := by
      gcongr
      exact (norm_add_le _ _).trans (add_le_add_right (L.varianceCLM.le_opNorm _) _)
    _ = _ := by ring

/-- A weak averaged estimate follows from the actual local sources without
fluctuation averaging. The sharper averaged local law requires that extra step. -/
theorem Pencil.actual_resolventMean_source_bound (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (D : DysonData L) (z : ℂ) (hz : z.im≠0)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose=X r)
    (C e g : ℝ) (hC : 0≤C) (he : 0≤e) (hg : 0≤g)
    (hStable : StableWithBound (L.stability (D.M z) (D.M z)) C)
    (hsource : ∀ i, ‖L.schurDysonError z X i‖≤e)
    (hdiag : ∀ i, ‖L.physicalResolvent z X i i‖≤g)
    (hsmall : (C*(d+1 : ℝ)^2*‖D.M z‖*‖L.varianceCLM‖)*‖L.resolventMean z X-D.M z‖≤1/2) :
    ‖L.resolventMean z X-D.M z‖ ≤ 2*C*(d+1 : ℝ)^2*‖D.M z‖*e*g := by
  apply (L.actual_resolventMean_small_error_bound hL D z hz X hX C hC hStable hsmall).trans
  have hprod := norm_blockVectorMean_product_le (L.schurDysonError z X)
    (fun i => L.physicalResolvent z X i i) e g he hg hsource hdiag
  apply (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq
  ring

namespace WignerInput
open MeasureTheory
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- The actual Schur source consists of exactly the three estimated terms. -/
theorem schurDysonError_norm_le (L : Pencil k d) (z : ℂ) (i : Fin (N+1)) (ω : Ω) :
    ‖L.schurDysonError z (fun r => W.X (N+1) r ω) i‖ ≤
      ‖L.physicalRandomPart (fun r => W.X (N+1) r ω) i i‖+
      ‖W.minorSelfEnergyFluctuation L z i ω‖+
      ‖L.varianceCLM‖*‖W.minorResolventMean L z i ω-L.resolventMean z (fun r => W.X (N+1) r ω)‖ := by
  rw [W.schurDysonError_decomposition]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (L.varianceCLM.le_opNorm _))

/-- Actual off-diagonal control from the independent row--minor linear source. -/
theorem physicalResolvent_offDiagonal_norm_le (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (z : ℂ) (hz : z.im≠0) (i : Fin (N+1)) (j : Fin N) (ω : Ω) :
    ‖L.physicalResolvent z (fun r => W.X (N+1) r ω) i (i.succAbove j)‖ ≤
      (d+1 : ℝ)*‖L.physicalResolvent z (fun r => W.X (N+1) r ω) i i‖*
        ‖W.minorLinearSource L z i j ω‖ := by
  rw [W.physicalResolvent_offDiagonal_eq L hL z hz i j ω]
  exact internalMatrix_norm_mul_le _ _

end WignerInput
end PolynomialWigner
