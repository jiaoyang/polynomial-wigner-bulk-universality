import PolynomialWigner.CumulantDysonAssembly

/-! The exact scalar Schwinger–Dyson identity for the actual Wigner pencil.
The covariance error retains both the transpose channel and the genuine
diagonal variance profile. No probabilistic estimate is used here. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

/-- Normalized full trace, written in physical blocks. -/
def physicalScalarTrace {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (a : ℂ) :
    Matrix n n (Matrix m m ℂ) →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap m ℂ ℂ).comp (a • Matrix.traceLinearMap n ℂ (Matrix m m ℂ))

@[simp] theorem physicalScalarTrace_apply {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (a : ℂ) (T : Matrix n n (Matrix m m ℂ)) :
    physicalScalarTrace a T = Matrix.trace (physicalBlockMean a T) := rfl

theorem physicalBlockMean_one {m : Type*} [Fintype m] [DecidableEq m]
    (N : ℕ) (hN : 0<N) :
    physicalBlockMean (N:ℂ)⁻¹ (1 : Matrix (Fin N) (Fin N) (Matrix m m ℂ))=1 := by
  have hn : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  ext i j
  simp [physicalBlockMean,Matrix.trace,Matrix.diag_apply,Matrix.sum_apply,
    Matrix.smul_apply,Matrix.one_apply,← Matrix.diagonal_natCast,Matrix.diagonal_apply,hn]

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- Equation (4.27) with the complete actual covariance correction. -/
theorem actual_scalar_covariance_contraction {d : ℕ} (P : Pencil k d)
    (N : ℕ) (hN : 0<N) (G : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
    (∑ v : EntryIndex k N × Bool, W.entryCoordinateVariance N v *
      physicalScalarTrace (N:ℂ)⁻¹
        (physicalEntryDirection P.K v.1 v.2 * G * physicalEntryDirection P.K v.1 v.2 * G)) =
      Matrix.trace (varianceMap P.K (physicalBlockMean (N:ℂ)⁻¹ G) *
        physicalBlockMean (N:ℂ)⁻¹ G) +
      physicalScalarTrace (N:ℂ)⁻¹ (W.actualCovarianceError P N G * G) := by
  have h := congrArg (fun T => physicalScalarTrace (N:ℂ)⁻¹ (T*G))
    (W.actual_covariance_decomposition P N hN G)
  simpa only [coordinateCovariance,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,
    smul_eq_mul,add_mul,map_add,physicalScalarTrace_apply,
    physicalBlockMean_physicalLift_mul] using h

/-- The scalar defect plus its exact covariance correction is the negative
of the original entry term minus its differentiated covariance term. -/
theorem actual_scalar_dyson_coordinate_identity {d : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (N : ℕ) (hN : 0<N)
    (z : ℂ) (hz : z.im≠0) (ω : Ω) :
    let G := P.physicalResolvent z (fun r => W.X N r ω)
    let τ := physicalScalarTrace (N:ℂ)⁻¹
    quadraticDefect (d+1) (P.constant z) (varianceMap P.K) (physicalBlockMean (N:ℂ)⁻¹ G) +
      τ (W.actualCovarianceError P N G * G) =
      -(∑ v : EntryIndex k N × Bool,
        ((entryCoordinate v.2 (W.entryTuple N ω v.1):ℂ) *
          τ (physicalEntryDirection P.K v.1 v.2 * G) -
        W.entryCoordinateVariance N v *
          τ (physicalEntryDirection P.K v.1 v.2 * G * physicalEntryDirection P.K v.1 v.2 * G))) := by
  dsimp only
  let G := P.physicalResolvent z (fun r => W.X N r ω)
  let τ := physicalScalarTrace (m:=Fin (d+1)) (n:=Fin N) (N:ℂ)⁻¹
  have hu : IsUnit (P.evaluate z (fun r => W.X N r ω)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (hP N _ z (W.hermitian N · ω) hz).1)
  have h := congrArg (fun T => Matrix.trace (physicalBlockMean (N:ℂ)⁻¹ T))
    (P.physicalBlock_resolvent_identity z (fun r => W.X N r ω) hu)
  simp only [sub_mul,physicalBlockMean_sub,Matrix.trace_sub,
    physicalBlockMean_physicalLift_mul,physicalBlockMean_one N hN,
    Matrix.trace_one,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h
  have hr := W.projected_random_entry_sum P N ω τ G 1
  simp only [mul_one] at hr
  have hc := W.actual_scalar_covariance_contraction P N hN G
  change quadraticDefect (d+1) (P.constant z) (varianceMap P.K)
    (physicalBlockMean (N:ℂ)⁻¹ G) + τ (W.actualCovarianceError P N G*G) = _
  rw [Finset.sum_sub_distrib,← hr,hc]
  dsimp only [quadraticDefect,τ,physicalScalarTrace_apply]
  change Matrix.trace (P.constant z * physicalBlockMean (N:ℂ)⁻¹ G) -
    Matrix.trace (physicalBlockMean (N:ℂ)⁻¹ (P.physicalRandomPart (fun r => W.X N r ω)*G)) =
    (d:ℂ)+1 at h
  linear_combination -h

end WignerInput
end PolynomialWigner
