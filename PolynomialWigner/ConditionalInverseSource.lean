import PolynomialWigner.AveragedDysonClosure
import PolynomialWigner.FluctuationAveragedMoments
import PolynomialWigner.DeletedEntrywiseBounds

/-! The centered words used in fluctuation averaging are exactly the
conditional inverse-diagonal source in the averaged Dyson equation. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

def internalEntryAddHom (α γ : Fin (d+1)) : InternalMatrix d →+ ℂ where
  toFun A := A α γ
  map_zero' := rfl
  map_add' _ _ := rfl

theorem continuous_internalEntryAddHom (α γ : Fin (d+1)) :
    Continuous (internalEntryAddHom α γ) :=
  (continuous_apply γ).comp (continuous_apply α)

namespace WignerInput
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
open FluctuationWord

theorem centeredInverseEntry_eq_centeredSchurInverse (L : Pencil k d)
    {p : NCPolynomial k} (hL : L.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (i : Fin (N+1)) (α γ : Fin (d+1)) (ω : Ω) :
    centeredInverseEntry (W.entryMarginal (N+1)) L z (internalEntryAddHom α γ) i
      (W.entryTuple (N+1) ω) = W.centeredSchurInverse L z i ω α γ := by
  have he : rawFactor L z (internalEntryAddHom α γ) (initialFactor i false) =
      fun y => L.actualSchurComplement z (hermitianMatricesFromEntries y) i α γ := by
    funext y
    simp only [rawFactor, initialFactor, markedFunctional, conjugateChoice, eval,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, coordinateAtom, actualAtom,
      Pencil.deletedInverseDiagonal, L.deletedResolvent_empty]
    change ((L.physicalResolvent z (hermitianMatricesFromEntries y) i i)⁻¹) α γ = _
    rw [L.actualSchurComplement_eq_diagonal_inv hL z hz _
      (hermitianMatricesFromEntries_hermitian y)]
  change blockCentered _ _ (rawFactor L z (internalEntryAddHom α γ) (initialFactor i false)) _ = _
  rw [he]
  rfl

theorem averagedCenteredInverseEntry_eq_mean_centeredSchurInverse (L : Pencil k d)
    {p : NCPolynomial k} (hL : L.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (α γ : Fin (d+1)) (ω : Ω) :
    averagedCenteredInverseEntry (W.entryMarginal (N+1)) L z (internalEntryAddHom α γ)
      (W.entryTuple (N+1) ω) =
      blockVectorMean (fun i : Fin (N+1) => W.centeredSchurInverse L z i ω) α γ := by
  simp only [averagedCenteredInverseEntry,
    W.centeredInverseEntry_eq_centeredSchurInverse L hL z hz,
    blockVectorMean, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  push_cast
  rw [div_eq_mul_inv, mul_comm]

/-- The matrix norm of the source is controlled by its finitely many actual
scalar averaged centered words, with no normalization loss. -/
theorem norm_mean_centeredSchurInverse_le (L : Pencil k d)
    {p : NCPolynomial k} (hL : L.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (ω : Ω) (a : ℝ) (ha : 0 ≤ a)
    (hentry : ∀ α γ, ‖averagedCenteredInverseEntry (W.entryMarginal (N+1)) L z
      (internalEntryAddHom α γ) (W.entryTuple (N+1) ω)‖ ≤ a) :
    ‖blockVectorMean (fun i : Fin (N+1) => W.centeredSchurInverse L z i ω)‖ ≤ a := by
  apply (Matrix.norm_le_iff ha).mpr
  intro α γ
  rw [← W.averagedCenteredInverseEntry_eq_mean_centeredSchurInverse L hL z hz α γ ω]
  exact hentry α γ

end WignerInput
end PolynomialWigner
