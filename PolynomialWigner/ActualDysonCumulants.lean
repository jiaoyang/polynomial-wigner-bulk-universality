import PolynomialWigner.PhysicalBlocks
import PolynomialWigner.ActualCoordinateCovariance

/-!
# Projected Dyson identity with actual Wigner cumulants

The covariance operator, normalization, and error channels are constructed
from the actual Wigner entry cumulants. Combining the finite covariance
calculation with the evaluated pencil removes the abstract covariance
hypothesis from the projected two-resolvent identity.
-/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

private theorem physicalLift_sum {n R ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [Ring R] [Algebra ℂ R] (A : ι → R) :
    (∑ i, physicalLift (n := n) (A i)) = physicalLift (∑ i, A i) := by
  ext p q
  by_cases hpq : p = q <;> simp [physicalLift,Matrix.sum_apply,Matrix.diagonal_apply,hpq]

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- All non-self-energy covariance channels, including the actual diagonal
profile. In the real class this includes the physical transpose term. -/
def actualCovarianceError {d : ℕ} (L : Pencil k d) (N : ℕ)
    (T : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
    Matrix (Fin N) (Fin N) (InternalMatrix d) :=
  if β = .one then
    ∑ r, realCovarianceError (N : ℂ)⁻¹ (L.K r)
      (fun i => (W.diagonalVarianceProfile N r i : ℂ)) T
  else
    ∑ r, complexCovarianceError (N : ℂ)⁻¹ (L.K r)
      (fun i => (W.diagonalVarianceProfile N r i : ℂ)) T

/-- The covariance decomposition is proved for the original Wigner
coordinates and their actual first cumulants in both symmetry classes. -/
theorem actual_covariance_decomposition {d : ℕ} (L : Pencil k d) (N : ℕ) (hN : 0 < N)
    (T : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
    coordinateCovariance (W.entryCoordinateVariance N)
      (fun v => physicalEntryDirection L.K v.1 v.2) T =
    physicalLift (varianceMap L.K (physicalBlockMean (N : ℂ)⁻¹ T)) +
      W.actualCovarianceError L N T := by
  cases β with
  | one =>
    rw [W.actual_coordinate_covariance_real rfl N hN L.K T,Finset.smul_sum]
    simp_rw [real_covariance_mean_error]
    rw [Finset.sum_add_distrib]
    simp only [actualCovarianceError,ite_true]
    congr 1
    ext i j a b
    by_cases hij : i = j <;>
      simp [physicalLift,varianceMap,Matrix.sum_apply,Matrix.diagonal_apply,hij]
  | two =>
    rw [W.actual_coordinate_covariance_complex rfl N hN L.K T,Finset.smul_sum]
    simp_rw [complex_covariance_mean_error]
    rw [Finset.sum_add_distrib]
    simp only [actualCovarianceError,reduceCtorEq,ite_false]
    congr 1
    ext i j a b
    by_cases hij : i = j <;>
      simp [physicalLift,varianceMap,Matrix.sum_apply,Matrix.diagonal_apply,hij]

/-- The projected Dyson identity for an actual Wigner input, with every
second-cumulant coefficient and covariance correction already determined.
The only analytic data are the actual realizing pencil and the two deterministic
Dyson/stability solutions. -/
theorem actual_projected_dyson_identity {d : ℕ} (L : Pencil k d)
    (p : NCPolynomial k) (hL : L.Realizes p) (N : ℕ) (hN : 0 < N)
    (Ms Mt Ba Bb D : InternalMatrix d) (zs zt E F : ℂ) (hs : zs.im ≠ 0) (ω : Ω)
    (hDyson : Ms * (L.K₀-E•distinguished d-varianceMap L.K Ms) = 1)
    (hD : D-varianceMap L.K (Mt*D*Ms) = Bb) :
    let X := fun r => W.X N r ω
    let Gs := L.physicalResolvent zs X
    let Gt := L.physicalResolvent zt X
    let Y := L.physicalTwoResolvent zs zt X Ba
    let a := (N : ℂ)⁻¹
    let U := fun v : EntryIndex k N × Bool => physicalEntryDirection L.K v.1 v.2
    Matrix.trace (Bb * physicalBlockMean a Y) * F =
      (Matrix.trace (D*Ms*Ba*physicalBlockMean a Gt) +
        Matrix.trace (D*Ms*projectedDysonError (varianceMap L.K) (distinguished d) Ms Mt
          (physicalBlockMean a Gs) (physicalBlockMean a Gt) (physicalBlockMean a Y)
          (physicalBlockMean a (W.actualCovarianceError L N Gs*Y+
            W.actualCovarianceError L N Y*Gt)) zs E)) * F +
      Matrix.trace (D*Ms*(physicalBlockMean a (L.physicalRandomPart X*Y) -
        physicalBlockMean a (∑ v, W.entryCoordinateVariance N v •
          (U v * (Gs*U v*Y+Y*U v*Gt))))) * F := by
  apply L.actual_projected_coordinate_identity (N : ℂ)⁻¹ (W.entryCoordinateVariance N)
    (fun v => physicalEntryDirection L.K v.1 v.2) (varianceMap L.K)
    (W.actualCovarianceError L N) (W.actual_covariance_decomposition L N hN)
    (varianceMap_trace_symmetry L.K) Ms Mt Ba Bb D zs zt E F
    (fun r => W.X N r ω) _ hDyson hD
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (hL N _ zs (W.hermitian N · ω) hs).1)

end WignerInput
end PolynomialWigner
