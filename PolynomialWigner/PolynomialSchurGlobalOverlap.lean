import PolynomialWigner.PolynomialSchurSpectral
import PolynomialWigner.PolynomialSchurNorm
import PolynomialWigner.MinimalGlobalOverlapBudget

/-! A dimension-independent bound on every spectral weight of an arbitrary
polynomial Schur linearization, derived from its fixed polynomial lift. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Pencil.PolynomialSchurRealization
variable {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {L : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
variable (S : L.PolynomialSchurRealization p)

variable (ρ : InternalMatrix (Fintype.card κ))

def globalOverlapBudget (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (S.schurLiftSize X)^2+spectralWeightCenterNorm ρ 0

theorem globalOverlapBudget_nonneg (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    0≤S.globalOverlapBudget ρ X :=
  add_nonneg (sq_nonneg _) (spectralWeightCenterNorm_nonneg ρ 0)

/-- Every actual canonical spectral weight satisfies the same global bound,
including the far-spectrum weights used in Proposition 4.2. -/
theorem overlapEigenvectors_weight_global_bound (hp : SelfAdjointPolynomial p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r) (i : Fin N) :
    ‖physicalSpectralWeight (S.overlapEigenvectors hp X hX) i-
      (ρ 0 0)⁻¹ • ρ‖≤S.globalOverlapBudget ρ X := by
  have hV : L2ActionBound (S.overlapEigenvectors hp X hX)
      (S.schurLiftSize X) := by
    have hU := l2ActionBound_unitary
      ((show (evalMatrix p X).IsHermitian from hp N X hX).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
      (unitary.coe_star_mul_self _)
    simpa only [mul_one] using (S.schurLiftSize_action X).mul hU
  exact (norm_sub_le _ _).trans
    (add_le_add_right (norm_physicalSpectralWeight_le_action _ _ hV i) _)

variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

theorem globalOverlapBudget_stochasticallyDominated :
    StochasticallyDominated μ
      (fun N ω => S.globalOverlapBudget ρ (fun r => W.X N r ω)) (fun _ => 1) := by
  have hV := S.schurLift_stochasticallyDominated W
  have hV2 : StochasticallyDominated μ
      (fun N ω => S.schurLiftSize (fun r => W.X N r ω)^2) (fun _ => 1) := by
    simpa only [pow_two,one_mul] using hV.mul hV
  have hC : StochasticallyDominated μ
      (fun _ _ => spectralWeightCenterNorm ρ 0) (fun _ => 1) :=
    stochasticallyDominated_const _
  exact hV2.add_one_scale hC

end Pencil.PolynomialSchurRealization
end PolynomialWigner
