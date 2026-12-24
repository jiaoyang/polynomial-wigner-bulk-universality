import PolynomialWigner.MinimalMicroscopicDecomposition
import PolynomialWigner.WignerPolynomialNorm
import PolynomialWigner.SpectralBackgroundBounds
import PolynomialWigner.MicroscopicReciprocalFamily

/-! A single dimension-independent budget for every actual spectral weight.
It is derived from the Schur lift operator norm, without selecting random
labels or assuming measurability of eigenvectors. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
variable {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

section EntryNorm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A diagonal overlap is bounded by the total energy of its lifted column. -/
theorem norm_physicalSpectralWeight_le_column_energy
    (V : Matrix (m×Fin N) (Fin N) ℂ) (i : Fin N) :
    ‖physicalSpectralWeight V i‖ ≤ ∑a,‖V a i‖^2 := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro a b
  have ha : (∑p,‖V (a,p) i‖^2)≤∑q:m×Fin N,‖V q i‖^2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun q : m => ∑p : Fin N,‖V (q,p) i‖^2)
      (fun q _ => Finset.sum_nonneg fun p _ => sq_nonneg _)
      (Finset.mem_univ a)
  have hb : (∑p,‖V (b,p) i‖^2)≤∑q:m×Fin N,‖V q i‖^2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun q : m => ∑p : Fin N,‖V (q,p) i‖^2)
      (fun q _ => Finset.sum_nonneg fun p _ => sq_nonneg _)
      (Finset.mem_univ b)
  calc
    _ ≤ ∑p,‖V (a,p) i‖*‖V (b,p) i‖ := by
      exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul,norm_star])
    _ ≤ ∑p,(‖V (a,p) i‖^2+‖V (b,p) i‖^2)/2 := by
      apply Finset.sum_le_sum
      intro p hp
      nlinarith [sq_nonneg (‖V (a,p) i‖-‖V (b,p) i‖)]
    _ = ((∑p,‖V (a,p) i‖^2)+(∑p,‖V (b,p) i‖^2))/2 := by
      rw [← Finset.sum_div,Finset.sum_add_distrib]
    _ ≤ _ := by linarith

theorem norm_physicalSpectralWeight_le_action
    (V : Matrix (m×Fin N) (Fin N) ℂ) (v : ℝ) (hV : L2ActionBound V v) (i : Fin N) :
    ‖physicalSpectralWeight V i‖≤v^2 :=
  (norm_physicalSpectralWeight_le_column_energy V i).trans (column_energy_le_action V v hV i)

def spectralWeightCenterNorm (ρ : Matrix m m ℂ) (a₀ : m) : ℝ := ‖(ρ a₀ a₀)⁻¹ • ρ‖

theorem spectralWeightCenterNorm_nonneg (ρ : Matrix m m ℂ) (a₀ : m) :
    0≤spectralWeightCenterNorm ρ a₀ := norm_nonneg _
end EntryNorm

section LiftNorm
open scoped Matrix.L2OpNorm

/-- The fixed canonical Schur lift in its Euclidean operator norm. -/
def minimalSchurLiftSize (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ‖minimalSchurLift p b₀ hb hr B X‖

theorem minimalSchurLiftSize_nonneg (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : 0≤minimalSchurLiftSize p b₀ hb hr B X := norm_nonneg _

theorem minimalSchurLiftSize_action (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    L2ActionBound (minimalSchurLift p b₀ hb hr B X) (minimalSchurLiftSize p b₀ hb hr B X) :=
  l2ActionBound_opNorm _
end LiftNorm

section Budget
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (ρ : InternalMatrix (Fintype.card κ))

def minimalGlobalOverlapBudget (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (minimalSchurLiftSize p b₀ hb hr B X)^2+spectralWeightCenterNorm ρ 0

theorem minimalGlobalOverlapBudget_nonneg (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    0≤minimalGlobalOverlapBudget p b₀ hb hr B ρ X :=
  add_nonneg (sq_nonneg _) (spectralWeightCenterNorm_nonneg ρ 0)

/-- Every actual canonical spectral weight satisfies the same global bound,
including the far-spectrum weights used in Proposition 4.2. -/
theorem minimalOverlapEigenvectors_weight_global_bound (hp : SelfAdjointPolynomial p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r) (i : Fin N) :
    ‖physicalSpectralWeight (minimalOverlapEigenvectors p hp b₀ hb hr B X hX) i-
      (ρ 0 0)⁻¹ • ρ‖≤minimalGlobalOverlapBudget p b₀ hb hr B ρ X := by
  have hV : L2ActionBound (minimalOverlapEigenvectors p hp b₀ hb hr B X hX)
      (minimalSchurLiftSize p b₀ hb hr B X) := by
    have hU := l2ActionBound_unitary
      ((show (evalMatrix p X).IsHermitian from hp N X hX).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
      (unitary.coe_star_mul_self _)
    simpa only [mul_one] using (minimalSchurLiftSize_action p b₀ hb hr B X).mul hU
  exact (norm_sub_le _ _).trans
    (add_le_add_right (norm_physicalSpectralWeight_le_action _ _ hV i) _)
end Budget

namespace WignerInput
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (ρ : InternalMatrix (Fintype.card κ))

/-- Original Wigner input moments imply a global spectral weight budget of
stochastic size one. There is no eigenvector measurability premise. -/
theorem minimalGlobalOverlapBudget_stochasticallyDominated :
    StochasticallyDominated μ
      (fun N ω => minimalGlobalOverlapBudget p b₀ hb hr B ρ (fun r => W.X N r ω))
      (fun _ => 1) := by
  have hV : StochasticallyDominated μ
      (fun N ω => minimalSchurLiftSize p b₀ hb hr B (fun r => W.X N r ω)) (fun _ => 1) :=
    W.minimalSchurLift_stochasticallyDominated p b₀ hb hr B
  have hV2 : StochasticallyDominated μ
      (fun N ω => minimalSchurLiftSize p b₀ hb hr B (fun r => W.X N r ω)^2) (fun _ => 1) := by
    simpa only [pow_two,one_mul] using hV.mul hV
  have hC : StochasticallyDominated μ
      (fun _ _ => spectralWeightCenterNorm ρ 0) (fun _ => 1) :=
    stochasticallyDominated_const _
  exact hV2.add_one_scale hC

end WignerInput
end PolynomialWigner
