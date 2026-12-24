import PolynomialWigner.SchurHighMomentConcentration
import PolynomialWigner.BoundaryAnalytic

/-! Exact averaged self-consistency identities for the original generalized
resolvent. The probabilistic error is displayed as actual Schur fluctuations,
diagonal entries, and minor-to-full trace corrections. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {k d N : ℕ}

/-- Normalized physical trace of the actual generalized resolvent. -/
def Pencil.resolventMean (L : Pencil k d) {n : ℕ} (z : ℂ)
    (X : Fin k → Matrix (Fin n) (Fin n) ℂ) : InternalMatrix d :=
  physicalBlockMean (n : ℂ)⁻¹ (L.physicalResolvent z X)

/-- The exact local Schur error relative to the full normalized trace. -/
def Pencil.schurDysonError (L : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (i : Fin (N+1)) : InternalMatrix d :=
  L.physicalRandomPart X i i + L.minorSelfEnergy z X i - L.variance (L.resolventMean z X)

/-- Actual diagonal resolvents satisfy the Dyson self-consistency relation
with the displayed local source. -/
theorem Pencil.actual_diagonal_approximate_dyson (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (i : Fin (N+1)) :
    (L.constant z - L.variance (L.resolventMean z X)) * L.physicalResolvent z X i i =
      1 + L.schurDysonError z X i * L.physicalResolvent z X i i := by
  calc
    _ = (L.constant z - L.physicalRandomPart X i i - L.minorSelfEnergy z X i) *
        L.physicalResolvent z X i i + L.schurDysonError z X i * L.physicalResolvent z X i i := by
      unfold Pencil.schurDysonError
      noncomm_ring
    _ = _ := by rw [L.actual_minor_schur_equation hL z hz X hX i]

/-- The exact averaged Dyson equation. No fluctuation averaging or local-law
estimate is assumed: the right side is the actual averaged Schur source. -/
theorem Pencil.actual_averaged_approximate_dyson (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) :
    (L.constant z - L.variance (L.resolventMean z X)) * L.resolventMean z X =
      1 + (((N+1 : ℕ) : ℂ)⁻¹) •
        ∑ i, L.schurDysonError z X i * L.physicalResolvent z X i i := by
  have he : (((N+1 : ℕ) : ℂ)⁻¹) • (∑ _i : Fin (N+1), (1 : InternalMatrix d)) = 1 := by
    have hn : ((N+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    ext a b
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Matrix.one_apply]
    by_cases hab : a = b <;> simp [hab,hn]
    simpa only [Nat.cast_add,Nat.cast_one] using inv_mul_cancel₀ hn
  calc
    _ = (((N+1 : ℕ) : ℂ)⁻¹) • ∑ i,
        (L.constant z - L.variance (L.resolventMean z X)) * L.physicalResolvent z X i i := by
      rw [Pencil.resolventMean,physicalBlockMean,Matrix.trace,← Finset.mul_sum,mul_smul_comm]
      rfl
    _ = (((N+1 : ℕ) : ℂ)⁻¹) • ∑ i,
        (1 + L.schurDysonError z X i * L.physicalResolvent z X i i) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact L.actual_diagonal_approximate_dyson hL z hz X hX i
    _ = _ := by rw [Finset.sum_add_distrib,smul_add,he]

namespace WignerInput
open MeasureTheory
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- Minor trace with the same normalization N+1 as the full trace. -/
def minorResolventMean (L : Pencil k d) (z : ℂ) (i : Fin (N+1)) (ω : Ω) : InternalMatrix d :=
  (((N+1 : ℕ) : ℂ)⁻¹) • ∑ j,
    L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i) j j

/-- Exact decomposition into the three sources used in the local-law bootstrap:
diagonal entries, centered minor quadratic fluctuations, and trace removal. -/
theorem schurDysonError_decomposition (L : Pencil k d) (z : ℂ)
    (i : Fin (N+1)) (ω : Ω) :
    L.schurDysonError z (fun r => W.X (N+1) r ω) i =
      L.physicalRandomPart (fun r => W.X (N+1) r ω) i i +
      W.minorSelfEnergyFluctuation L z i ω +
      L.variance (W.minorResolventMean L z i ω - L.resolventMean z (fun r => W.X (N+1) r ω)) := by
  have hs : L.variance (W.minorResolventMean L z i ω - L.resolventMean z (fun r => W.X (N+1) r ω)) =
      (((N+1 : ℕ) : ℂ)⁻¹) • L.variance
        (∑ j, L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i) j j) -
        L.variance (L.resolventMean z (fun r => W.X (N+1) r ω)) := by
    change (varianceMap L.K) (_ - _) = _
    rw [map_sub,minorResolventMean,map_smul]
    rfl
  rw [hs]
  unfold Pencil.schurDysonError minorSelfEnergyFluctuation
  abel

end WignerInput
end PolynomialWigner
