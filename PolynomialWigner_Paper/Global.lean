import PolynomialWigner_Paper.Schur
import PolynomialWigner.PhysicalOverlapRows

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
  (S : P.PolynomialSchurRealization p)

theorem euclidean_le_hs {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    ‖A‖ ≤ rectangularHS A := by
  apply l2OpNorm_le_of_action _ _ (rectangularHS_nonneg _)
  intro x
  rw [rectangularHS_sq, entryEnergy, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h : ‖A.mulVec x i‖ ≤ ∑ j, ‖A i j‖*‖x j‖ := by
    simpa only [Matrix.mulVec, dotProduct, norm_mul] using
      (norm_sum_le Finset.univ (fun j => A i j * x j))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖x j‖))

def GlobalBounds {m : Type*} [Fintype m] [DecidableEq m]
    (V : Matrix (m × Fin N) (Fin N) ℂ) (C : ℝ) : Prop :=
  (∀ i, (∑ j, overlapHSSq (physicalOverlap V i j)) ≤ C) ∧
  (∀ j, (∑ i, overlapHSSq (physicalOverlap V i j)) ≤ C) ∧
  (∀ i, ‖physicalOverlap V i i‖ ≤ C)

/-- Lemma 5.4. Uniform even over isometries unrelated to the spectral basis. -/
theorem globalOverlaps (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (X : Fin k → Matrix (Fin N) (Fin N) ℂ),
      (∀ r, ‖X r‖ ≤ C₀) → ∀ U : Matrix (Fin N) (Fin N) ℂ, Uᴴ*U=1 →
      GlobalBounds (S.schurLift X * U) C := by
  obtain ⟨B,hB,h⟩ := coefficientBounds S C₀
  let d : ℝ := Fintype.card (Fin (Fintype.card κ + 1))
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let A := d*B^4
  have ha : 0 ≤ A := mul_nonneg hd (by positivity)
  refine ⟨1 + A, by positivity, ?_⟩
  intro N _ X hx U hu
  have hl := (le_add_of_nonneg_left (norm_nonneg _)).trans (h N X hx)
  have hv : L2ActionBound (S.schurLift X * U) B := by
    simpa only [mul_one] using
      ((S.schurLiftSize_action X).mono (norm_nonneg _) hl).mul (l2ActionBound_unitary U hu)
  have hr := physicalOverlap_row_energy_bound _ B hB.le hv
  have hc := physicalOverlap_column_energy_bound _ B hB.le hv
  have hh : A ≤ 1 + A := by linarith
  refine ⟨fun i => (hr i).trans hh, fun j => (hc j).trans hh, ?_⟩
  intro i
  let V := S.schurLift X * U
  have he : entryEnergy (physicalOverlap V i i) ≤ A :=
    (Finset.single_le_sum (f:=fun j => overlapHSSq (physicalOverlap V i j))
      (fun j _ => entryEnergy_nonneg _) (Finset.mem_univ i)).trans (hr i)
  have hpos : 0 ≤ ‖physicalOverlap V i i‖ := norm_nonneg _
  have hs : ‖physicalOverlap V i i‖^2 ≤ A :=
    (pow_le_pow_left₀ hpos (euclidean_le_hs (physicalOverlap V i i)) 2).trans
      (by rw [rectangularHS_sq]; exact he)
  change ‖physicalOverlap V i i‖ ≤ _
  nlinarith [sq_nonneg (‖physicalOverlap V i i‖ - 1/2)]

#print axioms globalOverlaps
end PolynomialWigner.Paper45
