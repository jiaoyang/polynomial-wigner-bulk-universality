import PolynomialWigner_Paper.Window
import PolynomialWigner.SpectralBackgroundBounds
import PolynomialWigner.SchurWordBounds

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
set_option maxHeartbeats 1100000

def centered (Q B : Matrix α α ℂ) (o : α) : Matrix α α ℂ :=
  B - (trace (B*Q) / Q o o) • stdBasisMatrix o o 1

theorem centeredPairing (Q B T : Matrix α α ℂ) (o : α) :
    trace (centered Q B o * T) = trace (B * (T - (T o o / Q o o) • Q)) := by
  rw [centered,Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,trace_coordinate_matrix,
    Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem traceSq (B T : Matrix α α ℂ) :
    ‖trace (B*T)‖^2 ≤ (Fintype.card α : ℝ) * ‖B‖^2 * overlapHSSq T := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_trace_rectangular_mul_le B T) 2).trans
  rw [mul_pow,rectangularHS_sq,rectangularHS_sq]
  exact mul_le_mul_of_nonneg_right
    (entryEnergy_le_card_action B _ ((l2ActionBound_opNorm B).conjTranspose (norm_nonneg _)))
      (entryEnergy_nonneg _)

theorem centeredEstimate (x : Fin N → ℝ) (η : ℝ)
    (V : Matrix (α × Fin N) (Fin N) ℂ) (Q : Matrix α α ℂ) (o : α)
    (hV : ∀ i j, physicalOverlap V i j o o = if i = j then 1 else 0)
    (B : Matrix α α ℂ) :
    testMass x η V (centered Q B o) ≤
      (Fintype.card α : ℝ)*‖B‖^2 * windowError x η V Q o := by
  rw [testMass,windowError,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ij _
  split
  · rw [← physicalOverlap_trace,centeredPairing,hV]
    exact traceSq _ _
  · rw [mul_zero]

/-- Lemma 5.1, with the Euclidean operator norm and the exact dimension factor. -/
theorem regularCoordinates (x : Fin N → ℝ) (η : ℝ)
    (V : Matrix (α × Fin N) (Fin N) ℂ) (Q : Matrix α α ℂ) (o : α) (hq : Q o o ≠ 0)
    (hV : ∀ i j, physicalOverlap V i j o o = if i = j then 1 else 0) :
    (∀ a b, trace (Q * regularCoordinate Q o a b) = 0 ∧
      regularCoordinate Q o a b = centered Q (stdBasisMatrix b a 1) o ∧
      ∀ i j, (Vᴴ * kronecker (regularCoordinate Q o a b) (1 : Matrix (Fin N) (Fin N) ℂ) * V) j i =
        physicalOverlap V i j a b - (if i=j then 1 else 0) * (Q a b / Q o o)) ∧
    windowError x η V Q o = ∑ a, ∑ b, testMass x η V (regularCoordinate Q o a b) ∧
    ∀ B, testMass x η V (centered Q B o) ≤
      (Fintype.card α : ℝ)*‖B‖^2 * windowError x η V Q o := by
  refine ⟨?_,windowError_eq_sum x η V Q o hV,centeredEstimate x η V Q o hV⟩
  intro a b
  refine ⟨regularCoordinate_regular Q o a b hq,?_,?_⟩
  · rw [centered,trace_coordinate_matrix]; rfl
  · intro i j
    rw [← physicalOverlap_trace,regularCoordinate_pairing,hV,mul_comm]
#print axioms regularCoordinates
end PolynomialWigner.Paper45
