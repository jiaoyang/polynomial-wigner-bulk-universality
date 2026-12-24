import PolynomialWigner_Paper.TracePairs
import PolynomialWigner.ActualJetMajorants

noncomputable section
open Matrix
namespace PolynomialWigner.Paper45
variable {k d N : ℕ}
set_option maxHeartbeats 1000000

theorem directions (P : Pencil k d) (a : EntryIndex k N) (b : Bool) :
    let r := a.1
    let i := a.2.1.1
    let j := a.2.1.2
    physicalBlocks (P.actualHermitianDirections a b) =
      if i=j then (if b then 0 else ordered P r i i)
      else if b then Complex.I • (ordered P r i j - ordered P r j i)
      else ordered P r i j + ordered P r j i := by
  rw [P.physicalBlocks_actualHermitianDirections]
  rfl

theorem gueContraction (P : Pencil k d) (Z : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
    (N:ℂ)⁻¹ • (∑ r, ∑ i, ∑ j, ordered P r i j * Z * ordered P r j i) =
      physicalLift (P.variance (physicalBlockMean (N:ℂ)⁻¹ Z)) := by
  simp only [ordered,reversed_coordinate_contraction]
  ext i j
  by_cases h : i=j <;>
    simp [physicalLift,Pencil.variance,physicalBlockMean,trace,Matrix.smul_apply,
      Matrix.sum_apply,diagonal_apply,h,Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum]

theorem transposeContraction (P : Pencil k d) (Z : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
    (N:ℂ)⁻¹ • (∑ r, ∑ i, ∑ j, ordered P r i j * Z * ordered P r i j) =
      (N:ℂ)⁻¹ • (∑ r, physicalLift (P.K r) * Zᵀ * physicalLift (P.K r)) := by
  simp only [ordered,parallel_coordinate_contraction]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  ext i j
  simp [physicalLift,Matrix.mul_diagonal,Matrix.diagonal_mul]

/-- Lemma 4.6. Transposition acts on the physical indices alone.
The two trace estimates use the same constant for all sizes. -/
theorem covarianceIdentities (P : Pencil k d) (Z A B : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
    (N:ℂ)⁻¹ • (∑ r, ∑ i, ∑ j, ordered P r i j * Z * ordered P r j i) =
      physicalLift (P.variance (physicalBlockMean (N:ℂ)⁻¹ Z)) ∧
    (N:ℂ)⁻¹ • (∑ r, ∑ i, ∑ j, ordered P r i j * Z * ordered P r i j) =
      (N:ℂ)⁻¹ • (∑ r, physicalLift (P.K r) * Zᵀ * physicalLift (P.K r)) ∧
    (∀ r i j, ntr (ordered P r i j * Z) = (N:ℂ)⁻¹ * trace (P.K r * Z j i)) ∧
    ∀ rev : Bool,
      let s := (N:ℂ)⁻¹ * ∑ r, ∑ i, ∑ j,
        ntr (ordered P r i j * A) * ntr ((if rev then ordered P r j i else ordered P r i j)*B)
      s = 1 / (N:ℂ)^3 * ∑ r, pairing (P.K r) A B rev ∧
      ‖s‖ ≤ ((∑ r, (matrixHilbertSchmidt (P.K r))^2) / (N:ℝ)^3) *
        (blockHilbertSchmidt A * blockHilbertSchmidt B) :=
  ⟨gueContraction P Z,transposeContraction P Z,fun r i j => orderedTrace P r i j Z,
    orderedTracePair P A B⟩

#print axioms directions
#print axioms covarianceIdentities
end PolynomialWigner.Paper45
