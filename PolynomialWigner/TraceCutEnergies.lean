import PolynomialWigner.ActualFullTraceCuts

/-! Exact cyclic trace cuts and their deterministic energy bounds. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- The norm-square energy of a sum is bounded by twice the separate energies. -/
theorem physicalBlockEnergy_add_le {n A : Type*} [Fintype n] [NormedAddCommGroup A]
    (U V : Matrix n n A) : physicalBlockEnergy (U+V) ≤ 2*(physicalBlockEnergy U+physicalBlockEnergy V) := by
  unfold physicalBlockEnergy
  simp only [mul_add,Finset.mul_sum,←Finset.sum_add_distrib,Matrix.add_apply]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (U i j) (V i j)) 2).trans
  nlinarith [sq_nonneg (‖U i j‖-‖V i j‖)]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace TwoResolventTraceData
variable {k d N : ℕ} (T : TwoResolventTraceData d) (P : Pencil k d)

/-- The initial scalar trace cut is exactly the sum of the two cyclic triple words. -/
theorem firstTraceCut_eq_cutTriple (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    T.firstTraceCut P X = T.cutTriple P X false+T.cutTriple P X true := by
  simp only [firstTraceCut,cutTriple,cutSpectral,cutLeft,cutRight,Pencil.physicalTwoResolvent,
    Bool.false_eq_true,if_false,if_true,show (0 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 3) ≠ 1 by decide]
  simp only [Matrix.mul_assoc]

theorem firstTraceCut_energy_le (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    physicalBlockEnergy (T.firstTraceCut P X) ≤
      2*(physicalBlockEnergy (T.cutTriple P X false)+physicalBlockEnergy (T.cutTriple P X true)) := by
  rw [T.firstTraceCut_eq_cutTriple P X]
  exact physicalBlockEnergy_add_le _ _

/-- A common triple energy scale supplies the stronger initial trace scale. -/
theorem firstTraceCut_energy_scale (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (E : ℝ)
    (hE : ∀ b, physicalBlockEnergy (T.cutTriple P X b) ≤ E) :
    physicalBlockEnergy (T.firstTraceCut P X) ≤ 4*E :=
  (T.firstTraceCut_energy_le P X).trans ((mul_le_mul_of_nonneg_left (add_le_add (hE false) (hE true))
    (by norm_num)).trans_eq (by ring))

end TwoResolventTraceData
end PolynomialWigner
