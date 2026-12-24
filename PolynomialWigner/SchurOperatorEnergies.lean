import PolynomialWigner.SchurHighImaginary
import PolynomialWigner.SchurWordBounds

/-! Rough Schur coefficient bounds from Euclidean operator bounds. These
initialize the concentration bootstrap without any local-law assumption. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

 theorem physicalBlocks_norm_le_of_action
    (A : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (B : ℝ) (hB : 0≤B) (hA : L2ActionBound A B) (i j : Fin N) :
    ‖physicalBlocks A i j‖≤B := by
  apply (Matrix.norm_le_iff hB).mpr
  intro α γ
  exact hA.entry_norm_le hB (α,i) (γ,j)

 theorem physicalBlocks_row_energy_le_of_action
    (A : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (B : ℝ) (hA : L2ActionBound A.conjTranspose B) (i : Fin N) :
    (∑ j, entryEnergy (physicalBlocks A i j))≤(d+1:ℝ)*B^2 := by
  rw [physicalBlocks_row_energy]
  calc
    _ ≤ ∑ _α : Fin (d+1),B^2 := Finset.sum_le_sum (fun α _=>rowEnergy_le_action A B hA (α,i))
    _ = _ := by simp

 theorem physicalBlocks_column_energy_le_of_action
    (A : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (B : ℝ) (hA : L2ActionBound A B) (j : Fin N) :
    (∑ i, entryEnergy (physicalBlocks A i j))≤(d+1:ℝ)*B^2 := by
  rw [physicalBlocks_column_energy]
  calc
    _ ≤ ∑ _γ : Fin (d+1),B^2 := Finset.sum_le_sum (fun γ _=>rowEnergy_le_action A.conjTranspose B
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hA) (γ,j))
    _ = _ := by simp

 theorem physicalBlocks_total_energy_le_of_action
    (A : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (B : ℝ) (hA : L2ActionBound A.conjTranspose B) :
    (∑ i, ∑ j, entryEnergy (physicalBlocks A i j))≤(N:ℝ)*(d+1:ℝ)*B^2 := by
  calc
    _ ≤ ∑ _i : Fin N,(d+1:ℝ)*B^2 :=
      Finset.sum_le_sum (fun i _=>physicalBlocks_row_energy_le_of_action A B hA i)
    _ = _ := by simp; ring

namespace Pencil.SchurRepresentation
variable {P : Pencil k d} {X : Fin k→Matrix (Fin N) (Fin N) ℂ}

/-- A dimension-free rough bound valid at every positive height. -/
theorem inverse_l2_bound_allHeight (S : P.SchurRepresentation X)
    (E η a v : ℝ) (hη : 0<η) (ha : 0≤a) (hv : 0≤v)
    (hD : L2ActionBound S.D a) (hV : L2ActionBound S.V v) :
    L2ActionBound (P.evaluate ((E:ℂ)+(η:ℂ)*Complex.I) X)⁻¹ (2*(a+v^2/η)) := by
  rw [S.inverse_eq _ (by simpa using hη.ne')]
  have h := hD.add ((hV.mul (l2ActionBound_hermitian_resolvent S.H S.hermitian_H E η hη.ne')).mul
    (hV.conjTranspose hv)) ha (by positivity)
  convert h using 1
  rw [abs_of_pos hη,div_eq_mul_inv]
  ring
end Pencil.SchurRepresentation

 theorem Pencil.quadratic_coefficient_energy_of_action (P : Pencil k d) (z : ℂ)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (B : ℝ)
    (hG : L2ActionBound ((P.evaluate z X)⁻¹).conjTranspose B)
    (α γ : Fin (d+1)) :
    coefficientSquareSum (P.minorQuadraticCoefficient (P.physicalResolvent z X) α γ)≤
      P.schurCoefficientEnergyConstant*((N:ℝ)*(d+1:ℝ)*B^2) :=
  (P.minorQuadraticCoefficient_energy_le _ α γ).trans
    (mul_le_mul_of_nonneg_left (physicalBlocks_total_energy_le_of_action _ B hG)
      P.schurCoefficientEnergyConstant_nonneg)

 theorem Pencil.linear_coefficient_energy_of_action (P : Pencil k d) (z : ℂ)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (B : ℝ)
    (hG : L2ActionBound (P.evaluate z X)⁻¹ B)
    (j : Fin N) (α γ : Fin (d+1)) :
    linearCoefficientEnergy (P.minorLinearCoefficient (P.physicalResolvent z X) j α γ)≤
      (∑ r, entryEnergy (P.K r))*((d+1:ℝ)*B^2) :=
  (P.minorLinearCoefficient_energy_le _ j α γ).trans
    (mul_le_mul_of_nonneg_left (physicalBlocks_column_energy_le_of_action _ B hG j)
      (Finset.sum_nonneg (fun _ _=>entryEnergy_nonneg _)))

/-- Rank removal costs N⁻¹ times only rough operator and Schur bounds. -/
theorem Pencil.trace_removal_bound_of_action (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (z : ℂ) (hz : z.im≠0)
    (X : Fin k→Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀r,(X r).conjTranspose=X r)
    (B S : ℝ) (hB : 0≤B) (hS : 0≤S)
    (hG : L2ActionBound (P.evaluate z X)⁻¹ B)
    (i : Fin (N+1)) (hSchur : ‖P.actualSchurComplement z X i‖≤S) :
    ‖P.resolventMean z X-(((N+1:ℕ):ℂ)⁻¹) •
      ∑ j, P.physicalResolvent z (inputMinor X i) j j‖≤
      (((N+1:ℕ):ℝ)⁻¹)*(B+(d+1:ℝ)^3*S*B^2) := by
  let G := P.physicalResolvent z X
  have hr : (∑ j, ‖G i (i.succAbove j)‖^2)≤(d+1:ℝ)*B^2 := by
    have h := (Finset.sum_le_sum (fun j (_ : j∈Finset.univ)=>internalMatrix_norm_sq_le_energy (G i j))).trans
      (physicalBlocks_row_energy_le_of_action _ B (hG.conjTranspose hB) i)
    rw [Fin.sum_univ_succAbove _ i] at h
    linarith [sq_nonneg ‖G i i‖]
  have hc : (∑ j, ‖G (i.succAbove j) i‖^2)≤(d+1:ℝ)*B^2 := by
    have h := (Finset.sum_le_sum (fun j (_ : j∈Finset.univ)=>internalMatrix_norm_sq_le_energy (G j i))).trans
      (physicalBlocks_column_energy_le_of_action _ B hG i)
    rw [Fin.sum_univ_succAbove _ i] at h
    linarith [sq_nonneg ‖G i i‖]
  have hroot : Real.sqrt (∑ j, ‖G (i.succAbove j) i‖^2)*Real.sqrt (∑ j, ‖G i (i.succAbove j)‖^2)≤(d+1:ℝ)*B^2 := by
    apply (mul_le_mul (Real.sqrt_le_sqrt hc) (Real.sqrt_le_sqrt hr)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    rw [←pow_two,Real.sq_sqrt (by positivity)]
  apply (P.resolventMean_sub_minor_mean_norm_le hP z hz X hX i).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add (physicalBlocks_norm_le_of_action _ B hB hG i i)
  calc
    _ = (d+1:ℝ)^2*‖P.actualSchurComplement z X i‖*
      (Real.sqrt (∑ j, ‖G (i.succAbove j) i‖^2)*Real.sqrt (∑ j, ‖G i (i.succAbove j)‖^2)) := by ring
    _ ≤ (d+1:ℝ)^2*S*((d+1:ℝ)*B^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hSchur (sq_nonneg _)) hroot (by positivity) (by positivity)
    _ = _ := by ring

end PolynomialWigner
