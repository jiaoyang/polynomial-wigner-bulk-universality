import PolynomialWigner.PhysicalOverlapRows

/-! Row and column summability for both actual scalar contraction coefficients. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {m : Type*} [Fintype m] [DecidableEq m] {N k : ℕ}

 theorem overlap_coefficient_row_bound (V : Matrix (m×Fin N) (Fin N) ℂ)
    (c : Fin N → Fin N → ℂ) (A v : ℝ) (hA : 0≤A) (hv : 0≤v)
    (hV : L2ActionBound V v)
    (hc : ∀i j,‖c i j‖≤A*overlapHSSq (physicalOverlap V i j)) (i : Fin N) :
    (∑j,‖c i j‖)≤A*(Fintype.card m : ℝ)*v^4 := by
  calc
    _ ≤ ∑j,A*overlapHSSq (physicalOverlap V i j) := Finset.sum_le_sum fun j _=>hc i j
    _ = A*∑j,overlapHSSq (physicalOverlap V i j) := (Finset.mul_sum _ _ _).symm
    _ ≤ A*((Fintype.card m : ℝ)*v^4) := mul_le_mul_of_nonneg_left (physicalOverlap_row_energy_bound V v hv hV i) hA
    _ = _ := by ring

 theorem overlap_coefficient_column_bound (V : Matrix (m×Fin N) (Fin N) ℂ)
    (c : Fin N → Fin N → ℂ) (A v : ℝ) (hA : 0≤A) (hv : 0≤v)
    (hV : L2ActionBound V v)
    (hc : ∀i j,‖c i j‖≤A*overlapHSSq (physicalOverlap V i j)) (j : Fin N) :
    (∑i,‖c i j‖)≤A*(Fintype.card m : ℝ)*v^4 := by
  calc
    _ ≤ ∑i,A*overlapHSSq (physicalOverlap V i j) := Finset.sum_le_sum fun i _=>hc i j
    _ = A*∑i,overlapHSSq (physicalOverlap V i j) := (Finset.mul_sum _ _ _).symm
    _ ≤ A*((Fintype.card m : ℝ)*v^4) := mul_le_mul_of_nonneg_left (physicalOverlap_column_energy_bound V v hv hV j) hA
    _ = _ := by ring

 theorem actual_overlap_coefficient_rows (K : Fin k → Matrix m m ℂ)
    (V : Matrix (m×Fin N) (Fin N) ℂ) (b : Fin k → ℝ) (v : ℝ)
    (hb : ∀r,0≤b r) (hv : 0≤v) (hK : ∀r,L2ActionBound (K r) (b r))
    (hV : L2ActionBound V v) (i : Fin N) :
    (∑j,‖Matrix.trace (varianceMap K (physicalOverlap V i j)*physicalOverlap V i j)‖)≤
      (∑r,b r^2)*(Fintype.card m : ℝ)*v^4 ∧
    (∑j,‖Matrix.trace (varianceMap K (physicalOverlap V i j)*physicalOverlap V j i)‖)≤
      (∑r,b r^2)*(Fintype.card m : ℝ)*v^4 := by
  constructor
  · exact overlap_coefficient_row_bound V _ _ v (by positivity) hv hV
      (fun a b'=>(overlap_contraction_coefficients_energy_bound K V b hb hK a b').1) i
  · exact overlap_coefficient_row_bound V _ _ v (by positivity) hv hV
      (fun a b'=>(overlap_contraction_coefficients_energy_bound K V b hb hK a b').2) i

 theorem actual_overlap_coefficient_columns (K : Fin k → Matrix m m ℂ)
    (V : Matrix (m×Fin N) (Fin N) ℂ) (b : Fin k → ℝ) (v : ℝ)
    (hb : ∀r,0≤b r) (hv : 0≤v) (hK : ∀r,L2ActionBound (K r) (b r))
    (hV : L2ActionBound V v) (j : Fin N) :
    (∑i,‖Matrix.trace (varianceMap K (physicalOverlap V i j)*physicalOverlap V i j)‖)≤
      (∑r,b r^2)*(Fintype.card m : ℝ)*v^4 ∧
    (∑i,‖Matrix.trace (varianceMap K (physicalOverlap V i j)*physicalOverlap V j i)‖)≤
      (∑r,b r^2)*(Fintype.card m : ℝ)*v^4 := by
  constructor
  · exact overlap_coefficient_column_bound V _ _ v (by positivity) hv hV
      (fun a b'=>(overlap_contraction_coefficients_energy_bound K V b hb hK a b').1) j
  · exact overlap_coefficient_column_bound V _ _ v (by positivity) hv hV
      (fun a b'=>(overlap_contraction_coefficients_energy_bound K V b hb hK a b').2) j

end PolynomialWigner
