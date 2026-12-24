import PolynomialWigner.SpectralBackgroundBounds

/-! The global coefficient bound (4.44), without any positivity assumption
on either covariance contraction coefficient. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {m : Type*} [Fintype m] [DecidableEq m] {N k : ℕ}

 theorem norm_variance_trace_le_hs (K : Fin k → Matrix m m ℂ)
    (A B : Matrix m m ℂ) (b : Fin k → ℝ)
    (hb : ∀r,0≤b r) (hK : ∀r,L2ActionBound (K r) (b r)) :
    ‖Matrix.trace (varianceMap K A*B)‖≤(∑r,b r^2)*rectangularHS A*rectangularHS B := by
  simp only [varianceMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,Matrix.trace_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑r,b r^2*rectangularHS A*rectangularHS B := by
      apply Finset.sum_le_sum
      intro r hr
      apply (norm_trace_rectangular_mul_le _ _).trans
      apply mul_le_mul_of_nonneg_right _ (rectangularHS_nonneg _)
      have h := rectangularHS_mul_right_le (K r*A) (K r) (hb r) ((hK r).conjTranspose (hb r))
      exact h.trans ((mul_le_mul_of_nonneg_right (rectangularHS_mul_le (K r) A (hb r) (hK r)) (hb r)).trans_eq (by ring))
    _ = _ := by simp only [←Finset.sum_mul]

 theorem physicalOverlap_conjTranspose (V : Matrix (m×Fin N) (Fin N) ℂ) (i j : Fin N) :
    (physicalOverlap V i j).conjTranspose=physicalOverlap V j i :=
  liftedOverlap_conjTranspose _ i j

/-- Each of the two coefficients is bounded by the same overlap energy. -/
theorem overlap_contraction_coefficients_energy_bound (K : Fin k → Matrix m m ℂ)
    (V : Matrix (m×Fin N) (Fin N) ℂ) (b : Fin k → ℝ)
    (hb : ∀r,0≤b r) (hK : ∀r,L2ActionBound (K r) (b r)) (i j : Fin N) :
    ‖Matrix.trace (varianceMap K (physicalOverlap V i j)*physicalOverlap V i j)‖≤
      (∑r,b r^2)*overlapHSSq (physicalOverlap V i j) ∧
    ‖Matrix.trace (varianceMap K (physicalOverlap V i j)*physicalOverlap V j i)‖≤
      (∑r,b r^2)*overlapHSSq (physicalOverlap V i j) := by
  have hs := norm_variance_trace_le_hs K (physicalOverlap V i j) (physicalOverlap V i j) b hb hK
  have hr := norm_variance_trace_le_hs K (physicalOverlap V i j) (physicalOverlap V j i) b hb hK
  rw [←physicalOverlap_conjTranspose V i j,rectangularHS_conjTranspose] at hr
  rw [physicalOverlap_conjTranspose] at hr
  have he : (∑r,b r^2)*rectangularHS (physicalOverlap V i j)*rectangularHS (physicalOverlap V i j)=
      (∑r,b r^2)*overlapHSSq (physicalOverlap V i j) := by
    rw [mul_assoc,←pow_two,rectangularHS_sq]
    rfl
  exact ⟨hs.trans_eq he,hr.trans_eq he⟩

end PolynomialWigner
