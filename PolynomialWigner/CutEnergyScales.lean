import PolynomialWigner.TraceCutEnergies

/-! Quantitative conversion from actual word energies to the two cut scales. -/
noncomputable section
namespace PolynomialWigner

/-- Initial cuts keep the extra inverse square-root of matrix size. -/
theorem initial_full_cut_scale (N s : ℕ) (n η Z A B D C E : ℝ)
    (hn : 1 ≤ n) (hnN : n^2=(N : ℝ)) (hη : 0 < η) (hZ : 0 ≤ Z)
    (hA : 0 ≤ A) (hE : E ≤ B*(N : ℝ)*Z/(η^s)^2)
    (hC : A*D^2*B ≤ C^2) :
    A*((N : ℝ)⁻¹*D)^2*E ≤ (C*Real.sqrt Z/η^s*n⁻¹)^2 := by
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hN : (N : ℝ) ≠ 0 := by rw [←hnN]; positivity
  have hηs : η^s ≠ 0 := pow_ne_zero _ hη.ne'
  calc
    _ ≤ A*((N : ℝ)⁻¹*D)^2*(B*(N : ℝ)*Z/(η^s)^2) :=
      mul_le_mul_of_nonneg_left hE (mul_nonneg hA (sq_nonneg _))
    _ = (A*D^2*B)*(Z/(n^2*(η^s)^2)) := by rw [←hnN]; field_simp [hn0.ne',hηs] <;> ring_nf <;> simp
    _ ≤ C^2*(Z/(n^2*(η^s)^2)) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt hZ]; field_simp [hn0.ne',hηs] <;> ring_nf <;> simp

/-- Repeated-site cuts lose at most one matrix dimension, which cancels
against the regular word energy's physical dimension. -/
theorem repeated_full_cut_scale (N s : ℕ) (n η Z A B D C E : ℝ)
    (hn : 1 ≤ n) (hnN : n^2=(N : ℝ)) (hη : 0 < η) (hZ : 0 ≤ Z)
    (hA : 0 ≤ A) (hE0 : 0 ≤ E) (hE : E ≤ B*(N : ℝ)*Z/(η^s)^2)
    (hC : 2*A*D^2*B ≤ C^2) :
    A*((N : ℝ)⁻¹*D)^2*((N : ℝ)+1)*E ≤ (C*Real.sqrt Z/η^s)^2 := by
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hN : (N : ℝ) ≠ 0 := by rw [←hnN]; positivity
  have hN1 : (1 : ℝ) ≤ N := by rw [←hnN]; nlinarith
  have hηs : η^s ≠ 0 := pow_ne_zero _ hη.ne'
  calc
    _ ≤ A*((N : ℝ)⁻¹*D)^2*(2*(N : ℝ))*E := by gcongr; linarith
    _ ≤ A*((N : ℝ)⁻¹*D)^2*(2*(N : ℝ))*(B*(N : ℝ)*Z/(η^s)^2) := by gcongr
    _ = (2*A*D^2*B)*(Z/(η^s)^2) := by field_simp [hn0.ne',hηs] <;> ring_nf <;> simp
    _ ≤ C^2*(Z/(η^s)^2) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [div_pow,mul_pow,Real.sq_sqrt hZ]; ring

/-- Maximum cuts have precisely one normalized physical trace. -/
theorem maximum_full_cut_scale (N s : ℕ) (n η D Q C : ℝ)
    (hnN : n^2=(N : ℝ)) (hη : 0 < η) (hC : D*Q ≤ C) :
    (N : ℝ)⁻¹*D*(Q/η^s) ≤ C/(n^2*η^s) := by
  calc
    _ = (D*Q)/(n^2*η^s) := by rw [←hnN]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hC (by positivity)

end PolynomialWigner
