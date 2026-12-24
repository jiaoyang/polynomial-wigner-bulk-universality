import PolynomialWigner.ActualMomentCoefficientScales

/-! The nonlinear scalar source allocation at the mesoscopic scale. -/
noncomputable section
namespace PolynomialWigner

/-- The nonregular output term has exactly the same lower-moment scale as
the cumulant channels. This includes its product with the averaged error. -/
theorem lower_source_scale {N η ε δ B B₀ B₁ : ℝ}
    (hN : 0 < N) (hη : 0 < η) (hηone : η ≤ 1) (hNη : 1 ≤ N*η)
    (_hε : 0 ≤ ε) (hδ : 1 ≤ δ) (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (herror : ε ≤ δ/(N*η)) (houtput : B ≤ B₀+B₁*δ/(N*η^2)) :
    (η+ε)*B ≤ (2*B₀+2*B₁)*δ^2*(1+1/(N^2*η^3)) := by
  have hδ₀ : 0 ≤ δ := zero_le_one.trans hδ
  have hsmall : δ/(N*η) ≤ δ := (div_le_self hδ₀ hNη)
  have hδsq : δ ≤ δ^2 := by nlinarith
  have honesq : 1 ≤ δ^2 := hδ.trans hδsq
  have hden : 0 ≤ (1 : ℝ)/(N^2*η^3) := by positivity
  calc
    _ ≤ (η+δ/(N*η))*(B₀+B₁*δ/(N*η^2)) :=
      mul_le_mul (add_le_add_left herror _) houtput hB (by positivity)
    _ = B₀*η+B₀*(δ/(N*η))+B₁*(δ/(N*η))+B₁*δ^2*(1/(N^2*η^3)) := by
      field_simp
      ring
    _ ≤ B₀+B₀*δ+B₁*δ+B₁*δ^2*(1/(N^2*η^3)) := by
      gcongr
      exact mul_le_of_le_one_right hB₀ hηone
    _ ≤ B₀*δ^2+B₀*δ^2+B₁*δ^2+B₁*δ^2*(1/(N^2*η^3)) := by
      gcongr
      exact le_mul_of_one_le_right hB₀ honesq
    _ = (2*B₀+B₁)*δ^2+B₁*δ^2*(1/(N^2*η^3)) := by ring
    _ ≤ (2*B₀+2*B₁)*δ^2+(2*B₀+2*B₁)*δ^2*(1/(N^2*η^3)) := by gcongr <;> linarith
    _ = _ := by ring

/-- The deterministic boundary continuation contributes an additional O(eta)
to the averaged resolvent error, with its fixed constant retained. -/
theorem lower_source_scale_with_boundary {N η ε δ B B₀ B₁ CE : ℝ}
    (hN : 0 < N) (hη : 0 < η) (hηone : η ≤ 1) (hNη : 1 ≤ N*η)
    (hδ : 1 ≤ δ) (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hCE : 0 ≤ CE)
    (herror : ε ≤ CE*(η+δ/(N*η))) (houtput : B ≤ B₀+B₁*δ/(N*η^2)) :
    (η+ε)*B ≤ ((1+CE)*(2*B₀+2*B₁))*δ^2*(1+1/(N^2*η^3)) := by
  have hδ₀ : 0 ≤ δ := zero_le_one.trans hδ
  have hdiv : 0 ≤ δ/(N*η) := by positivity
  have hs : η+ε ≤ (1+CE)*(η+δ/(N*η)) := by nlinarith only [herror,hdiv]
  have hh := lower_source_scale hN hη hηone hNη hdiv hδ hB hB₀ hB₁ le_rfl houtput
  calc
    _ ≤ ((1+CE)*(η+δ/(N*η)))*B := mul_le_mul_of_nonneg_right hs hB
    _ = (1+CE)*((η+δ/(N*η))*B) := by ring
    _ ≤ (1+CE)*((2*B₀+2*B₁)*δ^2*(1+1/(N^2*η^3))) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

end PolynomialWigner
