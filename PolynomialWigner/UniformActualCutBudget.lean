import PolynomialWigner.ActualWordCumulantChannels

/-! Uniform finite cut constants for bounded, varying projected functionals. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace Pencil

theorem coefficientCutConstant_mono_functional (M K P Q : ℝ) (q : ℕ × ℕ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hPQ : P ≤ Q) :
    coefficientCutConstant M K P q ≤ coefficientCutConstant M K Q q := by
  have hb := SupportedResolventWord.boundConstant_nonneg M (8*K) hM (by positivity)
    (SupportedResolventWord.mixedRegular q)
  unfold coefficientCutConstant
  gcongr

theorem coefficientOnlyCutConstant_mono_functional (k : ℕ) (M K P Q CG CY : ℝ) (q : ℕ × ℕ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hCG : 0 ≤ CG) (hCY : 0 ≤ CY) (hPQ : P ≤ Q) :
    coefficientOnlyCutConstant k M K P CG CY q ≤ coefficientOnlyCutConstant k M K Q CG CY q := by
  have hc := coefficientCutConstant_mono_functional M K P Q q hM hK hPQ
  unfold coefficientOnlyCutConstant
  gcongr

end Pencil

/-- A bound on the norm of the projected functional suffices to use the
same cut constant for every matrix size and spectral parameter. -/
theorem ActualCutBudget.mono_functional {k d L : ℕ} {M K P Q Q₂ E₂ Q₃ E₃ CG C : ℝ}
    {B : ℕ × ℕ → ℝ} (h : ActualCutBudget k d L M K Q Q₂ E₂ Q₃ E₃ CG C B)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hP : 0 ≤ P) (hPQ : P ≤ Q)
    (hQ₂ : 0 ≤ Q₂) (hE₂ : 0 ≤ E₂) (hCG : 0 ≤ CG) :
    ActualCutBudget k d L M K P Q₂ E₂ Q₃ E₃ CG C B := by
  have hc (q) := Pencil.coefficientCutConstant_mono_functional M K P Q q hM hK hPQ
  have hc0 (q) := Pencil.coefficientCutConstant_nonneg M K P q hM hK hP
  have hQ : 0 ≤ Q := hP.trans hPQ
  refine ⟨h.one,?_,?_,h.trace_max,h.trace_square,?_,h.trace_initial,?_,h.cumulant⟩
  · intro q hq
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc q) (by norm_num)) hQ₂).trans
      (h.coefficient_max q hq)
  · intro q hq
    apply le_trans _ (h.coefficient_square q hq)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hc0 q) (hc q) 2) (by positivity)) hE₂
  · apply le_trans _ h.coefficient_initial
    gcongr
  · intro q hq
    exact (Pencil.coefficientOnlyCutConstant_mono_functional k M K P Q CG (Real.sqrt E₂) q hM hK hCG
      (Real.sqrt_nonneg _) hPQ).trans (h.no_factor q hq)

end PolynomialWigner
