import PolynomialWigner.ActualWordCumulantChannels

/-! The derivative cut constant grows only linearly with the preliminary
entrywise resolvent bound. Its high-moment cost has a fixed polynomial degree. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace Pencil

/-- The only varying input to the finite cut budget is affine in `CG`. -/
theorem coefficientOnlyCutConstant_le_linear (k : ℕ) (M K P₀ CG CY : ℝ)
    (q : ℕ × ℕ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hP : 0 ≤ P₀)
    (hCG : 0 ≤ CG) (hCY : 0 ≤ CY) :
    coefficientOnlyCutConstant k M K P₀ CG CY q ≤
      coefficientOnlyCutConstant k M K P₀ 1 CY q * (1 + CG) := by
  have hc := coefficientCutConstant_nonneg M K P₀ q hM hK hP
  have hd : 0 ≤ 2*(k : ℝ)*(96*P₀*K^3*CY*(M^2*CG+M) +
      8*coefficientCutConstant M K P₀ q*CY*CG) := by positivity
  apply sub_nonneg.mp
  convert hd using 1
  unfold coefficientOnlyCutConstant
  ring

end Pencil

/-- A budget chosen once at `CG = 1` works for every nonnegative `CG`
after multiplication by `1 + CG`. -/
theorem ActualCutBudget.linear_growth {k d L : ℕ} {M K P₀ Q₂ E₂ Q₃ E₃ A : ℝ}
    {B : ℕ × ℕ → ℝ} (h : ActualCutBudget k d L M K P₀ Q₂ E₂ Q₃ E₃ 1 A B)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hP : 0 ≤ P₀) (CG : ℝ) (hCG : 0 ≤ CG) :
    ActualCutBudget k d L M K P₀ Q₂ E₂ Q₃ E₃ CG (A*(1+CG)) B := by
  have hA : 0 ≤ A := le_trans (by norm_num) h.one
  have hle : A ≤ A*(1+CG) := le_mul_of_one_le_right hA (by linarith)
  have hsq : A^2 ≤ (A*(1+CG))^2 := pow_le_pow_left₀ hA hle 2
  refine ⟨h.one.trans hle, ?_, ?_, ?_, ?_, h.coefficient_initial.trans hsq,
    h.trace_initial.trans hsq, ?_, ?_⟩
  · intro q hq; exact (h.coefficient_max q hq).trans hle
  · intro q hq; exact (h.coefficient_square q hq).trans hsq
  · intro q hq; exact (h.trace_max q hq).trans hle
  · intro q hq; exact (h.trace_square q hq).trans hsq
  · intro q hq
    exact (Pencil.coefficientOnlyCutConstant_le_linear k M K P₀ CG (Real.sqrt E₂) q
      hM hK hP hCG (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (h.no_factor q hq) (by positivity))
  · intro q hq; exact (h.cumulant q hq).trans hle

/-- The fixed constant is selected before the preliminary resolvent bound,
and therefore before the matrix size or its spectral parameters. -/
theorem exists_actualCutBudget_linear_growth (k d L : ℕ)
    (M K P₀ Q₂ E₂ Q₃ E₃ : ℝ) (B : ℕ × ℕ → ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hP : 0 ≤ P₀) :
    ∃ A, 1 ≤ A ∧ ∀ CG : ℝ, 0 ≤ CG →
      ActualCutBudget k d L M K P₀ Q₂ E₂ Q₃ E₃ CG (A*(1+CG)) B := by
  obtain ⟨A,hA⟩ := exists_actualCutBudget k d L M K P₀ Q₂ E₂ Q₃ E₃ 1 B
  exact ⟨A,hA.one,fun CG hCG => hA.linear_growth hM hK hP CG hCG⟩

/-- Exact homogeneity of the nonlinear cumulant coefficient. -/
theorem nonlinearCutConstant_mul (m length L : ℕ) (A t : ℝ) :
    nonlinearCutConstant m length L (A*t) =
      nonlinearCutConstant m length L A * t^(2*m+4) := by
  unfold nonlinearCutConstant
  simp only [mul_pow, Finset.sum_mul, mul_assoc]

/-- Explicit fixed polynomial growth for the full nonlinear cut constant. -/
theorem nonlinearCutConstant_linear_growth (m length L : ℕ) (A CG : ℝ) :
    nonlinearCutConstant m length L (A*(1+CG)) =
      nonlinearCutConstant m length L A * (1+CG)^(2*m+4) :=
  nonlinearCutConstant_mul m length L A (1+CG)

/-- In the regime used by stochastic bootstrap, the additive one is absorbed
without changing the growth exponent. -/
theorem nonlinearCutConstant_linear_growth_le_power (m length L : ℕ) (A CG : ℝ)
    (hA : 0 ≤ A) (hCG : 1 ≤ CG) :
    nonlinearCutConstant m length L (A*(1+CG)) ≤
      nonlinearCutConstant m length L (2*A) * CG^(2*m+4) := by
  rw [nonlinearCutConstant_linear_growth, mul_comm (2:ℝ) A, nonlinearCutConstant_mul]
  have hc := nonlinearCutConstant_nonneg m length L A hA
  have hp : (1+CG)^(2*m+4) ≤ (2*CG)^(2*m+4) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  calc
    _ ≤ nonlinearCutConstant m length L A * (2*CG)^(2*m+4) :=
      mul_le_mul_of_nonneg_left hp hc
    _ = _ := by rw [mul_pow]; ring

/-- Choosing the preliminary loss exponent after the moment order leaves
exactly the prescribed arbitrarily small power of the matrix size. -/
theorem nonlinearCutConstant_rpow_loss (m length L N : ℕ) (A ε : ℝ)
    (hA : 0 ≤ A) (hN : 1 ≤ N) (hε : 0 ≤ ε) :
    nonlinearCutConstant m length L (A*(1+(N:ℝ)^(ε/((2*m+4:ℕ):ℝ)))) ≤
      nonlinearCutConstant m length L (2*A) * (N:ℝ)^ε := by
  have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn : 0 < ((2*m+4:ℕ):ℝ) := by positivity
  have hCG : 1 ≤ (N:ℝ)^(ε/((2*m+4:ℕ):ℝ)) :=
    Real.one_le_rpow hNr (div_nonneg hε hn.le)
  have hp : ((N:ℝ)^(ε/((2*m+4:ℕ):ℝ)))^(2*m+4) = (N:ℝ)^ε := by
    rw [← Real.rpow_mul_natCast (show 0≤(N:ℝ) by positivity), div_mul_cancel₀ _ (ne_of_gt hn)]
  simpa only [hp] using nonlinearCutConstant_linear_growth_le_power m length L A
    ((N:ℝ)^(ε/((2*m+4:ℕ):ℝ))) hA hCG

end PolynomialWigner
