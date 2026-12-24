import PolynomialWigner.SchurCutoffGrowth
import PolynomialWigner.ActualCutBudgetGrowth
import Mathlib.Tactic.FinCases

/-! A single actual derivative-cut budget with polynomial dependence on the
input cutoff. This allows all finitely many constants to use the same small
power of N in the weak two-resolvent moment argument. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem CutoffPolynomialBound.common_constant {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i∈s,CutoffPolynomialBound (f i)) :
    ∃ A : ℝ → ℝ, CutoffPolynomialBound A ∧ ∀ R : ℝ,
      1≤A R ∧ ∀ i∈s,f i R≤A R ∧ f i R≤(A R)^2 := by
  let A := fun R => 1+∑ i∈s,|f i R|
  refine ⟨A,(CutoffPolynomialBound.const 1).add
    (CutoffPolynomialBound.sum s (fun i R => |f i R|) (fun i hi => (hf i hi).abs)),?_⟩
  intro R
  have hsum : 0≤∑ i∈s,|f i R| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hA : 1≤A R := by dsimp [A]; linarith
  refine ⟨hA,?_⟩
  intro i hi
  have hb : |f i R|≤∑ j∈s,|f j R| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (f j R)) hi
  have hc : f i R≤A R := by dsimp [A]; linarith [le_abs_self (f i R)]
  exact ⟨hc,hc.trans (by nlinarith)⟩

theorem coefficientOnlyCutConstant_cutoffPolynomialBound
    (k : ℕ) (M K P₀ : ℝ) (q : ℕ × ℕ) {CG CY : ℝ → ℝ}
    (hCG : CutoffPolynomialBound CG) (hCY : CutoffPolynomialBound CY) :
    CutoffPolynomialBound (fun R => Pencil.coefficientOnlyCutConstant k M K P₀
      (CG R) (CY R) q) := by
  unfold Pencil.coefficientOnlyCutConstant
  exact (CutoffPolynomialBound.const (2*(k:ℝ))).mul
    ((((CutoffPolynomialBound.const (96*P₀*K^3)).mul hCY).mul
      ((CutoffPolynomialBound.const (M^2)).add ((CutoffPolynomialBound.const M).mul hCG))).add
      ((CutoffPolynomialBound.const (8*Pencil.coefficientCutConstant M K P₀ q)).mul hCY))

/-- All eight cut channels have one polynomially growing budget. Its degree
and coefficients are independent of physical dimension and spectral data. -/
theorem exists_actualCutBudget_cutoffPolynomialBound (k d L : ℕ) (M K P₀ : ℝ)
    (Q₂ E₂ Q₃ E₃ CG : ℝ → ℝ) (B : ℕ × ℕ → ℝ)
    (hQ₂ : CutoffPolynomialBound Q₂) (hE₂ : CutoffPolynomialBound E₂)
    (hQ₃ : CutoffPolynomialBound Q₃) (hE₃ : CutoffPolynomialBound E₃)
    (hCG : CutoffPolynomialBound CG) :
    ∃ A : ℝ → ℝ, CutoffPolynomialBound A ∧ ∀ R : ℝ,
      ActualCutBudget k d L M K P₀ (Q₂ R) (E₂ R) (Q₃ R) (E₃ R) (CG R) (A R) B := by
  let f : Fin 8 × (ℕ × ℕ) → ℝ → ℝ := fun t R =>
    ![4*Pencil.coefficientCutConstant M K P₀ t.2*Q₂ R,
      32*(k:ℝ)*(Pencil.coefficientCutConstant M K P₀ t.2)^2*E₂ R,
      tripleCutConstant M K ‖internalTraceFunctional d‖ t.2*(8*Q₃ R+32*(Q₂ R)^2),
      128*(k:ℝ)*(tripleCutConstant M K ‖internalTraceFunctional d‖ t.2)^2*
        (2*E₃ R+32*(Q₂ R)^2*E₂ R),
      8*(k:ℝ)*(P₀*K)^2*E₂ R,
      32*(k:ℝ)*(‖internalTraceFunctional d‖*K)^2*E₃ R,
      Pencil.coefficientOnlyCutConstant k M K P₀ (CG R) (Real.sqrt (E₂ R)) t.2,
      B t.2] t.1
  have hf (t : Fin 8 × (ℕ × ℕ)) : CutoffPolynomialBound (f t) := by
    rcases t with ⟨i,q⟩
    fin_cases i
    · exact (CutoffPolynomialBound.const _).mul hQ₂
    · exact (CutoffPolynomialBound.const _).mul hE₂
    · exact (CutoffPolynomialBound.const _).mul
        (((CutoffPolynomialBound.const 8).mul hQ₃).add
          ((CutoffPolynomialBound.const 32).mul (hQ₂.pow 2)))
    · exact (CutoffPolynomialBound.const _).mul
        (((CutoffPolynomialBound.const 2).mul hE₃).add
          (((CutoffPolynomialBound.const 32).mul (hQ₂.pow 2)).mul hE₂))
    · exact (CutoffPolynomialBound.const _).mul hE₂
    · exact (CutoffPolynomialBound.const _).mul hE₃
    · exact coefficientOnlyCutConstant_cutoffPolynomialBound k M K P₀ q hCG hE₂.sqrt
    · exact CutoffPolynomialBound.const (B q)
  obtain ⟨A,hA,h⟩ := CutoffPolynomialBound.common_constant
    (Finset.univ.product (cumulantRectangle (L,L))) f (fun t _ => hf t)
  refine ⟨A,hA,?_⟩
  intro R
  have hb (i : Fin 8) (q : ℕ × ℕ) (hq : q.1+q.2≤L) :
      f (i,q) R≤A R ∧ f (i,q) R≤(A R)^2 :=
    (h R).2 (i,q) (Finset.mem_product.mpr ⟨Finset.mem_univ _,
      (mem_cumulantRectangle (L,L) q).mpr (by constructor <;> omega)⟩)
  refine ⟨(h R).1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q hq; simpa only [f,Matrix.cons_val_zero] using (hb 0 q hq).1
  · intro q hq; simpa [f] using (hb 1 q hq).2
  · intro q hq; simpa [f] using (hb 2 q hq).1
  · intro q hq; simpa [f] using (hb 3 q hq).2
  · simpa [f] using (hb 4 (0,0) (by omega)).2
  · simpa [f] using (hb 5 (0,0) (by omega)).2
  · intro q hq; simpa [f] using (hb 6 q hq).1
  · intro q hq; simpa [f] using (hb 7 q hq).1

theorem nonlinearCutConstant_cutoffPolynomialBound (m length L : ℕ)
    {A : ℝ → ℝ} (hA : CutoffPolynomialBound A) :
    CutoffPolynomialBound (fun R => nonlinearCutConstant m length L (A R)) := by
  unfold nonlinearCutConstant
  exact CutoffPolynomialBound.sum (cumulantNonlinearOrders L) _
    (fun q _ => (CutoffPolynomialBound.const _).mul (hA.pow (2*m+4)))

end PolynomialWigner
