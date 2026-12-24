import PolynomialWigner.ActualNoFactorCumulantCuts
import PolynomialWigner.CutCommonConstant
import PolynomialWigner.ActualHigherTraceBounds

/-! One finite constant for all actual derivative orders in a cumulant expansion. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- All entries of this packet are explicit deterministic scalar constants;
none is a bound on an actual derivative or a cumulant channel. -/
structure ActualCutBudget (k d L : ℕ) (M K P₀ Q₂ E₂ Q₃ E₃ CG C : ℝ)
    (B : ℕ × ℕ → ℝ) : Prop where
  one : 1 ≤ C
  coefficient_max : ∀ q : ℕ × ℕ, q.1+q.2 ≤ L → 4*Pencil.coefficientCutConstant M K P₀ q*Q₂ ≤ C
  coefficient_square : ∀ q : ℕ × ℕ, q.1+q.2 ≤ L → 32*(k : ℝ)*(Pencil.coefficientCutConstant M K P₀ q)^2*E₂ ≤ C^2
  trace_max : ∀ q : ℕ × ℕ, q.1+q.2 ≤ L → tripleCutConstant M K ‖internalTraceFunctional d‖ q*(8*Q₃+32*Q₂^2) ≤ C
  trace_square : ∀ q : ℕ × ℕ, q.1+q.2 ≤ L →
    128*(k : ℝ)*(tripleCutConstant M K ‖internalTraceFunctional d‖ q)^2*(2*E₃+32*Q₂^2*E₂) ≤ C^2
  coefficient_initial : 8*(k : ℝ)*(P₀*K)^2*E₂ ≤ C^2
  trace_initial : 32*(k : ℝ)*(‖internalTraceFunctional d‖*K)^2*E₃ ≤ C^2
  no_factor : ∀ q : ℕ × ℕ, q.1+q.2 ≤ L → Pencil.coefficientOnlyCutConstant k M K P₀ CG (Real.sqrt E₂) q ≤ C
  cumulant : ∀ q : ℕ × ℕ, q.1+q.2 ≤ L → B q ≤ C

/-- A single such constant always exists and is chosen before N, eta, or
the random trace size enters the proof. -/
theorem exists_actualCutBudget (k d L : ℕ) (M K P₀ Q₂ E₂ Q₃ E₃ CG : ℝ) (B : ℕ × ℕ → ℝ) :
    ∃ C, ActualCutBudget k d L M K P₀ Q₂ E₂ Q₃ E₃ CG C B := by
  let f : Fin 8 × (ℕ × ℕ) → ℝ := fun t =>
    ![4*Pencil.coefficientCutConstant M K P₀ t.2*Q₂,
      32*(k : ℝ)*(Pencil.coefficientCutConstant M K P₀ t.2)^2*E₂,
      tripleCutConstant M K ‖internalTraceFunctional d‖ t.2*(8*Q₃+32*Q₂^2),
      128*(k : ℝ)*(tripleCutConstant M K ‖internalTraceFunctional d‖ t.2)^2*(2*E₃+32*Q₂^2*E₂),
      8*(k : ℝ)*(P₀*K)^2*E₂,
      32*(k : ℝ)*(‖internalTraceFunctional d‖*K)^2*E₃,
      Pencil.coefficientOnlyCutConstant k M K P₀ CG (Real.sqrt E₂) t.2,
      B t.2] t.1
  obtain ⟨C,hC,h⟩ := exists_cut_common_constant (Finset.univ.product (cumulantRectangle (L,L))) f
  have hb (i : Fin 8) (q : ℕ × ℕ) (hq : q.1+q.2 ≤ L) : f (i,q) ≤ C ∧ f (i,q) ≤ C^2 :=
    h (i,q) (Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_cumulantRectangle (L,L) q).mpr (by constructor <;> omega)⟩)
  refine ⟨C,hC,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q hq; simpa only [f,Matrix.cons_val_zero] using (hb 0 q hq).1
  · intro q hq; simpa [f] using (hb 1 q hq).2
  · intro q hq; simpa [f] using (hb 2 q hq).1
  · intro q hq; simpa [f] using (hb 3 q hq).2
  · simpa [f] using (hb 4 (0,0) (by omega)).2
  · simpa [f] using (hb 5 (0,0) (by omega)).2
  · intro q hq; simpa [f] using (hb 6 q hq).1
  · intro q hq; simpa [f] using (hb 7 q hq).1

end PolynomialWigner
