import PolynomialWigner.WignerLinearHighMoments
import PolynomialWigner.PhysicalBlocks
import PolynomialWigner.UniformHighMomentEvents

/-! Diagonal pencil-source concentration from the original bounded diagonal
variance convention and uniform entry moments. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner
namespace WignerInput
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

theorem independent_diagonal_inputs (i : Fin (N+1)) :
    iIndepFun (fun r ω => W.X (N+1) r ω i i) μ := by
  let f : Fin k → EntryIndex k (N+1) := fun r => (r,⟨(i,i),le_rfl⟩)
  have hf : Function.Injective f := by
    intro a b h
    exact congrArg Prod.fst h
  exact (W.independent_entries (N+1)).precomp hf

/-- Every fixed linear combination of diagonal entries has the usual
N⁻q even moments; a variance equal to one is not required. -/
theorem diagonal_linear_high_moment (q : ℕ) (i : Fin (N+1)) (a : Fin k → ℂ) :
    Integrable (fun ω => ‖∑ r, a r * W.X (N+1) r ω i i‖ ^ (q+q)) μ ∧
      (∫ ω, ‖∑ r, a r * W.X (N+1) r ω i i‖ ^ (q+q) ∂μ) ≤
        W.linearMomentConstant q * (((N+1 : ℕ) : ℝ)⁻¹) ^ q * (∑ r, ‖a r‖ ^ 2) ^ q := by
  refine ⟨integrable_even_pow_independent_sum q _ (fun _ => W.measurable_entry _ _ _ _)
    (W.independent_diagonal_inputs i) (fun _ r _ => W.moment_integrable _ _ _ _ r) a,?_⟩
  have h := integral_even_pow_independent_sum_le q _ (fun _ => W.measurable_entry _ _ _ _)
    (W.independent_diagonal_inputs i) (fun _ => W.centered _ _ _ _)
    (fun _ r _ => W.moment_integrable _ _ _ _ r)
    (W.entryMomentBase (q+q) * (Real.sqrt ((N+1 : ℕ) : ℝ))⁻¹)
    (mul_nonneg (zero_le_one.trans (W.entryMomentBase_ge_one _))
      (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    (fun r t ht => W.entry_moment_le_base (q+q) t (N+1) (Nat.succ_pos _) ht r i i) a
  have hp : (Real.sqrt ((N+1 : ℕ) : ℝ))⁻¹ ^ (q+q) = (((N+1 : ℕ) : ℝ)⁻¹) ^ q := by
    rw [show q+q = 2*q by omega,pow_mul,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa only [mul_pow,hp,linearMomentConstant,mul_assoc,mul_left_comm,mul_comm] using h

/-- Exact scalar coefficients of the diagonal block of the linear pencil. -/
theorem physicalRandomPart_diagonal_entry (L : Pencil k d) (i : Fin (N+1))
    (α γ : Fin (d+1)) (ω : Ω) :
    L.physicalRandomPart (fun r => W.X (N+1) r ω) i i α γ =
      ∑ r, L.K r α γ * W.X (N+1) r ω i i := by
  simp [Pencil.physicalRandomPart,Matrix.sum_apply,Matrix.smul_apply,mul_comm]

/-- The diagonal source in the actual Schur equation has N⁻q high moments. -/
theorem physicalRandomPart_diagonal_high_moment (q : ℕ) (L : Pencil k d) (i : Fin (N+1))
    (α γ : Fin (d+1)) :
    Integrable (fun ω => ‖L.physicalRandomPart (fun r => W.X (N+1) r ω) i i α γ‖ ^ (q+q)) μ ∧
      (∫ ω, ‖L.physicalRandomPart (fun r => W.X (N+1) r ω) i i α γ‖ ^ (q+q) ∂μ) ≤
        W.linearMomentConstant q * (((N+1 : ℕ) : ℝ)⁻¹) ^ q *
          (∑ r, ‖L.K r α γ‖ ^ 2) ^ q := by
  simp_rw [W.physicalRandomPart_diagonal_entry]
  exact W.diagonal_linear_high_moment q i (fun r => L.K r α γ)

/-- Multiplication by sqrt(N+1) gives moments uniform in the row. -/
theorem physicalRandomPart_normalized_diagonal_high_moment (q : ℕ) (L : Pencil k d)
    (i : Fin (N+1)) (α γ : Fin (d+1)) :
    Integrable (fun ω => (Real.sqrt ((N+1 : ℕ) : ℝ) *
      ‖L.physicalRandomPart (fun r => W.X (N+1) r ω) i i α γ‖) ^ (q+q)) μ ∧
      (∫ ω, (Real.sqrt ((N+1 : ℕ) : ℝ) *
        ‖L.physicalRandomPart (fun r => W.X (N+1) r ω) i i α γ‖) ^ (q+q) ∂μ) ≤
        W.linearMomentConstant q * (∑ r, ‖L.K r α γ‖ ^ 2) ^ q := by
  have h := W.physicalRandomPart_diagonal_high_moment q L i α γ
  simp_rw [mul_pow]
  refine ⟨h.1.const_mul _,?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left h.2 (pow_nonneg (Real.sqrt_nonneg _) _)).trans_eq
  have hp : (Real.sqrt ((N+1 : ℕ) : ℝ)) ^ (q+q) = ((N+1 : ℕ) : ℝ) ^ q := by
    rw [show q+q=2*q by omega,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hc : ((N+1 : ℕ) : ℝ)^q * (((N+1 : ℕ) : ℝ)⁻¹)^q = 1 := by
    rw [← mul_pow,mul_inv_cancel₀ (by positivity),one_pow]
  rw [hp]
  calc
    _ = W.linearMomentConstant q *
        (((N+1 : ℕ) : ℝ)^q * (((N+1 : ℕ) : ℝ)⁻¹)^q) * (∑ r, ‖L.K r α γ‖ ^ 2) ^ q := by ring
    _ = _ := by rw [hc,mul_one]

/-- A fixed coefficient bound independent of the physical row and size. -/
def diagonalSourceMomentConstant (q : ℕ) (L : Pencil k d) : ℝ :=
  W.linearMomentConstant q * (∑ α : Fin (d+1), ∑ γ : Fin (d+1), ∑ r, ‖L.K r α γ‖ ^ 2) ^ q

theorem diagonalSourceMomentConstant_nonneg (q : ℕ) (L : Pencil k d) :
    0 ≤ W.diagonalSourceMomentConstant q L := by
  exact mul_nonneg (W.linearMomentConstant_nonneg q)
    (pow_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))) _)

theorem physicalRandomPart_normalized_diagonal_moment_uniform (q : ℕ) (L : Pencil k d)
    (i : Fin (N+1)) (α γ : Fin (d+1)) :
    Integrable (fun ω => (Real.sqrt ((N+1 : ℕ) : ℝ) *
      ‖L.physicalRandomPart (fun r => W.X (N+1) r ω) i i α γ‖) ^ (q+q)) μ ∧
      (∫ ω, (Real.sqrt ((N+1 : ℕ) : ℝ) *
        ‖L.physicalRandomPart (fun r => W.X (N+1) r ω) i i α γ‖) ^ (q+q) ∂μ) ≤
        W.diagonalSourceMomentConstant q L := by
  have h := W.physicalRandomPart_normalized_diagonal_high_moment q L i α γ
  refine ⟨h.1,h.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (W.linearMomentConstant_nonneg q)
  apply pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h₁ : (∑ r, ‖L.K r α γ‖ ^ 2) ≤ ∑ b : Fin (d+1), ∑ r, ‖L.K r α b‖ ^ 2 :=
    Finset.single_le_sum (fun b _ => Finset.sum_nonneg (fun r _ => sq_nonneg ‖L.K r α b‖)) (Finset.mem_univ γ)
  have h₂ : (∑ b : Fin (d+1), ∑ r, ‖L.K r α b‖ ^ 2) ≤
      ∑ a : Fin (d+1), ∑ b : Fin (d+1), ∑ r, ‖L.K r a b‖ ^ 2 :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ =>
      Finset.sum_nonneg (fun r _ => sq_nonneg ‖L.K r a b‖))) (Finset.mem_univ α)
  exact h₁.trans h₂

/-- Uniform concentration of the diagonal pencil source over any polynomial
number of rows and internal entries. This includes all rows simultaneously. -/
theorem physicalRandomPart_diagonal_uniform_event
    (L : Pencil k d) (τ : ℕ → Type*) [∀ N, Fintype (τ N)]
    (i : (N : ℕ) → τ N → Fin (N+1)) (α γ : (N : ℕ) → τ N → Fin (d+1))
    (b : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hcard : ∀ᶠ N in atTop, (Fintype.card (τ N) : ℝ) ≤ K * (N : ℝ) ^ b)
    (ε D : ℝ) (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop,
      μ {ω | ∃ a : τ N, (N : ℝ) ^ ε / Real.sqrt ((N+1 : ℕ) : ℝ) <
        ‖L.physicalRandomPart (fun r => W.X (N+1) r ω) (i N a) (i N a) (α N a) (γ N a)‖} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
  have h := uniform_high_moment_event τ
    (fun N a ω => Real.sqrt ((N+1 : ℕ) : ℝ) *
      ‖L.physicalRandomPart (fun r => W.X (N+1) r ω) (i N a) (i N a) (α N a) (γ N a)‖)
    b K hK hcard (by
      intro q
      refine ⟨W.diagonalSourceMomentConstant q L,W.diagonalSourceMomentConstant_nonneg q L,?_⟩
      exact Filter.Eventually.of_forall (fun N a => by
        simpa only [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),two_mul] using
          W.physicalRandomPart_normalized_diagonal_moment_uniform q L (i N a) (α N a) (γ N a)))
    ε D hε hD
  filter_upwards [h] with N hN
  apply (measure_mono ?_).trans hN
  rintro ω ⟨a,ha⟩
  refine ⟨a,?_⟩
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  have hroot : 0 < Real.sqrt ((N+1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  simpa only [mul_comm] using (div_lt_iff₀ hroot).mp ha

end WignerInput
end PolynomialWigner
