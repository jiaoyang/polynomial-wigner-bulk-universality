import PolynomialWigner.RandomLinearHighMoments
import PolynomialWigner.RandomSchurFluctuation
import PolynomialWigner.SchurCoefficientEnergy

/-! Actual off-diagonal Schur identities and high-moment concentration of
their row--minor linear sources. Independence is proved from the Wigner inputs. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner
local instance schurLinearMatrixMeasurableSpace {m n R : Type*} [MeasurableSpace R] :
    MeasurableSpace (Matrix m n R) := inferInstanceAs (MeasurableSpace (m → n → R))
variable {k d N : ℕ}

section Ring
variable {R : Type*} [Ring R]

/-- Off-diagonal full inverse entries are the diagonal block times the
negative row--minor product. -/
theorem physical_inverse_offDiagonal (A G : Matrix (Fin (N+1)) (Fin (N+1)) R)
    (Q : Matrix (Fin N) (Fin N) R) (i : Fin (N+1))
    (hGA : G*A=1) (hAQ : physicalMinor A i*Q=1) (j : Fin N) :
    G i (i.succAbove j) = -(G i i * ∑ l, A i (i.succAbove l)*Q l j) := by
  let e := splitPhysicalIndex i
  let a : Matrix Unit Unit R := fun _ _ => A i i
  let b : Matrix Unit (Fin N) R := fun _ l => A i (i.succAbove l)
  let c : Matrix (Fin N) Unit R := fun l _ => A (i.succAbove l) i
  have hsplit : Matrix.fromBlocks a b c (physicalMinor A i)=A.submatrix e e := by
    ext x y
    cases x <;> cases y <;> rfl
  have hright : G.submatrix e e * Matrix.fromBlocks a b c (physicalMinor A i)=1 := by
    rw [hsplit,Matrix.submatrix_mul_equiv G A e e e,hGA,Matrix.submatrix_one_equiv]
  have h := congrArg (fun T : Matrix Unit (Fin N) R => T () j)
    (inverse_upper_block_eq a b c (physicalMinor A i) Q (G.submatrix e e) hright hAQ)
  simpa [a,b,c,e,Matrix.toBlocks₁₂,Matrix.toBlocks₁₁,Matrix.mul_apply,
    Matrix.submatrix_apply,Finset.mul_sum,mul_assoc] using h
end Ring

/-- Coefficients of a single entry of the row--minor linear source. -/
def Pencil.minorLinearCoefficient (L : Pencil k d)
    (Q : Matrix (Fin N) (Fin N) (InternalMatrix d)) (j : Fin N) (α γ : Fin (d+1)) :
    Fin k × Fin N → ℂ := fun a => (L.K a.1*Q a.2 j) α γ

theorem Pencil.measurable_minorLinearCoefficient (L : Pencil k d)
    (j : Fin N) (α γ : Fin (d+1)) :
    Measurable (fun Q : Matrix (Fin N) (Fin N) (InternalMatrix d) => L.minorLinearCoefficient Q j α γ) := by
  apply measurable_pi_lambda
  intro a
  change Measurable (fun Q : Matrix (Fin N) (Fin N) (InternalMatrix d) => ∑ b, L.K a.1 α b*Q a.2 j b γ)
  apply Finset.measurable_sum
  intro b _
  apply Measurable.const_mul
  exact (measurable_pi_apply γ).comp ((measurable_pi_apply b).comp
    ((measurable_pi_apply j).comp (measurable_pi_apply a.2)))

/-- Only a minor column energy enters the linear coefficient scale. -/
theorem Pencil.minorLinearCoefficient_energy_le (L : Pencil k d)
    (Q : Matrix (Fin N) (Fin N) (InternalMatrix d)) (j : Fin N) (α γ : Fin (d+1)) :
    linearCoefficientEnergy (L.minorLinearCoefficient Q j α γ) ≤
      (∑ r, entryEnergy (L.K r)) * (∑ l, entryEnergy (Q l j)) := by
  unfold linearCoefficientEnergy
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ r, ∑ l, entryEnergy (L.K r)*entryEnergy (Q l j) := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro l _
      exact (norm_entry_sq_le_energy (L.K r*Q l j) α γ).trans
        (entryEnergy_mul_le_product (L.K r) (Q l j))
    _ = _ := by simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]

namespace WignerInput
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- The actual row multiplied by its genuine minor resolvent. -/
def minorLinearSource (L : Pencil k d) (z : ℂ) (i : Fin (N+1)) (j : Fin N) (ω : Ω) : InternalMatrix d :=
  ∑ l, L.physicalRandomPart (fun r => W.X (N+1) r ω) i (i.succAbove l) *
    L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i) l j

theorem minorLinearSource_entry (L : Pencil k d) (z : ℂ) (i : Fin (N+1)) (j : Fin N)
    (ω : Ω) (α γ : Fin (d+1)) :
    W.minorLinearSource L z i j ω α γ = linearKernel (fun a => W.offDiagonalRow i a ω)
      (L.minorLinearCoefficient (L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i)) j α γ) := by
  simp only [minorLinearSource,Pencil.physicalRandomPart,Finset.sum_mul,smul_mul_assoc,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,linearKernel,Fintype.sum_prod_type,
    Pencil.minorLinearCoefficient,offDiagonalRow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _

/-- An exact off-diagonal identity for the original generalized resolvent. -/
theorem physicalResolvent_offDiagonal_eq (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (z : ℂ) (hz : z.im≠0) (i : Fin (N+1)) (j : Fin N) (ω : Ω) :
    L.physicalResolvent z (fun r => W.X (N+1) r ω) i (i.succAbove j) =
      L.physicalResolvent z (fun r => W.X (N+1) r ω) i i * W.minorLinearSource L z i j ω := by
  let X := fun r => W.X (N+1) r ω
  have hX : ∀ r, (X r).conjTranspose=X r := fun r => W.hermitian _ r ω
  have hA : IsUnit (L.evaluate z X) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (hL _ X z hX hz).1)
  have hQ : IsUnit (L.evaluate z (inputMinor X i)) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (hL _ _ z (inputMinor_hermitian X i hX) hz).1)
  have hAQ := L.physicalBlock_resolvent_identity z (inputMinor X i) hQ
  rw [← L.physicalMinor_evaluate z X i] at hAQ
  have h := physical_inverse_offDiagonal (physicalLift (L.constant z)-L.physicalRandomPart X)
    (L.physicalResolvent z X) (L.physicalResolvent z (inputMinor X i)) i
    (L.physicalBlock_resolvent_identity_right z X hA) hAQ j
  have he (l : Fin N) : ((physicalLift (L.constant z)-L.physicalRandomPart X) :
      Matrix (Fin (N+1)) (Fin (N+1)) (InternalMatrix d)) i (i.succAbove l) =
      -L.physicalRandomPart X i (i.succAbove l) := by
    simp [physicalLift,Matrix.diagonal,Ne.symm (Fin.succAbove_ne i l)]
  simp only [he,Matrix.neg_mul,Finset.sum_neg_distrib,Matrix.mul_neg,neg_neg] at h
  exact h

theorem minorLinearSource_uniform_event
    (L : Pencil k d) (τ : ℕ → Type*) [∀ N, Fintype (τ N)]
    (z : (N : ℕ) → τ N → ℂ) (i : (N : ℕ) → τ N → Fin (N+1))
    (j : (N : ℕ) → τ N → Fin N) (α γ : (N : ℕ) → τ N → Fin (d+1))
    (b : ℕ) (K : ℝ) (hK : 0≤K)
    (hcard : ∀ᶠ N in atTop, (Fintype.card (τ N) : ℝ) ≤ K*(N : ℝ)^b)
    (ε D : ℝ) (hε : 0<ε) (hD : 0<D) :
    ∀ᶠ N : ℕ in atTop,
      μ {ω | ∃ t : τ N,
        (N : ℝ)^ε*Real.sqrt (linearCoefficientEnergy
          (L.minorLinearCoefficient (L.physicalResolvent (z N t)
            (inputMinor (fun r => W.X (N+1) r ω) (i N t))) (j N t) (α N t) (γ N t)))/
          Real.sqrt ((N+1 : ℕ) : ℝ) < ‖W.minorLinearSource L (z N t) (i N t) (j N t) ω (α N t) (γ N t)‖} ≤
        ENNReal.ofReal ((N : ℝ)^(-D)) := by
  simp_rw [W.minorLinearSource_entry]
  apply W.independent_random_row_linear_uniform_event τ i
    (fun N t ω => L.minorLinearCoefficient (L.physicalResolvent (z N t)
      (inputMinor (fun r => W.X (N+1) r ω) (i N t))) (j N t) (α N t) (γ N t))
    (fun N t => (L.measurable_minorLinearCoefficient (j N t) (α N t) (γ N t)).comp
      ((L.measurable_physicalResolvent (z N t)).comp (W.measurable_actual_inputMinor (i N t))))
    (fun N t => (W.independent_row_minor_resolvent L (z N t) (i N t)).comp measurable_id
      (L.measurable_minorLinearCoefficient (j N t) (α N t) (γ N t))) b K hK hcard ε D hε hD

end WignerInput
end PolynomialWigner
