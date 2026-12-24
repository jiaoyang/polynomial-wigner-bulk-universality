import PolynomialWigner_Paper.MomentCore

/-! Lemma 4.7 for the actual normalized trace on the common strip.
The constant is independent of size, spectral points and both deterministic
test matrices. The result includes measurability and integrability. -/
noncomputable section
open Filter MeasureTheory Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) (hr : ConditionR (S.fockSchurRealization hp).dysonData E)
set_option maxHeartbeats 950000

def markedTrace {T : Pencil k d} (D : DysonData T) (N : ℕ)
    (z w : ℂ) (A C : InternalMatrix d) (ω : Ω) :=
  ntr (physicalLift (D.M z) * underTwo T (fun r => W.X N r ω) z w A * physicalLift C)

theorem rotate (B C : InternalMatrix d) (X : Blocks d N) :
    ntr (physicalLift B * X * physicalLift C) = project (C*B) X := by
  rw [projectMean,ntr,physicalBlockMean_mul_physicalLift,physicalBlockMean_physicalLift_mul,
    Matrix.mul_assoc,trace_mul_comm B,Matrix.mul_assoc]

include hr in
theorem fluctuationMoment :
    let D := (S.fockSchurRealization hp).dysonData
    ∃ r : ℝ, 0 < r ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ j : ℕ,
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    ∀ z w : ℂ, Pair E r 1 γ N z w → ∀ A C, ‖A‖ ≤ 1 → ‖C‖ ≤ 1 →
      Measurable (markedTrace W D N z w A C) ∧
      Integrable (fun ω => ‖markedTrace W D N z w A C ω‖^(2*j)) μ ∧
      (∫ ω, ‖markedTrace W D N z w A C ω‖^(2*j) ∂μ) ≤ K * psi N (height z w) ^ (2*j) := by
  intro D
  obtain ⟨r,ha,h⟩ := momentCore S hp W E hr
  obtain ⟨t,M,hb,_,ht⟩ := signedStripBound D E hr
  refine ⟨min r t,lt_min ha hb,?_⟩
  intro γ hg hg' j
  obtain ⟨K,hK,hk⟩ := h γ hg hg' M j
  refine ⟨K,hK,?_⟩
  filter_upwards [hk] with N hn
  intro z w hz A C hA hC
  have hz' := hz.2.2.1
  have hw' := hz.2.2.2.1
  have hB : ‖C * D.M z‖ ≤ M := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hC).trans (ht z (hz.2.1.trans (min_le_right _ _)) hz'))
  have he : markedTrace W D N z w A C = Yobs W P N z w A (C*D.M z) := by
    funext ω
    rw [markedTrace,rotate,yOriginal W P z w A _ (S.realizes hp) hz']
  rw [he]
  exact ⟨observableMeasurable W P (S.realizes hp) hz' hw' A _,
    hn z w (hz.weaken (min_le_left _ _) le_rfl) A _ hA hB⟩

#print axioms fluctuationMoment
end PolynomialWigner.Paper45
