import PolynomialWigner.SharpFiniteMinorEvents

/-! Explicit good events controlling all fixed-order minors and their diagonal
inverses, with Condition R supplying the common deterministic inverse bound. -/
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : WignerInput k β Ω μ} {P : Pencil k d} {D : DysonData P} {E δ : ℝ}

def sharpMinorGood (W : WignerInput k β Ω μ) (P : Pencil k d)
    (D : DysonData P) (E δ Q : ℝ) (q : ℕ) (γ ε : ℝ) (N : ℕ) : Set Ω :=
  {ω | ∀z : ℂ,∀S : Finset (Fin N),∀i j : Fin N,
    |z.re-E| ≤ δ→(N:ℝ)^(γ-1) ≤ |z.im|→|z.im| ≤ 1→S.card ≤ q→i∉S→j∉S→
      ‖P.deletedResolvent z (fun r=>W.X N r ω) S i j-(if i=j then D.M z else 0)‖ ≤
        (N:ℝ)^ε/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|) ∧
      ‖P.deletedInverseDiagonal z (fun r=>W.X N r ω) S i‖ ≤ 2*Q}

def FiniteMinorOrdinaryLaw (W : WignerInput k β Ω μ) (P : Pencil k d)
    (D : DysonData P) (E δ Q : ℝ) : Prop :=
  ∀q : ℕ,∀γ : ℝ,0 < γ→γ ≤ 1→∀ε : ℝ,0 < ε→∀s : ℝ,0 < s→
    ∀ᶠ N : ℕ in atTop,μ (sharpMinorGood W P D E δ Q q γ ε N)ᶜ ≤ ENNReal.ofReal ((N:ℝ)^(-s))

 theorem SharpOrdinaryEntrywiseLaw.finiteMinorOrdinaryLaw
    (h : SharpOrdinaryEntrywiseLaw W P D E δ) {p : NCPolynomial k} (hP : P.Realizes p)
    (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hQ : ∀z : ℂ,|z.re-E| ≤ δ→0 < |z.im|→|z.im| ≤ 1→‖(D.M z)⁻¹‖ ≤ Q) :
    FiniteMinorOrdinaryLaw W P D E δ Q := by
  intro q γ hγ hγone ε hε s hs
  have he (N : ℕ) : (sharpMinorGood W P D E δ Q q γ ε N)ᶜ =
      {ω | ∃z : ℂ,∃S : Finset (Fin N),∃i j : Fin N,
        |z.re-E| ≤ δ ∧ (N:ℝ)^(γ-1) ≤ |z.im| ∧ |z.im| ≤ 1 ∧ S.card ≤ q ∧ i∉S ∧ j∉S ∧
        ((N:ℝ)^ε/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|) <
          ‖P.deletedResolvent z (fun r=>W.X N r ω) S i j-(if i=j then D.M z else 0)‖ ∨
          2*Q < ‖P.deletedInverseDiagonal z (fun r=>W.X N r ω) S i‖)} := by
    ext ω
    simp only [sharpMinorGood,Set.mem_compl_iff,Set.mem_setOf_eq,not_forall,_root_.not_imp,
      not_and_or,not_le,exists_prop]
  simpa only [he] using h.finiteMinorTail hP Q hQ0 hQ q hγ hγone hε hs

 theorem SharpOrdinaryEntrywiseLaw.exists_finiteMinorOrdinaryLaw
    (h : SharpOrdinaryEntrywiseLaw W P D E δ) {p : NCPolynomial k} (hP : P.Realizes p)
    (hδ : 0 < δ) (hR : ConditionR D E) (hHol : UpperHolomorphic D) :
    ∃δ' Q : ℝ,0 < δ' ∧ 0 < Q ∧ FiniteMinorOrdinaryLaw W P D E δ' Q := by
  obtain ⟨R⟩ := conditionR_regularRectangleControl D E hR hHol
  let δ' := min δ R.width
  have hδ' : 0 < δ' := lt_min hδ R.width_pos
  have h' : SharpOrdinaryEntrywiseLaw W P D E δ' := h.mono_width (min_le_left _ _)
  refine ⟨δ',R.inverseConstant,hδ',R.inverseConstant_pos,
    h'.finiteMinorOrdinaryLaw hP R.inverseConstant R.inverseConstant_pos.le ?_⟩
  intro z hre hη hu
  exact R.inverse_bound_signed (hre.trans (min_le_right _ _)) hη hu

end PolynomialWigner
