import PolynomialWigner.PolynomialSchurFamily
import PolynomialWigner.OptimalAveragedLocalLaw
import PolynomialWigner.OrdinaryReferenceEvents

/-! The complete ordinary local law follows from a concrete polynomial Schur
family, its actual physical Fock limit, and Condition R. All concentration,
branch selection, entrywise improvement and fluctuation averaging are proved. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Pencil.PolynomialSchurFamily
variable {k d : ℕ} {P : Pencil k d} (F : P.PolynomialSchurFamily)
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {p : NCPolynomial k} (hP : P.Realizes p) (D : DysonData P)
  (hHol : UpperHolomorphic D)
  (hlimit : Tendsto D.M (cocompact ℂ) (𝓝 (WignerInput.polynomialBlockTraceLimit F.backgroundPolynomial)))
  (E : ℝ) (hR : ConditionR D E)
include hP hHol hlimit hR

 theorem weak_ordinary_entrywise_law :
    ∃δ : ℝ,0 < δ ∧ WeakOrdinaryEntrywiseLaw W P D E δ := by
  apply W.weak_ordinary_entrywise_law_of_initialization P hP D E hR hHol
  · intro ε hε
    exact F.coefficientEvent W hε
  · intro h hh ρ hρ s hs
    exact F.highImaginary_initialization W D hlimit h hh hρ hs

 theorem sharp_ordinary_entrywise_law :
    ∃δ : ℝ,0 < δ ∧ SharpOrdinaryEntrywiseLaw W P D E δ := by
  obtain ⟨δ,hδ,hweak⟩ := F.weak_ordinary_entrywise_law W hP D hHol hlimit E hR
  apply W.sharp_ordinary_entrywise_law_of_weak P hP D E δ hδ hR hHol hweak
  intro ε hε
  exact F.coefficientEvent W hε

 theorem fluctuation_analytic_control : Nonempty (FluctuationAnalyticControl W P D E) := by
  obtain ⟨δ,hδ,hsharp⟩ := F.sharp_ordinary_entrywise_law W hP D hHol hlimit E hR
  obtain ⟨R⟩ := conditionR_regularRectangleControl D E hR hHol
  let w := min δ R.width
  have hw : 0 < w := lt_min hδ R.width_pos
  have hinv : ∀z : ℂ,|z.re-E| ≤ w → 0 < |z.im| → |z.im| ≤ 1 → ‖(D.M z)⁻¹‖ ≤ R.inverseConstant :=
    fun _ hre him hu=>R.inverse_bound_signed (hre.trans (min_le_right _ _)) him hu
  have hminor : FiniteMinorOrdinaryLaw W P D E w R.inverseConstant :=
    (hsharp.mono_width (min_le_left _ _)).finiteMinorOrdinaryLaw hP R.inverseConstant R.inverseConstant_pos.le hinv
  obtain ⟨A,hA,m,hAtom⟩ := F.uniform_atom_growth hP 1 (|E|+w+1) (by positivity)
  refine ⟨{
    width:=w
    width_pos:=hw
    inverseBound:=R.inverseConstant
    inverseBound_pos:=R.inverseConstant_pos
    atomConstant:=A
    atomConstant_nonneg:=hA
    atomPower:=m
    minorLaw:=hminor
    inverse_bound:=hinv
    atom_bound:=?_ }⟩
  intro N z hre him hu x b
  have hn : (0:ℝ) < (N+1:ℕ) := by positivity
  have hη : 0 < |z.im| := (inv_pos.mpr hn).trans_le him
  have hinvη : |z.im|⁻¹ ≤ ((N+1:ℕ):ℝ)^1 := by
    rw [pow_one,inv_le_comm₀ hη hn]
    exact him
  have hzr : ‖z‖ ≤ |E|+w+1 := by
    have hre' : |z.re| ≤ |E|+w := by
      calc
        |z.re|=|(z.re-E)+E| := by congr 1; ring
        _ ≤ |z.re-E|+|E| := abs_add_le _ _
        _ ≤ _ := by linarith
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  exact hAtom (N+1) (Nat.succ_pos N) z (abs_pos.mp hη) hinvη hzr x b

/-- Both optimal estimates hold in one fixed regular interval, with original
Wigner input only. The polynomial family supplies all deterministic data. -/
theorem ordinary_local_laws :
    ∃δ : ℝ,0 < δ ∧ SharpOrdinaryEntrywiseLaw W P D E δ ∧ OptimalAveragedStripLaw W P D E δ := by
  obtain ⟨C⟩ := F.fluctuation_analytic_control W hP D hHol hlimit E hR
  obtain ⟨R⟩ := conditionR_regularRectangleControl D E hR hHol
  obtain ⟨δs,hδs,hsharp⟩ := F.sharp_ordinary_entrywise_law W hP D hHol hlimit E hR
  let δ := min δs (min C.width R.width)
  have hδ : 0 < δ := lt_min hδs (lt_min C.width_pos R.width_pos)
  have hδR : δ ≤ R.width := (min_le_right _ _).trans (min_le_right _ _)
  have hδC : δ ≤ C.width := (min_le_right _ _).trans (min_le_left _ _)
  let R' := R.restrict δ hδ hδR
  have hsharp' : SharpOrdinaryEntrywiseLaw W P D E δ := hsharp.mono_width (min_le_left _ _)
  refine ⟨δ,hδ,hsharp',?_⟩
  exact (W.optimal_averaged_law_on_rectangle P hP D E R' C hδC hsharp').signed

 theorem ordinary_reference_events :
    ∃M : ℝ,0 ≤ M ∧ ∀ρ : ℝ,0 < ρ →
      Nonempty (OrdinaryResolventEstimateEvent W P D E mesoscopicTraceHeight M ρ) ∧
      Nonempty (OrdinaryResolventEstimateEvent W P D E averagedReferenceHeight M ρ) := by
  obtain ⟨δ,hδ,hsharp,havg⟩ := F.ordinary_local_laws W hP D hHol hlimit E hR
  exact ordinary_reference_events_of_sharp_and_averaged W P D E hR hHol δ δ hδ hδ hsharp havg

end Pencil.PolynomialSchurFamily
end PolynomialWigner
