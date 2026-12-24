import PolynomialWigner.PolynomialSchurFiniteFamily
import PolynomialWigner.SchurFamilyOrdinaryLaw
import PolynomialWigner.SchurFamilyDeterministicData

/-! Theorem 3.1 for an arbitrary fixed polynomial Schur linearization.
The physical Dyson branch, polynomial growth, branch initialization and both
optimal local laws are constructed from the literal auxiliary inverse. -/
noncomputable section
open scoped Topology
open Filter MeasureTheory
namespace PolynomialWigner
namespace Pencil.PolynomialSchurRealization
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {L : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
variable (S : L.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

theorem physical_limit : Tendsto (S.fockSchurRealization hp).dysonData.M
    (cocompact ℂ) (𝓝 (WignerInput.polynomialBlockTraceLimit
      (S.polynomialSchurFamily hp).backgroundPolynomial)) := by
  have h := (S.fockSchurRealization hp).tendsto_M
  rw [S.fock_limit_eq_polynomialBlockTraceLimit hp] at h
  exact h

/-- Optimal entrywise and averaged local laws in a fixed neighborhood of any
energy satisfying Condition R for the actual physical branch. -/
theorem ordinary_local_laws (E : ℝ)
    (hR : ConditionR (S.fockSchurRealization hp).dysonData E) :
    ∃δ : ℝ,0 < δ ∧
      SharpOrdinaryEntrywiseLaw W L (S.fockSchurRealization hp).dysonData E δ ∧
      OptimalAveragedStripLaw W L (S.fockSchurRealization hp).dysonData E δ :=
  (S.polynomialSchurFamily hp).ordinary_local_laws W (S.realizes hp)
    (S.fockSchurRealization hp).dysonData (S.fockSchurRealization hp).upperHolomorphic
    (S.physical_limit hp) E hR

/-- No regularity or analytic branch premise is needed away from the proved
finite exceptional set. -/
theorem ordinary_local_laws_outside_finite_set :
    ∃exceptional : Set ℝ,exceptional.Finite ∧ ∀E∉exceptional,
      ∃δ : ℝ,0 < δ ∧
        SharpOrdinaryEntrywiseLaw W L (S.fockSchurRealization hp).dysonData E δ ∧
        OptimalAveragedStripLaw W L (S.fockSchurRealization hp).dysonData E δ := by
  obtain ⟨exceptional,hfinite,hR⟩ := S.conditionR_outside_finite_set hp
  exact ⟨exceptional,hfinite,fun E hE => S.ordinary_local_laws hp W E (hR E hE)⟩

end Pencil.PolynomialSchurRealization
end PolynomialWigner
