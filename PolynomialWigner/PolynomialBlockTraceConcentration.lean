import PolynomialWigner.PolynomialTraceConcentration

/-! One overwhelming event controls every entry of a fixed polynomial block trace. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Entrywise normalized trace of a fixed matrix of free polynomials. -/
def normalizedPolynomialBlockTrace (A : Matrix ι κ (NCPolynomial k)) (N : ℕ) (ω : Ω) : Matrix ι κ ℂ :=
  fun i j=>W.normalizedPolynomialTrace (A i j) N ω

/-- The actual matrix of limiting vacuum expectations. -/
def polynomialBlockTraceLimit (A : Matrix ι κ (NCPolynomial k)) : Matrix ι κ ℂ :=
  fun i j=>Fock.expectation (evalStarAlgebra (A i j) Fock.semicircular)

/-- The finite internal matrix dimension costs no stochastic power. -/
theorem eventually_normalizedPolynomialBlockTrace_close (A : Matrix ι κ (NCPolynomial k))
    {ε D : ℝ} (hε : 0<ε) (hD : 0<D) :
    ∀ᶠ N : ℕ in atTop,μ {ω|ε<‖W.normalizedPolynomialBlockTrace A N ω-
      polynomialBlockTraceLimit A‖}≤ENNReal.ofReal ((N:ℝ)^(-D)) := by
  have he := eventually_measure_exists_norm_sub_gt
    (fun ij : ι×κ=>W.normalizedPolynomialTrace (A ij.1 ij.2))
    (fun ij : ι×κ=>Fock.expectation (evalStarAlgebra (A ij.1 ij.2) Fock.semicircular))
    (fun ij ε D hε hD=>W.eventually_normalizedPolynomialTrace_close (A ij.1 ij.2) hε hD) hε hD
  filter_upwards [he] with N hN
  apply (measure_mono ?_).trans hN
  intro ω hω
  by_contra hn
  change ¬∃ij : ι×κ,ε<‖W.normalizedPolynomialTrace (A ij.1 ij.2) N ω-
    Fock.expectation (evalStarAlgebra (A ij.1 ij.2) Fock.semicircular)‖ at hn
  push_neg at hn
  have hb : ‖W.normalizedPolynomialBlockTrace A N ω-polynomialBlockTraceLimit A‖≤ε := by
    apply (Matrix.norm_le_iff hε.le).mpr
    intro i j
    exact hn (i,j)
  exact (not_lt_of_ge hb) hω

end WignerInput
end PolynomialWigner
