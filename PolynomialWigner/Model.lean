import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PolynomialWigner.LoopEquations

/-!
# Concrete statement layer for the uploaded paper

The structures `WignerInput`, `SpectralRealization`, and `LocalCountingMeasure`
encode the original probabilistic and spectral data. The analytic assertions
are proved in the dependent modules and assembled in `ProvedBulkUniversality`.
-/

noncomputable section
open scoped BigOperators Topology ENNReal CompactlySupported BoundedContinuousFunction
open MeasureTheory Filter

namespace PolynomialWigner

abbrev NCPolynomial (k : ℕ) := FreeAlgebra ℂ (Fin k)

/-- Definition 1.2: the inner polynomial is arbitrary and may have complex coefficients. -/
def Noncomposite {k : ℕ} (p : NCPolynomial k) : Prop :=
  ¬ ∃ (q : NCPolynomial k) (F : Polynomial ℂ),
    2 ≤ F.natDegree ∧ p = Polynomial.aeval q F

def Nonconstant {k : ℕ} (p : NCPolynomial k) : Prop :=
  ∀ c : ℂ, p ≠ algebraMap ℂ (NCPolynomial k) c

def constantTerm {k : ℕ} (p : NCPolynomial k) : ℂ :=
  FreeAlgebra.lift ℂ (fun _ : Fin k => (0 : ℂ)) p

def evalMatrix {k N : ℕ} (p : NCPolynomial k)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  FreeAlgebra.lift ℂ X p

/-- Operational self-adjointness at every finite Hermitian matrix tuple. -/
def SelfAdjointPolynomial {k : ℕ} (p : NCPolynomial k) : Prop :=
  ∀ (N : ℕ) (X : Fin k → Matrix (Fin N) (Fin N) ℂ),
    (∀ r, (X r).conjTranspose = X r) → (evalMatrix p X).conjTranspose = evalMatrix p X

/-- The precise real-coefficient condition, expressed by descent from the real free algebra. -/
def RealCoefficients {k : ℕ} (p : NCPolynomial k) : Prop :=
  ∃ q : FreeAlgebra ℝ (Fin k),
    p = FreeAlgebra.lift ℝ (fun r => FreeAlgebra.ι ℂ r) q

/-- One complex-valued random variable per upper-triangular entry, not independent real and
imaginary parts of the same entry. This implements the independence convention in Assumption 1.1. -/
abbrev EntryIndex (k N : ℕ) := Fin k × {ij : Fin N × Fin N // ij.1 ≤ ij.2}

structure WignerInput (k : ℕ) (β : Beta) (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) where
  X : (N : ℕ) → Fin k → Ω → Matrix (Fin N) (Fin N) ℂ
  measurable_entry : ∀ N r i j, Measurable (fun ω => X N r ω i j)
  hermitian : ∀ N r ω, (X N r ω).conjTranspose = X N r ω
  independent_entries : ∀ N, ProbabilityTheory.iIndepFun
    (fun a : EntryIndex k N => fun ω => X N a.1 ω a.2.1.1 a.2.1.2) μ
  centered : ∀ N r i j, (∫ ω, X N r ω i j ∂μ) = 0
  variance : ∀ N, 0 < N → ∀ r i j, i < j →
    (∫ ω, ‖X N r ω i j‖ ^ 2 ∂μ) = (N : ℝ)⁻¹
  real_entries : β = .one → ∀ N r ω i j, (X N r ω i j).im = 0
  complex_second_moment : β = .two → ∀ N r i j, i < j →
    (∫ ω, (X N r ω i j) ^ 2 ∂μ) = 0
  diagonal_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ N, 0 < N → ∀ r i,
    (∫ ω, ‖X N r ω i i‖ ^ 2 ∂μ) ≤ C / N
  moment_integrable : ∀ N r i j (q : ℕ),
    Integrable (fun ω => ‖X N r ω i j‖ ^ q) μ
  uniform_moments : ∀ q : ℕ, ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ r i j,
    (∫ ω, (Real.sqrt N * ‖X N r ω i j‖) ^ q ∂μ) ≤ C

/-- Finite-N configurations are coupled to actual polynomial matrix eigenvalues through the
characteristic polynomial, including algebraic multiplicity. Measurability is explicit. -/
structure SpectralRealization {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (W : WignerInput k β Ω μ) (p : NCPolynomial k) where
  eigenvalue : (N : ℕ) → Ω → Fin N → ℝ
  measurable_eigenvalue : ∀ N i, Measurable (fun ω => eigenvalue N ω i)
  charpoly_eq : ∀ N ω,
    (evalMatrix p (fun r => W.X N r ω)).charpoly =
      ∏ i : Fin N, (Polynomial.X - Polynomial.C (eigenvalue N ω i : ℂ))

def scaledParticles {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ : ℝ) (N : ℕ) (ω : Ω) : Fin N → ℝ :=
  fun i => (N : ℝ) * σ * (L.eigenvalue N ω i - E)

/-- A point-process version of the finite multiset. The equality prevents an unrelated
configuration from being substituted for the eigenvalues in the final theorem. -/
structure ScaledProcess {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ : ℝ) where
  configuration : ℕ → Ω → LocalCountingMeasure
  measurable_configuration : ∀ N, Measurable (configuration N)
  measure_eq : ∀ N ω, (configuration N ω).measure =
    ∑ i : Fin N, Measure.dirac (scaledParticles L E σ N ω i)

def CorrelationConverges {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ : ℝ) (target : TargetProcess) : Prop :=
  ∀ q : ℕ, ∀ φ : (Fin q → ℝ) → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun N => ∫ ω, factorialStatistic (scaledParticles L E σ N ω) φ ∂μ)
      atTop (𝓝 (target.factorialExpectation q φ))

end PolynomialWigner
