import PolynomialWigner.PhysicalBlocks
import PolynomialWigner.PhysicalBoundaryData
import PolynomialWigner.PolynomialSchurFock
import Mathlib.Analysis.CStarAlgebra.Matrix

/- The statements below are definitions of proof obligations only.
   They supply neither a two-resolvent local law nor an expectation estimate. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexOrder Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {k d : ℕ} {P : Pencil k d}
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Definition 3.2 with positive definiteness made explicit. -/
def PaperRegular (D : DysonData P) (E : ℝ) (b : BoundaryData d) : Prop :=
  RegularAt D E b ∧ b.P.PosDef

def height (z w : ℂ) := min |z.im| |w.im|

/-- A closed interval about E and two independent heights, including equality. -/
def Pair (E r h δ : ℝ) (N : ℕ) (z w : ℂ) : Prop :=
  z.re = w.re ∧ |z.re-E| ≤ r ∧ z.im ≠ 0 ∧ w.im ≠ 0 ∧
  (N:ℝ)^(δ-1) ≤ height z w ∧ |z.im| ≤ h ∧ |w.im| ≤ h

def IsSolution (D : DysonData P) (z w : ℂ) (A T : InternalMatrix d) : Prop :=
  P.stability (D.M z) (D.M w) T = D.M z * A * D.M w

def error (W : WignerInput k β Ω μ) (P : Pencil k d) (N : ℕ) (z w : ℂ)
    (A T : InternalMatrix d) (ω : Ω) : InternalMatrix d :=
  physicalBlockMean (N:ℂ)⁻¹ (P.physicalTwoResolvent z w (fun j => W.X N j ω) A) - T

/-- Common domain certificate prevents an empty set of deterministic solutions.
All boundary limits used in the test are required to exist. -/
def ValidStrip (D : DysonData P) (E r h : ℝ) : Prop :=
  0 < r ∧ 0 < h ∧ h ≤ 1 ∧
  (∀ x : ℝ, |x-E| ≤ r → ∃ b, PaperRegular D x b) ∧
  ∀ z w : ℂ, z.re = w.re → |z.re-E| ≤ r → z.im ≠ 0 → w.im ≠ 0 →
    |z.im| ≤ h → |w.im| ≤ h → Function.Bijective (P.stability (D.M z) (D.M w))

def Test (D : DysonData P) (x : ℝ) (A : InternalMatrix d) : Prop :=
  ‖A‖ ≤ 1 ∧ Matrix.trace (hermitianImag (dysonBoundaryValue D x) * A) = 0

/-- Theorem 4.2 as one bad set, with the L2 operator norm. -/
def TwoLaw (W : WignerInput k β Ω μ) (D : DysonData P) (E r h : ℝ) : Prop :=
  ∀ δ ε s : ℝ, 0 < δ → δ < 1 → 0 < ε → 0 < s →
    ∀ᶠ N : ℕ in atTop,
      μ {ω | ∃ z w : ℂ, Pair E r h δ N z w ∧ ∃ A T : InternalMatrix d, ‖A‖ ≤ 1 ∧
        IsSolution D z w A T ∧ (N:ℝ)^ε / ((N:ℝ) * height z w ^ 2) <
          ‖error W P N z w A T ω‖} ≤ ENNReal.ofReal ((N:ℝ)^(-s))

def threeRates (n η : ℝ) : ℝ :=
  1/(n^2 * η^3) + 1/(n * η^((3:ℝ)/2)) + 1/(n^((3:ℝ)/2) * η^((5:ℝ)/2))

/-- Proposition 4.3 takes the norm after integration. -/
def MeanLaw (W : WignerInput k β Ω μ) (D : DysonData P) (E r h : ℝ) : Prop :=
  ∀ δ ξ : ℝ, 0 < δ → δ < 1 → 0 < ξ →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ N : ℕ in atTop, ∀ z w : ℂ, Pair E r h δ N z w →
      ∀ A C T : InternalMatrix d, Test D z.re A → Test D z.re C → IsSolution D z w A T →
        let f := fun ω => Matrix.trace (error W P N z w A T ω * C)
        Integrable f μ ∧ ‖∫ ω, f ω ∂μ‖ ≤ M * (N:ℝ)^ξ * threeRates N (height z w)

/-- Open target, specialized to the physical branch of a literal Schur pencil.
The two estimates share the interval. Use separate proof declarations for 4.2 and 4.3. -/
def PairTarget {κ : Type*} [Fintype κ] [DecidableEq κ]
    {L : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : L.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) : Prop :=
  let D := (S.fockSchurRealization hp).dysonData
  IsProbabilityMeasure μ → (β = .one → RealCoefficients p) → Nonconstant p →
  (∃ b, PaperRegular D E b) → ∃ r h, ValidStrip D E r h ∧ TwoLaw W D E r h ∧ MeanLaw W D E r h

#check PairTarget
end PolynomialWigner.Paper45
