import PolynomialWigner.PolynomialBlockTraceConcentration
import PolynomialWigner.MinimalBackgroundTraceIdentity

/-! High-probability initialization of the actual polynomial Schur background. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The actual normalized diagonal Schur background. -/
def minimalBackgroundMean (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (N : ℕ) (ω : Ω) : InternalMatrix (Fintype.card κ) :=
  blockVectorMean (fun i=>physicalBlocks
    (minimalSchurBackground p b₀ hb hr B (fun r=>W.X (N+1) r ω)) i i)

/-- The original random-matrix background approaches the physical Fock limit
with arbitrarily small polynomial exceptional probabilities at every fixed
tolerance. This is proved from the original Wigner assumptions. -/
theorem eventually_minimalBackgroundMean_close
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    {ε D : ℝ} (hε : 0<ε) (hD : 0<D) :
    ∀ᶠ N : ℕ in atTop,μ {ω|ε<‖W.minimalBackgroundMean p b₀ hb hr B N ω-
      (minimalFockSchurRealization p hp b₀ hN hb hr ho hs B).limit‖}≤
        ENNReal.ofReal (((N+1:ℕ):ℝ)^(-D)) := by
  let A := minimalNumberedBackgroundPolynomial p b₀ hb hr B
  have he : ∀N ω,W.minimalBackgroundMean p b₀ hb hr B N ω=
      W.normalizedPolynomialBlockTrace A (N+1) ω := by
    intro N ω
    ext a b
    exact minimalBackgroundMean_entry_eq_trace p b₀ hb hr B (fun r=>W.X (N+1) r ω) a b
  have hl : (minimalFockSchurRealization p hp b₀ hN hb hr ho hs B).limit=
      polynomialBlockTraceLimit A := by
    ext a b
    exact minimalFockLimit_entry_eq_background p hp b₀ hN hb hr ho hs B a b
  simp_rw [he,hl]
  exact (tendsto_add_atTop_nat 1).eventually (W.eventually_normalizedPolynomialBlockTrace_close A hε hD)

end WignerInput
end PolynomialWigner
