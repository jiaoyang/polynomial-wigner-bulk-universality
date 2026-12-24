import PolynomialWigner_Paper.Boundary
import PolynomialWigner_Paper.RegularHS

noncomputable section
open Matrix MeasureTheory Filter
open scoped Topology
namespace PolynomialWigner.Paper45
set_option maxHeartbeats 1400000
variable {k : ℕ} {p : NCPolynomial k}

section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Lemma 3.6 on the physical branch. The constants are chosen before x. -/
theorem physicalBoundary (L : Realization p) (hp : SelfAdjointPolynomial p)
    (E : ℝ) (hr : ConditionR (branch L hp) E) :
    let D := branch L hp
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ StripR D E δ C ∧ ∀ x : ℝ, |x-E| < δ →
    let M := dysonBoundaryValue D x
    let Q := hermitianImag M
    Tendsto (fun η : ℝ => D.M ((x:ℂ) + η * Complex.I)) (𝓝[>] 0) (𝓝 M) ∧
    Tendsto (fun η : ℝ => D.M ((x:ℂ) - η * Complex.I)) (𝓝[>] 0) (𝓝 Mᴴ) ∧
    (∀ η : ℝ, 0 < η → ‖D.M ((x:ℂ) + η * Complex.I) - M‖ ≤ C^3 * η) ∧
    AnalyticAt ℝ (dysonBoundaryValue D) x ∧ IsUnit M ∧
    M⁻¹ = L.P.constant x - L.P.variance M ∧
    StableWithBound (L.P.stability M M) C ∧ StableWithBound (L.P.stability Mᴴ Mᴴ) C ∧
    Q = M * L.P.variance Q * Mᴴ ∧ Q = Mᴴ * L.P.variance Q * M ∧
    (Q 0 0).re = Real.pi * fockSpectralDensity p hp x := by
  obtain ⟨δ,C,hd,hc,h⟩ := hr
  refine ⟨δ,C,hd,hc,h,fun x hx => ?_⟩
  exact boundaryValues (branch L hp) hc (E:=E) (δ:=δ) h
    (L.S.fockSchurRealization hp).upperHolomorphic hx (fockSpectralLaw p hp : Measure ℝ)
    (fun z hz => (physicalMDE L hp).2.2.2.1 z hz.ne')
end

open scoped Matrix.L2OpNorm
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Lemma 4.8 with the stochastic bound for the actual normalized trace.
Construct the two-point control and the joint event from the paper inputs. -/
theorem regularGramLaw (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) {b : BoundaryData (Fintype.card κ)}
    (hr : PaperRegular (S.fockSchurRealization hp).dysonData E b) :
    let D := (S.fockSchurRealization hp).dysonData
    ∃ r h, ValidStrip D E r h ∧ TwoLaw W D E r h ∧
      ∀ γ ε : ℝ, 0 < γ → γ ≤ 1 → 0 < ε →
      ∃ G, HighProbability μ G ∧ ∀ᶠ N : ℕ in atTop, ∀ ω ∈ G N,
      ∀ z w, Pair E r h γ N z w → ∀ A, Test D z.re A →
        let Y := fullPair P (fun i => W.X N i ω) z w A
        (trace (Y*Yᴴ)).re / (N:ℝ) ≤ (N:ℝ)^ε/height z w ^2*(1+psi N (height z w)) := by
  obtain ⟨r,h,_,_,_,_,H,_,hc,_,J⟩ := twoEvent S hp W E hr
  obtain ⟨B,_,hb⟩ := regularHS S hp W H J hc
  refine ⟨r,h,H.valid,J.law,?_⟩
  intro γ ε hg hg' he
  obtain ⟨G,hG,h⟩ := hb γ (ε/2) hg hg' (by positivity)
  refine ⟨G,hG,?_⟩
  filter_upwards [h,eventually_nat_rpow_mul_constant_le (by linarith : ε/2 < ε) B]
    with N hn hN ω hω z w a A ha
  apply ((hn ω hω).traceGram a ha).trans
  have ht : 0 < height z w := a.heightPos
  apply mul_le_mul_of_nonneg_right _ (by unfold psi; positivity)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact hN

#print axioms physicalBoundary
#print axioms regularGramLaw
end PolynomialWigner.Paper45
