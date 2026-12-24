import PolynomialWigner.SchurControlGrowth
import PolynomialWigner.PolynomialSchurInitialization

/-! Concrete finite-matrix Schur decompositions with a fixed polynomial
background and polynomial coefficient bounds. This packages algebraic data,
not local-law or probabilistic conclusions. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}

structure Pencil.PolynomialSchurFamily (P : Pencil k d) where
  backgroundPolynomial : Matrix (Fin (d+1)) (Fin (d+1)) (NCPolynomial k)
  backgroundBound : ℝ→ℝ
  liftBound : ℝ→ℝ
  backgroundBound_nonneg : ∀R,0≤backgroundBound R
  liftBound_nonneg : ∀R,0≤liftBound R
  backgroundBound_polynomial : CutoffPolynomialBound backgroundBound
  liftBound_polynomial : CutoffPolynomialBound liftBound
  representation : ∀{N : ℕ},∀X : Fin k→Matrix (Fin N) (Fin N) ℂ,
    (∀r,(X r).conjTranspose=X r) → P.SchurRepresentation X
  background_eq : ∀{N : ℕ},∀X : Fin k→Matrix (Fin N) (Fin N) ℂ,
    ∀hX : ∀r,(X r).conjTranspose=X r,
      (representation X hX).D=evalPolynomialMatrix backgroundPolynomial X
  background_action : ∀{N : ℕ},0<N → ∀X : Fin k→Matrix (Fin N) (Fin N) ℂ,
    ∀hX : ∀r,(X r).conjTranspose=X r,∀R : ℝ,1≤R →
      (∀r,L2ActionBound (X r) R) → L2ActionBound (representation X hX).D (backgroundBound R)
  lift_action : ∀{N : ℕ},0<N → ∀X : Fin k→Matrix (Fin N) (Fin N) ℂ,
    ∀hX : ∀r,(X r).conjTranspose=X r,∀R : ℝ,1≤R →
      (∀r,L2ActionBound (X r) R) → L2ActionBound (representation X hX).V (liftBound R)

namespace Pencil.PolynomialSchurFamily
variable {P : Pencil k d} (F : P.PolynomialSchurFamily)

 theorem uniformSchurControl (R : ℝ) (hR : 1≤R) :
    UniformSchurControl P R (F.backgroundBound R) (F.liftBound R) := by
  intro N hN X hX hbound
  exact ⟨F.representation X hX,F.background_action hN X hX R hR hbound,
    F.lift_action hN X hX R hR hbound⟩

 theorem backgroundMean_eq_trace {N : ℕ}
    (X : Fin k→Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (a b : Fin (d+1)) :
    (F.representation X hX).backgroundMean a b=
      ((N+1:ℕ):ℂ)⁻¹*Matrix.trace (evalMatrix (F.backgroundPolynomial a b) X) := by
  change blockVectorMean (fun i=>physicalBlocks (F.representation X hX).D i i) a b=_
  rw [F.background_eq X hX]
  simp only [blockVectorMean,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,
    physicalBlocks_apply,evalPolynomialMatrix,Matrix.trace,Matrix.diag_apply]

 include F in
 theorem uniform_atom_growth {p : NCPolynomial k} (hP : P.Realizes p)
    (a : ℕ) (R : ℝ) (hR : 0≤R) :
    ∃A : ℝ,0≤A ∧ ∃m : ℕ,∀N : ℕ,0<N → ∀z : ℂ,z.im≠0 →
      |z.im|⁻¹≤(N:ℝ)^a → ‖z‖≤R → ∀x : EntryIndex k N→ℂ,∀w : FluctuationWord.Atom (Fin N),
      ‖FluctuationWord.coordinateAtom P z w x‖≤A*scaledEntryEnvelope N x^m :=
  P.uniform_atom_growth_of_schur_control hP F.backgroundBound F.liftBound
    F.backgroundBound_nonneg F.liftBound_nonneg F.backgroundBound_polynomial
    F.liftBound_polynomial F.uniformSchurControl a R hR

variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 include F in
 theorem coefficientEvent {ε : ℝ} (hε : 0<ε) : Nonempty (UniformSchurCoefficientEvent W P ε) :=
  W.exists_uniformSchurCoefficientEvent P F.backgroundBound F.liftBound
    F.backgroundBound_nonneg F.liftBound_nonneg F.backgroundBound_polynomial
    F.liftBound_polynomial F.uniformSchurControl hε

 theorem highImaginary_initialization (D : DysonData P)
    (hlimit : Tendsto D.M (cocompact ℂ) (𝓝 (WignerInput.polynomialBlockTraceLimit F.backgroundPolynomial)))
    (γ : ℝ) (hγ : 0<γ) {ε s : ℝ} (hε : 0<ε) (hs : 0<s) :
    ∀ᶠN : ℕ in atTop,μ {ω|∃E : ℝ,ε<‖P.resolventMean (highImaginaryParameter E γ N)
      (fun r=>W.X (N+1) r ω)-D.M (highImaginaryParameter E γ N)‖}≤
        ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s)) := by
  apply W.eventually_resolventMean_highImaginary_of_polynomial_background P D F.backgroundPolynomial
    (fun N ω=>F.representation (fun r=>W.X (N+1) r ω) (fun r=>W.hermitian (N+1) r ω))
    _ F.liftBound F.liftBound_nonneg F.liftBound_polynomial _ hlimit γ hγ hε hs
  · intro N ω
    ext a b
    exact F.backgroundMean_eq_trace _ _ a b
  · intro N ω R hR hbound
    exact F.lift_action (Nat.succ_pos _) _ _ R hR hbound

end Pencil.PolynomialSchurFamily
end PolynomialWigner
