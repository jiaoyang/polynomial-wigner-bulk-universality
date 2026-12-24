import PolynomialWigner.RaisedMicroscopicWindow
import PolynomialWigner.MinimalOrdinaryCounting

/-! Actual microscopic entry control from the original Wigner hypotheses and Condition R. -/
noncomputable section
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem minimal_guarded_microscopic_entries
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hnil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (E σ : ℝ) (hσ : 0<σ)
    (hR : ConditionR (minimalFockSchurRealization p hp b₀ hnil hb hr ho hs B).dysonData E)
    (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v : ℕ → K) :
    StochasticallyDominated μ
      (fun N ω => ‖((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
        (guardedSpectralParameter N E σ (v N)) (fun r => W.X N r ω))⁻¹‖) (fun _=>1) := by
  obtain ⟨a,ha,hentry⟩ := W.minimal_ordinary_single_entry_events
    p hp b₀ hnil hb hr ho hs B E hR
  apply polynomialMinimalPencil_entries_of_small_raised p hp b₀ hnil hb hr ho hs B μ
    (fun N ω r => W.X N r ω) (fun N ω r => W.hermitian N r ω)
    (fun N => guardedSpectralParameter N E σ (v N))
    (fun N => guardedSpectralParameter_im_ne N E σ (v N))
  intro δ hδ hδ1
  let z : ℕ → ℂ := fun N => ((guardedSpectralParameter N E σ (v N)).re:ℂ)+
    ((|(guardedSpectralParameter N E σ (v N)).im| * (N:ℝ)^δ:ℝ):ℂ)*Complex.I
  have hwindow : ∀ᶠ N : ℕ in atTop,
      |(z N).re-E|≤a ∧ (N:ℝ)^(δ/2-1)≤(z N).im ∧ (z N).im≤1 := by
    filter_upwards [eventually_guarded_raised_window E σ a δ hσ ha hδ hδ1 K hK hoff]
      with N hN
    simpa [z] using hN (v N) (v N).property
  exact (hentry (δ/2) (half_pos hδ) (by linarith) z hwindow).some.stochasticallyDominated

end WignerInput
end PolynomialWigner
