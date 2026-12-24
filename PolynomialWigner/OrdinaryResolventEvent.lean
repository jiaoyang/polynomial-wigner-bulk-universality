import PolynomialWigner.CanonicalSchurBounds
import PolynomialWigner.ScaledActualMomentEvent

/-! Only ordinary one-resolvent estimates enter the final moment assembly. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The original one-resolvent event, with an arbitrary small stochastic
loss. All estimates concern one undifferentiated resolvent or the input matrices. -/
structure OrdinaryResolventEvent {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (W : WignerInput k β Ω μ) (P : Pencil k d) (D : DysonData P)
    (E : ℝ) (η : ℕ → ℝ) (R M ρ : ℝ) where
  good : ℕ → Set Ω
  measurable_good : ∀ N,MeasurableSet (good N)
  tail : ∀ q : ℕ, ∀ᶠ N in atTop, μ (good N)ᶜ ≤ ENNReal.ofReal (((N:ℝ)^q)⁻¹)
  input : ∀ N,0<N → ∀ ω∈good N,∀ r,L2ActionBound (W.X N r ω) R
  single : ∀ N,0<N → ∀ ω∈good N,∀ (s:Bool) i j,
    ‖P.physicalResolvent (schurSignedParameter E (η N) s) (fun r=>W.X N r ω) i j‖≤M
  offdiagonal : ∀ N,0<N → ∀ ω∈good N,∀ (s:Bool) i j,i≠j →
    ‖P.physicalResolvent (schurSignedParameter E (η N) s) (fun r=>W.X N r ω) i j‖≤
      (N:ℝ)^ρ/(Real.sqrt N*Real.sqrt (η N))
  averaged : ∀ N,0<N → ∀ ω∈good N,∀ w:ℂ,‖w-(E:ℂ)‖<2*η N → η N/2≤|w.im| →
    ‖physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent w (fun r=>W.X N r ω))-D.M w‖≤
      (N:ℝ)^ρ/((N:ℝ)*|w.im|)

/-- A deterministic finite initial segment can be removed from a good
event without altering any of its overwhelming probability conclusions. -/
theorem ordinary_event_tail_restrict {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (good : ℕ → Set Ω) (p : ℕ → Prop) [DecidablePred p]
    (htail : ∀ q : ℕ,∀ᶠ N in atTop,μ (good N)ᶜ≤ENNReal.ofReal (((N:ℝ)^q)⁻¹))
    (hp : ∀ᶠ N in atTop,p N) :
    ∀ q : ℕ,∀ᶠ N in atTop,μ (if p N then good N else ∅)ᶜ≤ENNReal.ofReal (((N:ℝ)^q)⁻¹) := by
  intro q
  filter_upwards [hp,htail q] with N hN ht
  simpa only [if_pos hN] using ht

end PolynomialWigner
