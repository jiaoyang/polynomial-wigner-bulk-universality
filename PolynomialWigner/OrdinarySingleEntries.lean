import PolynomialWigner.OrdinaryAveragedReference

/-! Original single-entry local-law events provide the raised-height
entrywise inverse bound used in the proved microscopic descent. -/
noncomputable section
open scoped Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- An ordinary single-entry estimate at a deterministic spectral sequence.
The event concerns the original ensemble and actual evaluated pencil. -/
structure OrdinarySingleEntryEvent {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (W : WignerInput k β Ω μ) (P : Pencil k d) (z : ℕ → ℂ) where
  bound : ℝ
  bound_nonneg : 0≤bound
  good : ℕ → Set Ω
  tail : ∀q : ℝ,0<q → ∀ᶠ N in atTop,μ (good N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-q))
  single : ∀ᶠ N in atTop,∀ω∈good N,∀i j,‖((P.evaluate (z N) (fun r=>W.X N r ω))⁻¹) i j‖≤bound

/-- The entrywise inverse norm obeys the ordinary stochastic bound directly
from the simultaneous entry event. -/
theorem OrdinarySingleEntryEvent.stochasticallyDominated {k d : ℕ} {β : Beta}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : WignerInput k β Ω μ} {P : Pencil k d} {z : ℕ → ℂ}
    (O : OrdinarySingleEntryEvent W P z) :
    StochasticallyDominated μ (fun N ω=>‖(P.evaluate (z N) (fun r=>W.X N r ω))⁻¹‖) (fun _=>1) := by
  refine ⟨Eventually.of_forall (fun _=>zero_lt_one),?_⟩
  intro ε q hε hq
  filter_upwards [O.tail q hq,O.single,eventually_constant_le_nat_rpow O.bound ε hε]
    with N ht hs hb
  apply (measure_mono ?_).trans ht
  intro ω hω
  change ω∉O.good N
  intro hg
  have hh := (Matrix.norm_le_iff O.bound_nonneg).mpr (hs ω hg)
  exact (not_lt_of_ge (hh.trans hb)) (by simpa only [Set.mem_setOf_eq,abs_of_nonneg (norm_nonneg _),mul_one] using hω)

end PolynomialWigner
