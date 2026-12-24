import PolynomialWigner_Paper.Loop

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace PolynomialWigner.Paper45
namespace BH
open BourgadeHuang.RationalBulk

def UniformLoops {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (β : ℝ)
    (X : ℕ → Ω → AnchoredCountingState) : Prop :=
  ∀ n : ℕ, ∀ T : Set ℂ, IsCompact T → (∀ w ∈ T, w.im ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ w ∈ T, ∀ v : Fin n → ℂ, (∀ j, v j ∈ T) →
      ‖∫ ω, BourgadeHuang.RationalBulk.loopIntegrand β (X N ω) w v ∂μ‖ < ε

theorem pointwise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {β : ℝ}
    {X : ℕ → Ω → AnchoredCountingState} (h : UniformLoops μ β X) :
    BourgadeHuang.RationalBulk.VanishingHierarchy μ β X := by
  intro n w hw v hv
  let T : Set ℂ := {w} ∪ Set.range v
  have ht : IsCompact T := isCompact_singleton.union (Set.finite_range v).isCompact
  have hoff (z) (hz : z ∈ T) : z.im ≠ 0 := by
    rcases hz with h|⟨j,rfl⟩
    · rwa [Set.mem_singleton_iff.mp h]
    exact hv j
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h n T ht hoff ε he] with N hN
  rw [dist_zero_right]
  exact hN w (Or.inl rfl) v (fun j => Or.inr ⟨j,rfl⟩)

end BH

/-- Theorem 6.2 under the weaker pointwise hypothesis. The anchor is the
value at i. The law in the conclusion is the counting marginal of the
Gaussian beta limit at the scale fixed in the pinned BH library. -/
theorem characterization (β : ℚ) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → AnchoredCountingState) (hX : ∀ N, Measurable (X N))
    (hm : ∀ N q : ℕ, Integrable (fun ω => ‖(X N ω).val.2‖ ^ q) μ)
    (h : BourgadeHuang.RationalBulk.VanishingHierarchy μ (β : ℝ) X) :
    VagueLawConverges μ (fun N ω => (X N ω).val.1)
      (BourgadeHuang.RationalBulk.sineBetaLaw β hβ : Measure LocalCountingMeasure) := by
  have hw := BourgadeHuang.RationalBulk.weakLawConverges_of_vanishingHierarchy_and_uniqueness
    μ (β : ℝ) X hX hm h (BourgadeHuang.RationalBulk.sineBetaAnchoredLaw β hβ)
    (BourgadeHuang.RationalBulk.sineBetaAnchoredLaw_unique β hβ)
  exact BourgadeHuang.RationalBulk.anchored_sequence_vagueLawConverges μ X
    (BourgadeHuang.RationalBulk.sineBetaAnchoredLaw β hβ) hw

theorem characterizationUniform (β : ℚ) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → AnchoredCountingState) (hX : ∀ N, Measurable (X N))
    (hm : ∀ N q : ℕ, Integrable (fun ω => ‖(X N ω).val.2‖ ^ q) μ)
    (h : BH.UniformLoops μ (β : ℝ) X) :
    VagueLawConverges μ (fun N ω => (X N ω).val.1)
      (BourgadeHuang.RationalBulk.sineBetaLaw β hβ : Measure LocalCountingMeasure) :=
  characterization β hβ μ X hX hm (BH.pointwise h)

#print axioms characterizationUniform
end PolynomialWigner.Paper45
