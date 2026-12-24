import PolynomialWigner.FockDensityNeighborhood
import PolynomialWigner.StieltjesDensity

/-! The actual polynomial Fock spectral law has the article's real-analytic
Stieltjes boundary density away from finitely many real energies. The conclusion
is equality of measures, not only a pointwise formula for a transform. -/
noncomputable section
open scoped Topology ENNReal BigOperators ComplexOrder
open Filter MeasureTheory Set
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}

/-- The physical density measure of the actual Fock law. -/
def fockDensityMeasure (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (fockSpectralDensity p hp x))

/-- Stable analytic Dyson continuation gives local equality of the spectral
measure and its canonically defined Stieltjes boundary density. -/
theorem conditionR_stieltjes_local_density {L : Pencil k d}
    (D : DysonData L) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hst : ∀ z : ℂ, 0 < z.im → D.M z 0 0 = ∫ x, ((x : ℂ) - z)⁻¹ ∂μ)
    (hρ : Measurable (stieltjesBoundaryDensity μ))
    (E : ℝ) (hR : ConditionR D E) (hHol : UpperHolomorphic D) :
    ∃ ε : ℝ, 0 < ε ∧ μ.restrict (Metric.ball E ε) =
      (volume.withDensity (fun x => ENNReal.ofReal (stieltjesBoundaryDensity μ x))).restrict
        (Metric.ball E ε) := by
  obtain ⟨R, hR', F, hF, hagree, hρeq⟩ :=
    conditionR_exists_density_neighborhood D μ hst E hR hHol
  exact ⟨R / 2, half_pos hR', stieltjes_boundary_restrict_eq_withDensity μ hR' F
    hF.continuousOn (fun z hz him => (hagree z hz him).symm) _ hρ hρeq⟩

/-- Local density identities patch on an arbitrary set of regular energies. -/
theorem conditionR_stieltjes_density_on_set {L : Pencil k d}
    (D : DysonData L) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hst : ∀ z : ℂ, 0 < z.im → D.M z 0 0 = ∫ x, ((x : ℂ) - z)⁻¹ ∂μ)
    (hρ : Measurable (stieltjesBoundaryDensity μ))
    (hHol : UpperHolomorphic D) (U : Set ℝ) (hR : ∀ E ∈ U, ConditionR D E) :
    μ.restrict U =
      (volume.withDensity (fun x => ENNReal.ofReal (stieltjesBoundaryDensity μ x))).restrict U := by
  apply restrict_eq_of_locally_restrict_eq
  intro E hE
  obtain ⟨ε, hε, heq⟩ := conditionR_stieltjes_local_density D μ hst hρ E (hR E hE) hHol
  exact ⟨Metric.ball E ε, Metric.ball_mem_nhds E hε, heq⟩

/-- The canonical Fock law equals its real-analytic physical density outside a
finite real exceptional set. The statement concerns actual probability and
Lebesgue measures, with the same density as equation (1.6). -/
theorem fockSpectralLaw_density_outside_finite_set (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p) :
    ∃ exceptional : Set ℝ, exceptional.Finite ∧
      AnalyticOnNhd ℝ (fockSpectralDensity p hp) exceptionalᶜ ∧
      (∀ E ∉ exceptional, 0 ≤ fockSpectralDensity p hp E) ∧
      (fockSpectralLaw p hp : Measure ℝ).restrict exceptionalᶜ =
        (fockDensityMeasure p hp).restrict exceptionalᶜ := by
  obtain ⟨d, L, D, _, _, hHol, _, hst, S, hS, hR, ha, hn, _⟩ :=
    exists_minimal_physical_boundary_linearization p hp hnc
  refine ⟨S, hS, ha, hn, ?_⟩
  exact conditionR_stieltjes_density_on_set D (fockSpectralLaw p hp : Measure ℝ)
    (fun z hz => hst z (ne_of_gt hz)) (measurable_fockSpectralDensity p hp hnc)
    hHol Sᶜ hR

/-- The singular part left by the density theorem is supported on a finite set. -/
theorem fockSpectralLaw_density_decomposition (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p) :
    ∃ S : Set ℝ, S.Finite ∧ (fockSpectralLaw p hp : Measure ℝ) =
      fockDensityMeasure p hp + (fockSpectralLaw p hp : Measure ℝ).restrict S := by
  obtain ⟨S, hS, _, _, heq⟩ := fockSpectralLaw_density_outside_finite_set p hp hnc
  have hz : fockDensityMeasure p hp S = 0 :=
    withDensity_absolutelyContinuous volume _ (hS.measure_zero volume)
  have hν : (fockDensityMeasure p hp).restrict Sᶜ = fockDensityMeasure p hp := by
    have hh := Measure.restrict_compl_add_restrict (μ := fockDensityMeasure p hp) hS.measurableSet
    rwa [Measure.restrict_zero_set hz, add_zero] at hh
  refine ⟨S, hS, ?_⟩
  rw [← hν, ← heq]
  exact (Measure.restrict_compl_add_restrict hS.measurableSet).symm

theorem fockDensityMeasure_le_fockSpectralLaw (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p) :
    fockDensityMeasure p hp ≤ (fockSpectralLaw p hp : Measure ℝ) := by
  obtain ⟨S, _, hS⟩ := fockSpectralLaw_density_decomposition p hp hnc
  rw [hS]
  apply Measure.le_iff.mpr
  intro A _hA
  rw [Measure.add_apply]
  exact le_self_add

/-- The density measure is a genuine finite measure, with mass at most one. -/
theorem fockDensityMeasure_isFinite (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p) :
    IsFiniteMeasure (fockDensityMeasure p hp) :=
  isFiniteMeasure_of_le (fockSpectralLaw p hp : Measure ℝ)
    (fockDensityMeasure_le_fockSpectralLaw p hp hnc)

end PolynomialWigner
