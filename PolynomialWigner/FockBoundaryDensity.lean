import PolynomialWigner.MinimalFiniteRegularity
import PolynomialWigner.PhysicalBoundaryData

/-! The scalar density defined in (1.6), attached to the actual compact Fock law.
It is independent of the choice of linearization.  At every regular energy it
is real analytic and its positive points give the article's boundary data. -/
noncomputable section
open scoped Topology BigOperators ComplexOrder
open Filter MeasureTheory Set
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 800000
variable {k d : ℕ}

/-- The density convention in equation (1.6), using an actual scalar upper limit. -/
def stieltjesBoundaryDensity (μ : Measure ℝ) (E : ℝ) : ℝ :=
  (limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ =>
    (∫ x, ((x : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹ ∂μ).im)) / Real.pi

/-- The physical density of the actual polynomial Fock spectral measure. -/
def fockSpectralDensity (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) : ℝ → ℝ :=
  stieltjesBoundaryDensity (fockSpectralLaw p hp : Measure ℝ)

/-- Matrix boundary convergence determines the scalar density directly from
its measure definition; there is no assumed identification of two densities. -/
theorem stieltjesBoundaryDensity_eq_of_matrix_limit {L : Pencil k d} (D : DysonData L)
    (μ : Measure ℝ)
    (hst : ∀ z : ℂ, 0 < z.im → D.M z 0 0 = ∫ x, ((x : ℂ) - z)⁻¹ ∂μ)
    (E : ℝ) {B : InternalMatrix d}
    (hlim : Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 B)) :
    stieltjesBoundaryDensity μ E = (B 0 0).im / Real.pi := by
  have hc : Continuous (fun A : InternalMatrix d => (A 0 0).im) := by fun_prop
  have ht : Tendsto (fun η : ℝ =>
      (∫ x, ((x : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹ ∂μ).im)
      (𝓝[>] 0) (𝓝 (B 0 0).im) := by
    apply (hc.tendsto B |>.comp hlim).congr'
    filter_upwards [eventually_mem_nhdsWithin] with η hη
    exact congrArg Complex.im (hst _ (by simpa using hη))
  exact congrArg (fun x : ℝ => x / Real.pi) ht.limUnder_eq

theorem conditionR_density_eq_stieltjesBoundaryDensity {L : Pencil k d}
    (D : DysonData L) (μ : Measure ℝ)
    (hst : ∀ z : ℂ, 0 < z.im → D.M z 0 0 = ∫ x, ((x : ℂ) - z)⁻¹ ∂μ)
    (E : ℝ) (hR : ConditionR D E) (hHol : UpperHolomorphic D) :
    stieltjesBoundaryDensity μ E = dysonBoundaryDensity D E :=
  stieltjesBoundaryDensity_eq_of_matrix_limit D μ hst E
    (conditionR_tendsto_boundaryValue D E hR hHol)

/-- A physical analytic upper germ also identifies the actual measure density
throughout a real neighborhood, by uniqueness of each scalar limit. -/
theorem stieltjesBoundaryDensity_eventually_eq {L : Pencil k d} (D : DysonData L)
    (μ : Measure ℝ)
    (hst : ∀ z : ℂ, 0 < z.im → D.M z 0 0 = ∫ x, ((x : ℂ) - z)⁻¹ ∂μ)
    {E : ℝ} {F : ℂ → InternalMatrix d} (hF : AnalyticAt ℂ F E)
    (hagree : ∀ᶠ z : ℂ in 𝓝 (E : ℂ), 0 < z.im → D.M z = F z) :
    ∀ᶠ x : ℝ in 𝓝 E, stieltjesBoundaryDensity μ x = (F x 0 0).im / Real.pi := by
  have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 E) (𝓝 (E : ℂ)) :=
    Complex.continuous_ofReal.tendsto E
  filter_upwards [hc.eventually hF.eventually_continuousAt,
    hc.eventually hagree.eventually_nhds] with x hx hxa
  exact stieltjesBoundaryDensity_eq_of_matrix_limit D μ hst x
    (upper_limit_of_continuous_germ D x F hx hxa)

theorem conditionR_analyticAt_stieltjesBoundaryDensity {L : Pencil k d}
    (D : DysonData L) (μ : Measure ℝ)
    (hst : ∀ z : ℂ, 0 < z.im → D.M z 0 0 = ∫ x, ((x : ℂ) - z)⁻¹ ∂μ)
    (E : ℝ) (hR : ConditionR D E) (hHol : UpperHolomorphic D) :
    AnalyticAt ℝ (stieltjesBoundaryDensity μ) E := by
  obtain ⟨F, hF, hagree, _, _⟩ := conditionR_upper_analytic_continuation D E hR hHol
  exact (analyticAt_boundary_density hF).congr
    ((stieltjesBoundaryDensity_eventually_eq D μ hst hF hagree).mono fun _ h => h.symm)

/-- An actual minimal physical linearization with the canonical scalar density
and all boundary data needed by Proposition 2.11. Only normalized irreducibility
remains to obtain the single mixed density mode. -/
theorem exists_minimal_physical_boundary_linearization
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p) :
    ∃ d : ℕ, ∃ L : Pencil k d, ∃ D : DysonData L,
      L.Realizes p ∧ d + 1 = Module.finrank ℂ (PolynomialMinimalState p) ∧
      UpperHolomorphic D ∧
      (∀ z : ℂ, 0 < z.im → (hermitianImag (D.M z)).PosSemidef) ∧
      (∀ z : ℂ, z.im ≠ 0 → D.M z 0 0 =
        ∫ x, ((x : ℂ) - z)⁻¹ ∂(fockSpectralLaw p hp : Measure ℝ)) ∧
      ∃ exceptional : Set ℝ, exceptional.Finite ∧
        (∀ E ∉ exceptional, ConditionR D E) ∧
        (∀ E ∉ exceptional, AnalyticAt ℝ (fockSpectralDensity p hp) E) ∧
        (∀ E ∉ exceptional, 0 ≤ fockSpectralDensity p hp E) ∧
        ∀ E ∉ exceptional, 0 < fockSpectralDensity p hp E →
          (physicalBoundaryData D E).sigma = Real.pi * fockSpectralDensity p hp E ∧
          Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
            (𝓝[>] 0) (𝓝 (physicalBoundaryData D E).plus) := by
  obtain ⟨d, L, D, hreal, hdim, hHol, hpos, hst, S, hS, hR⟩ :=
    exists_minimal_physical_regular_linearization p hp hnc
  have hst' : ∀ z : ℂ, 0 < z.im → D.M z 0 0 =
      ∫ x, ((x : ℂ) - z)⁻¹ ∂(fockSpectralLaw p hp : Measure ℝ) :=
    fun z hz => hst z (ne_of_gt hz)
  have heq : ∀ E ∉ S, fockSpectralDensity p hp E = dysonBoundaryDensity D E :=
    fun E hE => conditionR_density_eq_stieltjesBoundaryDensity D _ hst' E (hR E hE) hHol
  refine ⟨d, L, D, hreal, hdim, hHol, hpos, hst, S, hS, hR, ?_, ?_, ?_⟩
  · intro E hE
    exact conditionR_analyticAt_stieltjesBoundaryDensity D _ hst' E (hR E hE) hHol
  · intro E hE
    rw [heq E hE]
    exact conditionR_boundaryDensity_nonneg D E (hR E hE) hHol hpos
  · intro E hE hρ
    rw [heq E hE] at hρ ⊢
    exact (conditionR_physicalBoundaryData D E (hR E hE) hHol hpos hρ).2

/-- The physical scalar density is Borel measurable, including its finitely
many exceptional values. -/
theorem measurable_fockSpectralDensity (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p) :
    Measurable (fockSpectralDensity p hp) := by
  classical
  obtain ⟨d, L, D, _, _, _, _, _, S, hS, _, ha, _, _⟩ :=
    exists_minimal_physical_boundary_linearization p hp hnc
  have hc : ContinuousOn (fockSpectralDensity p hp) Sᶜ :=
    fun E hE => (ha E hE).continuousAt.continuousWithinAt
  simpa only [Set.piecewise_same] using
    (hS.continuousOn (fockSpectralDensity p hp)).measurable_piecewise
      hc hS.measurableSet

end PolynomialWigner
