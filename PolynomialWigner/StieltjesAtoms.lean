import PolynomialWigner.LoopEquations
import PolynomialWigner.FockBoundaryDensity

/-! Atomic recovery for arbitrary finite spectral measures.  A finite upper
Stieltjes boundary limit excludes an atom; hence all atoms of the polynomial
Fock law belong to the proved finite exceptional set. -/
noncomputable section
open scoped Topology ENNReal ComplexOrder
open Filter MeasureTheory
namespace PolynomialWigner
variable (μ : Measure ℝ) [IsFiniteMeasure μ]

/-- The scalar off-real resolvent is bounded by the inverse imaginary height. -/
theorem norm_scalar_resolvent_le {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) :
    ‖((x : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  have him : |z.im| ≤ ‖(x : ℂ) - z‖ := by
    simpa using Complex.abs_im_le_norm ((x : ℂ) - z)
  rw [norm_inv]
  exact (inv_le_inv₀ (lt_of_lt_of_le (abs_pos.mpr hz) him) (abs_pos.mpr hz)).mpr him

/-- Integrability requires only that the measure be finite. -/
theorem integrable_scalar_resolvent {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun x : ℝ => ((x : ℂ) - z)⁻¹) μ := by
  have hc : Continuous (fun x : ℝ => ((x : ℂ) - z)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀
      (fun x => real_sub_offReal_ne_zero x hz)
  exact (integrable_const _).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_scalar_resolvent_le hz))

/-- The Poisson kernel identity for the imaginary Stieltjes transform. -/
theorem finite_stieltjes_im {z : ℂ} (hz : z.im ≠ 0) :
    (∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ).im =
      ∫ x : ℝ, z.im / Complex.normSq ((x : ℂ) - z) ∂μ := by
  have hi := integral_im (integrable_scalar_resolvent μ hz)
  change (∫ x : ℝ, (((x : ℂ) - z)⁻¹).im ∂μ) =
    (∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ).im at hi
  rw [← hi]
  congr 1
  funext x
  simp [Complex.inv_im]

/-- Dominated convergence recovers singleton mass from the normalized kernel. -/
theorem tendsto_integral_atomRecoveryKernel_finite (E : ℝ) :
    Tendsto (fun n => ∫ x, atomRecoveryKernel E (atomRecoveryHeight n) x ∂μ)
      atTop (𝓝 (μ {E}).toReal) := by
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => atomRecoveryKernel E (atomRecoveryHeight n) x)
    (f := ({E} : Set ℝ).indicator (fun _ => (1 : ℝ)))
    (fun _ => (1 : ℝ))
    (fun _ => (measurable_const.div
      (((measurable_id.sub measurable_const).pow_const 2).add measurable_const)).aestronglyMeasurable)
    (integrable_const 1) (fun n => ?_)
    (Filter.Eventually.of_forall (tendsto_atomRecoveryKernel E))
  · simpa only [integral_indicator_const (1 : ℝ) (measurableSet_singleton E),
      smul_eq_mul, mul_one, measureReal_def] using ht
  · apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [atomRecoveryKernel]; positivity)]
    have hn := atomRecoveryHeight_pos n
    exact (div_le_one (by positivity :
      0 < (x - E) ^ 2 + atomRecoveryHeight n ^ 2)).mpr (by nlinarith [sq_nonneg (x-E)])

/-- Stieltjes inversion for atoms, proved for every finite real measure. -/
theorem tendsto_finite_stieltjes_atom_mass (E : ℝ) :
    Tendsto (fun n => atomRecoveryHeight n *
      (∫ x, ((x : ℂ) - ((E : ℂ) + (atomRecoveryHeight n : ℂ) * Complex.I))⁻¹ ∂μ).im)
      atTop (𝓝 (μ {E}).toReal) := by
  have he (η : ℝ) (hη : 0 < η) :
      η * (∫ x, ((x : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹ ∂μ).im =
        ∫ x, atomRecoveryKernel E η x ∂μ := by
    rw [finite_stieltjes_im μ (by simpa using hη.ne')]
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    simp [atomRecoveryKernel, Complex.normSq_apply, pow_two, div_eq_mul_inv]
    ring
  simpa only [he _ (atomRecoveryHeight_pos _)] using
    tendsto_integral_atomRecoveryKernel_finite μ E

/-- Any finite upper boundary limit rules out a point mass. -/
theorem measure_singleton_eq_zero_of_stieltjes_limit (E : ℝ) {a : ℂ}
    (hlim : Tendsto (fun η : ℝ =>
      ∫ x, ((x : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹ ∂μ)
      (𝓝[>] 0) (𝓝 a)) : μ {E} = 0 := by
  have hh : Tendsto atomRecoveryHeight atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_atomRecoveryHeight,
      Filter.Eventually.of_forall atomRecoveryHeight_pos⟩
  have hz := tendsto_atomRecoveryHeight.mul
    ((Complex.continuous_im.tendsto a).comp (hlim.comp hh))
  have he : (μ {E}).toReal = 0 := by
    apply tendsto_nhds_unique (tendsto_finite_stieltjes_atom_mass μ E)
    simpa using hz
  exact (ENNReal.toReal_eq_zero_iff (μ {E})).mp he |>.resolve_right (measure_ne_top μ _)

/-- Regular physical Dyson energies are non-atomic for their actual spectral law. -/
theorem conditionR_measure_singleton_eq_zero {k d : ℕ} {L : Pencil k d}
    (D : DysonData L)
    (hst : ∀ z : ℂ, 0 < z.im → D.M z 0 0 = ∫ x, ((x : ℂ) - z)⁻¹ ∂μ)
    (E : ℝ) (hR : ConditionR D E) (hHol : UpperHolomorphic D) : μ {E} = 0 := by
  have hc : Continuous (fun A : InternalMatrix d => A 0 0) := by fun_prop
  apply measure_singleton_eq_zero_of_stieltjes_limit μ E
  apply (hc.tendsto (dysonBoundaryValue D E) |>.comp
    (conditionR_tendsto_boundaryValue D E hR hHol)).congr'
  filter_upwards [eventually_mem_nhdsWithin] with η hη
  exact hst _ (by simpa using hη)

/-- All possible atoms of a nonconstant polynomial Fock law lie in the finite
algebraic exceptional set. No global atomlessness claim is assumed here. -/
theorem fockSpectralLaw_atoms_finite {k : ℕ} (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p) :
    {E : ℝ | (fockSpectralLaw p hp : Measure ℝ) {E} ≠ 0}.Finite := by
  obtain ⟨d, L, D, _, _, hHol, _, hst, S, hS, hR⟩ :=
    exists_minimal_physical_regular_linearization p hp hnc
  apply hS.subset
  intro E hE
  by_contra hES
  exact hE (conditionR_measure_singleton_eq_zero (fockSpectralLaw p hp : Measure ℝ)
    D (fun z hz => hst z (ne_of_gt hz)) E (hR E hES) hHol)

end PolynomialWigner
