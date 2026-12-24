import PolynomialWigner.FiniteMeasurePoissonSquare
import PolynomialWigner.WeightedPoissonCounting
import PolynomialWigner.DiagonalCountingMeasure

/-! The integrated Poisson square recovers squared atom multiplicities of an
actual anchored counting state. No simplicity hypothesis is used. -/
noncomputable section
open scoped Topology CompactlySupported ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
set_option maxHeartbeats 1000000

theorem integrated_poisson_square_eq_weighted (s : AnchoredCountingState)
    (hzero : anchoredLinearCoefficient s=0) (f : ℝ →C_c ℝ)
    {c : ℝ} (hc : 0<c) :
    c⁻¹*(∫x,f x*(anchoredNevanlinna s ((x:ℂ)+(c⁻¹:ℝ)*Complex.I)).im^2) =
      Real.pi^2*(c⁻¹*(∫x,f x*(∫a,weightedPoissonKernel c x a ∂weightedCountingStateMeasure s)^2)) := by
  simp_rw [anchoredNevanlinna_im_eq_weightedPoisson s hzero hc]
  simp_rw [mul_pow,show ∀x:ℝ,f x*(Real.pi^2*(∫a,weightedPoissonKernel c x a
      ∂weightedCountingStateMeasure s)^2)=Real.pi^2*(f x*(∫a,weightedPoissonKernel c x a
      ∂weightedCountingStateMeasure s)^2) by intro x; ring]
  rw [integral_const_mul]
  ring

/-- Along the canonical atom-recovery heights, the integrated square recovers
π/2 times the actual multiplicity-square measure. -/
theorem tendsto_integrated_poisson_square_recovery (s : AnchoredCountingState)
    (hzero : anchoredLinearCoefficient s=0) (f : ℝ →C_c ℝ) :
    Tendsto (fun n:ℕ=>atomRecoveryHeight n*(∫x,
      f x*(anchoredNevanlinna s ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I)).im^2))
      atTop (𝓝 ((Real.pi/2)*(∫x,f x*(s.val.1.measure {x}).toReal ∂s.val.1.measure))) := by
  have h := (tendsto_weightedPoissonPair_measure (weightedCountingStateMeasure s) f).const_mul (Real.pi^2)
  rw [weightedCountingStateMeasure_diagonal s f] at h
  convert h using 1
  · ext n
    simpa only [atomRecoveryHeight,one_div] using integrated_poisson_square_eq_weighted s hzero f
      (show 0<(n:ℝ)+1 by positivity)
  · congr 1
    field_simp
    <;> ring

/-- The same limit displayed as a finite sum over the atoms meeting the test
support, with their genuine integer multiplicities. -/
theorem tendsto_integrated_poisson_square_atoms (s : AnchoredCountingState)
    (hzero : anchoredLinearCoefficient s=0) (f : ℝ →C_c ℝ) :
    Tendsto (fun n:ℕ=>atomRecoveryHeight n*(∫x,
      f x*(anchoredNevanlinna s ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I)).im^2))
      atTop (𝓝 ((Real.pi/2)*∑x∈(s.val.1.finite_atoms_inter_compact f.hasCompactSupport).toFinset,
        (s.val.1.atomMultiplicity x:ℝ)^2*f x)) := by
  simpa only [s.val.1.integral_multiplicity_eq_sum_sq f] using
    tendsto_integrated_poisson_square_recovery s hzero f

theorem exists_integrated_poisson_square_anchor_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀s:AnchoredCountingState,anchoredLinearCoefficient s=0 → ∀n:ℕ,
      ‖atomRecoveryHeight n*(∫x,f x*(anchoredNevanlinna s
        ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I)).im^2)‖≤C*‖s.val.2‖^2 := by
  obtain ⟨C,hC,hb⟩ := exists_weightedPoissonSquare_bound f
  refine ⟨Real.pi^2*C,mul_nonneg (sq_nonneg _) hC,?_⟩
  intro s hs n
  have hm : (weightedCountingStateMeasure s Set.univ).toReal≤‖s.val.2‖ := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (weightedCountingStateMeasure_univ_le s)).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))
  have hn : 1≤(n:ℝ)+1 := by linarith [(show (0:ℝ)≤(n:ℝ) by positivity)]
  simp only [atomRecoveryHeight,one_div]
  rw [integrated_poisson_square_eq_weighted s hs f (by positivity : 0<(n:ℝ)+1),norm_mul,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ Real.pi^2*(C*(weightedCountingStateMeasure s Set.univ).toReal^2) :=
      mul_le_mul_of_nonneg_left (hb _ _ hn) (sq_nonneg _)
    _ ≤ (Real.pi^2*C)*‖s.val.2‖^2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hm 2)
        (mul_nonneg (sq_nonneg _) hC)

end PolynomialWigner
