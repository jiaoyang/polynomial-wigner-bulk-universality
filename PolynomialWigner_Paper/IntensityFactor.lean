import PolynomialWigner_Paper.PoissonMean

noncomputable section
open scoped Topology ENNReal CompactlySupported BoundedContinuousFunction
open MeasureTheory Filter BourgadeHuang BourgadeHuang.RationalBulk
namespace PolynomialWigner.Paper45.Intensity
set_option maxHeartbeats 1600000
variable (q : ℚ) (hq : 0 < q)

def F (y : ℝ) (s : AnchoredCountingState) := (anchoredNevanlinna s (iy y)).im

theorem F_eq {y : ℝ} (hy : 0 < y) (s : AnchoredCountingState) :
    F y s = y * anchoredLinearCoefficient s + P y s := by
  have hz : (iy y).im ≠ 0 := by simpa [iy] using hy.ne'
  unfold F P ker
  rw [anchoredNevanlinna_im_eq s hz,show (iy y).im = y by simp [iy]]

theorem linearIntegrable : Integrable anchoredLinearCoefficient (anchored q hq) := by
  have hi : Integrable (F 1) (anchored q hq) := by
    unfold F
    simp only [iy,Complex.ofReal_one,one_mul,anchoredNevanlinna_I]
    apply (anchorMoment q hq).mono'
      (Complex.continuous_im.measurable.comp (measurable_snd.comp measurable_subtype_coe)).aestronglyMeasurable
    filter_upwards [] with s
    simpa only [Real.norm_eq_abs,pow_one] using Complex.abs_im_le_norm s.val.2
  apply (hi.sub (poissonMean q hq zero_lt_one).1).congr
  filter_upwards [] with s
  simp [F_eq zero_lt_one]

theorem affineBound {y : ℝ} (hy : 0 < y) :
    |y*(y*(∫ s, anchoredLinearCoefficient s ∂anchored q hq) + (factor q hq:ℝ)*Real.pi - 1)| ≤
      1 + 32 * RationalBulk.localLawConstant (q:ℝ) * Real.exp 1 := by
  obtain ⟨a,ha,he⟩ := sineBetaAnchoredLaw_exponentialSquare q hq
  have hz : (iy y).im = y := by simp [iy]
  obtain ⟨hi,hb⟩ := RationalBulk.bulk_centered_factorial_moments (anchored q hq) (q:ℝ)
    (sineBetaAnchoredLaw_exactHierarchy q hq) ha he (w:=iy y) (by rwa [hz]) 1
  simp only [hz,mul_one,pow_one,Nat.factorial_one,Nat.cast_one] at hi hb
  obtain ⟨hj,hp⟩ := poissonMean q hq hy
  have hl := (linearIntegrable q hq).const_mul y
  have hf : Integrable (F y) (anchored q hq) :=
    (hl.add hj).congr (ae_of_all _ fun s => (F_eq hy s).symm)
  have hmean : ∫ s, F y s ∂anchored q hq =
      y*(∫ s, anchoredLinearCoefficient s ∂anchored q hq) + (factor q hq:ℝ)*Real.pi := by
    simp_rw [F_eq hy]
    rw [integral_add hl hj,integral_const_mul,hp]
  have hu := (hf.sub (integrable_const (1:ℝ))).const_mul y
  have hi' := (integrable_const (1:ℝ) (μ:=anchored q hq)).add hi
  have hle := (norm_integral_le_integral_norm (μ:=anchored q hq)
      (f:=fun s => y*(F y s-1))).trans (integral_mono hu.norm hi' (by
    intro s
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hy]
    have h : |F y s - 1| ≤ ‖anchoredNevanlinna s (iy y) - Complex.I‖ := by
      simpa only [Complex.sub_im,Complex.I_im,F] using
        Complex.abs_im_le_norm (anchoredNevanlinna s (iy y) - Complex.I)
    apply (mul_le_mul_of_nonneg_left h hy.le).trans
    nlinarith [sq_nonneg (y*‖anchoredNevanlinna s (iy y)-Complex.I‖-1)]))
  simp only [Pi.add_apply,Real.norm_eq_abs,integral_const_mul,
    integral_sub hf (integrable_const _),hmean,integral_add (integrable_const _) hi,
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hle
  exact hle.trans (add_le_add_left hb _)

theorem identify {A B C : ℝ} (h : ∀ y : ℝ, 0 < y → |y*(y*A + B - 1)| ≤ C) : B=1 := by
  have hc := (abs_nonneg _).trans (h 1 zero_lt_one)
  by_contra hne
  let y := (3*C+1)/|B-1|
  have ht := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hy : 0 < y := by unfold y; positivity
  have h1 := abs_le.mp (h y hy)
  have h2 := abs_le.mp (h (2*y) (by positivity))
  have h3 : |y*(B-1)| ≤ 3*C := by
    rw [abs_le]
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,hc]
  rw [abs_mul,abs_of_pos hy,show y*|B-1| = 3*C+1 from div_mul_cancel₀ _ ht.ne'] at h3
  linarith

theorem factorValue : (factor q hq:ℝ)*Real.pi = 1 :=
  identify (fun _ hy => affineBound q hq hy)

#print axioms factorValue
end PolynomialWigner.Paper45.Intensity
