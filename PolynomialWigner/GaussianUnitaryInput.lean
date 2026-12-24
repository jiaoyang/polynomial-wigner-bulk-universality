import PolynomialWigner.GaussianOrthogonalInput
import PolynomialWigner.GaussianComplexMoments

/-! The actual Gaussian unitary ensemble, with independent upper-triangular Gaussian entries. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
set_option maxHeartbeats 1000000

abbrev GUESpace (k : ℕ) := GaussianEntryIndex k → ℝ×ℝ
def gueMeasure (k : ℕ) : Measure (GUESpace k) :=
  Measure.infinitePi (fun _ : GaussianEntryIndex k => gaussianPairMeasure)

instance gueMeasure_probability (k : ℕ) : IsProbabilityMeasure (gueMeasure k) :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.infinitePi (fun _ : GaussianEntryIndex k => gaussianPairMeasure)))

theorem gueMeasure_map_eval {k : ℕ} (a : GaussianEntryIndex k) :
    (gueMeasure k).map (fun ω => ω a) = gaussianPairMeasure := infinitePi_map_eval _ a

theorem gueMeasure_integral {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : GaussianEntryIndex k) (f : (ℝ×ℝ) → E) (hf : StronglyMeasurable f) :
    (∫ ω, f (ω a) ∂gueMeasure k) = ∫ z, f z ∂gaussianPairMeasure := by
  rw [← gueMeasure_map_eval a]
  exact (integral_map_of_stronglyMeasurable (measurable_pi_apply a) hf).symm

theorem gueMeasure_integrable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : GaussianEntryIndex k) (f : (ℝ×ℝ) → E) (hf : Integrable f gaussianPairMeasure) :
    Integrable (fun ω => f (ω a)) (gueMeasure k) := by
  have h := hf
  rw [← gueMeasure_map_eval a] at h
  exact h.comp_measurable (measurable_pi_apply a)

def gueEntrySample {N : ℕ} (i j : Fin N) (z : ℝ×ℝ) : ℂ :=
  if i=j then (z.1:ℂ) else if i<j then circularGaussian z else star (circularGaussian z)

theorem gueEntrySample_continuous {N : ℕ} (i j : Fin N) : Continuous (gueEntrySample i j) := by
  unfold gueEntrySample
  split_ifs
  · fun_prop
  · exact circularGaussian_continuous
  · exact circularGaussian_continuous.star

theorem gueEntrySample_swap {N : ℕ} (i j : Fin N) (z : ℝ×ℝ) :
    star (gueEntrySample j i z)=gueEntrySample i j z := by
  rcases lt_trichotomy i j with h|h|h
  · simp [gueEntrySample, ne_of_lt h, ne_of_gt h, h, not_lt_of_ge h.le]
  · subst j; simp [gueEntrySample]
  · simp [gueEntrySample, ne_of_lt h, ne_of_gt h, h, not_lt_of_ge h.le]

theorem gueEntrySample_centered {N : ℕ} (i j : Fin N) :
    (∫ z, gueEntrySample i j z ∂gaussianPairMeasure)=0 := by
  unfold gueEntrySample
  split_ifs
  · rw [integral_complex_ofReal, gaussianPair_integral_fst]; rfl
  · exact circularGaussian_centered
  · simp only [Complex.star_def]
    rw [integral_conj, circularGaussian_centered, map_zero]

theorem gueEntrySample_integrable_norm_pow {N : ℕ} (i j : Fin N) (q : ℕ) :
    Integrable (fun z => ‖gueEntrySample i j z‖^q) gaussianPairMeasure := by
  unfold gueEntrySample
  split_ifs
  · simpa using gaussianPair_integrable_fst q
  · exact circularGaussian_integrable_norm_pow q
  · simpa only [norm_star] using circularGaussian_integrable_norm_pow q

theorem gueEntrySample_variance {N : ℕ} (i j : Fin N) :
    (∫ z, ‖gueEntrySample i j z‖^2 ∂gaussianPairMeasure)=1 := by
  unfold gueEntrySample
  split_ifs
  · simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using gaussianPair_integral_fst_sq
  · exact circularGaussian_variance
  · simpa only [norm_star] using circularGaussian_variance

theorem gueEntrySample_second_moment {N : ℕ} (i j : Fin N) (h : i<j) :
    (∫ z, gueEntrySample i j z ^ 2 ∂gaussianPairMeasure)=0 := by
  simpa [gueEntrySample, ne_of_lt h, h] using circularGaussian_second_moment

def circularGaussianAbsMoment (q : ℕ) : ℝ := ∫ z, ‖circularGaussian z‖^q ∂gaussianPairMeasure

theorem circularGaussianAbsMoment_nonneg (q : ℕ) : 0≤circularGaussianAbsMoment q :=
  integral_nonneg (fun _ => by positivity)

theorem gueEntrySample_moment_bound {N : ℕ} (i j : Fin N) (q : ℕ) :
    (∫ z, ‖gueEntrySample i j z‖^q ∂gaussianPairMeasure) ≤
      standardGaussianAbsMoment q + circularGaussianAbsMoment q := by
  unfold gueEntrySample
  split_ifs
  · have he : (∫ z : ℝ×ℝ, ‖(z.1:ℂ)‖^q ∂gaussianPairMeasure)=
        standardGaussianAbsMoment q := by
      simpa [gaussianPairMeasure, standardGaussianAbsMoment] using
        integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
          (fun x : ℝ => |x|^q)
    rw [he]
    exact le_add_of_nonneg_right (circularGaussianAbsMoment_nonneg q)
  · exact le_add_of_nonneg_left (standardGaussianAbsMoment_nonneg q)
  · simp only [norm_star]
    exact le_add_of_nonneg_left (standardGaussianAbsMoment_nonneg q)

def gueMatrix (k N : ℕ) (r : Fin k) (ω : GUESpace k) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => (Real.sqrt N:ℂ)⁻¹ * gueEntrySample i j (ω (gaussianEntryIndex r i j))

theorem gueMatrix_measurable {k N : ℕ} (r : Fin k) (i j : Fin N) :
    Measurable (fun ω : GUESpace k => gueMatrix k N r ω i j) :=
  measurable_const.mul ((gueEntrySample_continuous i j).measurable.comp
    (measurable_pi_apply _))

theorem gueMatrix_hermitian {k N : ℕ} (r : Fin k) (ω : GUESpace k) :
    (gueMatrix k N r ω).conjTranspose=gueMatrix k N r ω := by
  ext i j
  change star ((Real.sqrt N:ℂ)⁻¹ * gueEntrySample j i (ω (gaussianEntryIndex r j i))) = _
  rw [star_mul, star_inv₀]
  rw [show star (Real.sqrt N:ℂ) = (Real.sqrt N:ℂ) by
    simp only [Complex.star_def, Complex.conj_ofReal]]
  rw [gaussianEntryIndex_swap r j i, gueEntrySample_swap]
  exact mul_comm _ _

theorem gueMatrix_independent (k N : ℕ) :
    iIndepFun (fun a : EntryIndex k N => fun ω =>
      gueMatrix k N a.1 ω a.2.1.1 a.2.1.2) (gueMeasure k) := by
  have hi := infinitePi_independent_coordinates (fun _ : GaussianEntryIndex k => gaussianPairMeasure)
  have hs := hi.precomp (g := fun a : EntryIndex k N => (⟨N,a⟩ : GaussianEntryIndex k))
    (by intro a b h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have h := hs.comp
    (fun a : EntryIndex k N => fun z : ℝ×ℝ =>
      (Real.sqrt N:ℂ)⁻¹ * gueEntrySample a.2.1.1 a.2.1.2 z)
    (by intro a; exact measurable_const.mul (gueEntrySample_continuous _ _).measurable)
  simpa only [Function.comp_def, gueMatrix, gaussianEntryIndex_upper] using h

theorem gueMatrix_norm {k N : ℕ} (r : Fin k) (ω : GUESpace k) (i j : Fin N) :
    ‖gueMatrix k N r ω i j‖ = (Real.sqrt N)⁻¹ *
      ‖gueEntrySample i j (ω (gaussianEntryIndex r i j))‖ := by
  simp [gueMatrix, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

theorem gueMatrix_centered {k N : ℕ} (r : Fin k) (i j : Fin N) :
    (∫ ω, gueMatrix k N r ω i j ∂gueMeasure k)=0 := by
  simp only [gueMatrix]
  rw [integral_const_mul,
    gueMeasure_integral _ _ (gueEntrySample_continuous i j).stronglyMeasurable,
    gueEntrySample_centered, mul_zero]

theorem gueMatrix_moment_integrable {k N : ℕ} (r : Fin k) (i j : Fin N) (q : ℕ) :
    Integrable (fun ω => ‖gueMatrix k N r ω i j‖^q) (gueMeasure k) := by
  simp_rw [gueMatrix_norm, mul_pow]
  exact (gueMeasure_integrable _ _ (gueEntrySample_integrable_norm_pow i j q)).const_mul _

theorem gueMatrix_variance {k N : ℕ} (r : Fin k) (i j : Fin N) :
    (∫ ω, ‖gueMatrix k N r ω i j‖^2 ∂gueMeasure k)=(N:ℝ)⁻¹ := by
  simp_rw [gueMatrix_norm, mul_pow]
  rw [integral_const_mul, gueMeasure_integral _ _
    ((gueEntrySample_continuous i j).norm.pow 2).stronglyMeasurable, gueEntrySample_variance]
  simp [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

theorem gueMatrix_second_moment {k N : ℕ} (r : Fin k) (i j : Fin N) (h : i<j) :
    (∫ ω, gueMatrix k N r ω i j ^ 2 ∂gueMeasure k)=0 := by
  simp_rw [gueMatrix, mul_pow]
  rw [integral_const_mul, gueMeasure_integral _ _
    ((gueEntrySample_continuous i j).pow 2).stronglyMeasurable,
    gueEntrySample_second_moment i j h, mul_zero]

theorem gueMatrix_scaled_moment_bound {k N : ℕ} (hN : 0<N) (r : Fin k)
    (i j : Fin N) (q : ℕ) :
    (∫ ω, (Real.sqrt N * ‖gueMatrix k N r ω i j‖)^q ∂gueMeasure k) ≤
      standardGaussianAbsMoment q + circularGaussianAbsMoment q := by
  have hsqrt : Real.sqrt (N:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hN))
  have he (ω : GUESpace k) : Real.sqrt N * ‖gueMatrix k N r ω i j‖ =
      ‖gueEntrySample i j (ω (gaussianEntryIndex r i j))‖ := by
    rw [gueMatrix_norm, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
  simp_rw [he]
  rw [gueMeasure_integral _ _ ((gueEntrySample_continuous i j).norm.pow q).stronglyMeasurable]
  exact gueEntrySample_moment_bound i j q

def gaussianUnitaryInput (k : ℕ) : WignerInput k .two (GUESpace k) (gueMeasure k) where
  X := gueMatrix k
  measurable_entry := fun _ => gueMatrix_measurable
  hermitian := fun _ => gueMatrix_hermitian
  independent_entries := gueMatrix_independent k
  centered := fun _ => gueMatrix_centered
  variance := fun _ _ r i j _ => gueMatrix_variance r i j
  real_entries := by intro h; cases h
  complex_second_moment := fun _ _ => gueMatrix_second_moment
  diagonal_bound := ⟨1, by norm_num, fun _ _ r i => by
    rw [gueMatrix_variance]; simp⟩
  moment_integrable := fun _ => gueMatrix_moment_integrable
  uniform_moments := fun q =>
    ⟨standardGaussianAbsMoment q + circularGaussianAbsMoment q,
      fun _ hN r i j => gueMatrix_scaled_moment_bound hN r i j q⟩

end PolynomialWigner
