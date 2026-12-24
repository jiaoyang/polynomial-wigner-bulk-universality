import PolynomialWigner.GaussianCoordinates
import PolynomialWigner.Model

/-! The actual Gaussian orthogonal ensemble is a Wigner input, simultaneously at all sizes. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner

abbrev GaussianEntryIndex (k : ℕ) := (N : ℕ) × EntryIndex k N
abbrev GOESpace (k : ℕ) := GaussianSpace (GaussianEntryIndex k)
abbrev goeMeasure (k : ℕ) := gaussianProduct (GaussianEntryIndex k)

def gaussianEntryIndex {k N : ℕ} (r : Fin k) (i j : Fin N) : GaussianEntryIndex k :=
  ⟨N, r, ⟨(min i j, max i j), min_le_max⟩⟩

theorem gaussianEntryIndex_swap {k N : ℕ} (r : Fin k) (i j : Fin N) :
    gaussianEntryIndex r i j = gaussianEntryIndex r j i := by
  simp [gaussianEntryIndex, min_comm, max_comm]

theorem gaussianEntryIndex_upper {k N : ℕ} (a : EntryIndex k N) :
    gaussianEntryIndex a.1 a.2.1.1 a.2.1.2 = ⟨N,a⟩ := by
  simp [gaussianEntryIndex, min_eq_left a.2.2, max_eq_right a.2.2]

def goeDiagonalFactor {N : ℕ} (i j : Fin N) : ℝ := if i=j then Real.sqrt 2 else 1

theorem goeDiagonalFactor_nonneg {N : ℕ} (i j : Fin N) :
    0 ≤ goeDiagonalFactor i j := by unfold goeDiagonalFactor; split_ifs <;> positivity

theorem goeDiagonalFactor_le_two {N : ℕ} (i j : Fin N) :
    goeDiagonalFactor i j ≤ 2 := by
  unfold goeDiagonalFactor
  split_ifs
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2), Real.sqrt_nonneg (2:ℝ)]
  · norm_num

def goeEntryScale {N : ℕ} (i j : Fin N) : ℝ := goeDiagonalFactor i j / Real.sqrt N

theorem goeEntryScale_nonneg {N : ℕ} (i j : Fin N) : 0 ≤ goeEntryScale i j :=
  div_nonneg (goeDiagonalFactor_nonneg i j) (Real.sqrt_nonneg _)

def goeMatrix (k N : ℕ) (r : Fin k) (ω : GOESpace k) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ((goeEntryScale i j * ω (gaussianEntryIndex r i j) : ℝ) : ℂ)

theorem goeMatrix_norm {k N : ℕ} (r : Fin k) (ω : GOESpace k) (i j : Fin N) :
    ‖goeMatrix k N r ω i j‖ = goeEntryScale i j * |ω (gaussianEntryIndex r i j)| := by
  simp [goeMatrix, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (goeEntryScale_nonneg i j)]

theorem goeMatrix_measurable {k N : ℕ} (r : Fin k) (i j : Fin N) :
    Measurable (fun ω : GOESpace k => goeMatrix k N r ω i j) := by
  unfold goeMatrix
  fun_prop

theorem goeMatrix_hermitian {k N : ℕ} (r : Fin k) (ω : GOESpace k) :
    (goeMatrix k N r ω).conjTranspose = goeMatrix k N r ω := by
  ext i j
  change star ((goeEntryScale j i * ω (gaussianEntryIndex r j i) : ℝ) : ℂ) =
    ((goeEntryScale i j * ω (gaussianEntryIndex r i j) : ℝ) : ℂ)
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [gaussianEntryIndex_swap r j i]
  congr 2
  simp [goeEntryScale, goeDiagonalFactor, eq_comm]

theorem goeMatrix_independent (k N : ℕ) :
    iIndepFun (fun a : EntryIndex k N => fun ω =>
      goeMatrix k N a.1 ω a.2.1.1 a.2.1.2) (goeMeasure k) := by
  have hi := gaussianProduct_independent (ι := GaussianEntryIndex k)
  have hs := hi.precomp (g := fun a : EntryIndex k N => (⟨N,a⟩ : GaussianEntryIndex k))
    (by intro a b h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have h := hs.comp
    (fun a : EntryIndex k N => fun x : ℝ => ((goeEntryScale a.2.1.1 a.2.1.2*x:ℝ):ℂ))
    (by intro a; fun_prop)
  simpa only [Function.comp_def, goeMatrix, gaussianEntryIndex_upper] using h

theorem goeMatrix_centered {k N : ℕ} (r : Fin k) (i j : Fin N) :
    (∫ ω, goeMatrix k N r ω i j ∂goeMeasure k) = 0 := by
  simp only [goeMatrix, integral_complex_ofReal, integral_const_mul,
    gaussianProduct_centered, mul_zero, Complex.ofReal_zero]

theorem goeMatrix_moment_integrable {k N : ℕ} (r : Fin k) (i j : Fin N) (q : ℕ) :
    Integrable (fun ω => ‖goeMatrix k N r ω i j‖^q) (goeMeasure k) := by
  simp_rw [goeMatrix_norm, mul_pow]
  exact (gaussianProduct_integrable_abs_pow (gaussianEntryIndex r i j) q).const_mul _

theorem goeMatrix_second_moment {k N : ℕ} (r : Fin k) (i j : Fin N) :
    (∫ ω, ‖goeMatrix k N r ω i j‖^2 ∂goeMeasure k) = (goeEntryScale i j)^2 := by
  simp_rw [goeMatrix_norm, mul_pow]
  rw [integral_const_mul, gaussianProduct_abs_second_moment, mul_one]

theorem goeMatrix_variance {k N : ℕ} (r : Fin k) (i j : Fin N) (hij : i<j) :
    (∫ ω, ‖goeMatrix k N r ω i j‖^2 ∂goeMeasure k) = (N:ℝ)⁻¹ := by
  rw [goeMatrix_second_moment]
  simp [goeEntryScale, goeDiagonalFactor, ne_of_lt hij, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg N)]

theorem goeMatrix_diagonal_second_moment {k N : ℕ} (r : Fin k) (i : Fin N) :
    (∫ ω, ‖goeMatrix k N r ω i i‖^2 ∂goeMeasure k) = 2/(N:ℝ) := by
  rw [goeMatrix_second_moment]
  simp [goeEntryScale, goeDiagonalFactor, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem goeMatrix_scaled_moment {k N : ℕ} (hN : 0<N) (r : Fin k)
    (i j : Fin N) (q : ℕ) :
    (∫ ω, (Real.sqrt N * ‖goeMatrix k N r ω i j‖)^q ∂goeMeasure k) =
      (goeDiagonalFactor i j)^q * standardGaussianAbsMoment q := by
  have hsqrt : Real.sqrt (N:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hN))
  have he (ω : GOESpace k) : Real.sqrt N * ‖goeMatrix k N r ω i j‖ =
      goeDiagonalFactor i j * |ω (gaussianEntryIndex r i j)| := by
    rw [goeMatrix_norm, goeEntryScale]
    field_simp
  simp_rw [he, mul_pow]
  rw [integral_const_mul, gaussianProduct_abs_moment]

def gaussianOrthogonalInput (k : ℕ) : WignerInput k .one (GOESpace k) (goeMeasure k) where
  X := goeMatrix k
  measurable_entry := fun _ => goeMatrix_measurable
  hermitian := fun _ => goeMatrix_hermitian
  independent_entries := goeMatrix_independent k
  centered := fun _ => goeMatrix_centered
  variance := fun _ _ => goeMatrix_variance
  real_entries := by intros; simp [goeMatrix]
  complex_second_moment := by intro h; cases h
  diagonal_bound := ⟨2, by norm_num, fun _ _ r i => (goeMatrix_diagonal_second_moment r i).le⟩
  moment_integrable := fun _ => goeMatrix_moment_integrable
  uniform_moments := by
    intro q
    refine ⟨2^q * standardGaussianAbsMoment q, ?_⟩
    intro N hN r i j
    rw [goeMatrix_scaled_moment hN r i j q]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (goeDiagonalFactor_nonneg i j) (goeDiagonalFactor_le_two i j) q)
      (standardGaussianAbsMoment_nonneg q)

end PolynomialWigner
