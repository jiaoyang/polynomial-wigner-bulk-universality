import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Analytic.Constructions

/-!
# Off-real resolvents of actual bounded selfadjoint operators

These results apply to the concrete Fock-space evaluation of a selfadjoint
polynomial. Invertibility and holomorphy are proved, rather than supplied as
properties of an abstract Dyson solution.
-/
noncomputable section
open scoped Topology ComplexConjugate InnerProductSpace
open Filter
namespace PolynomialWigner

section CStar
variable {A : Type*} [CStarAlgebra A] [StarModule ℂ A]

theorem ring_inverse_neg (a : A) : Ring.inverse (-a) = -Ring.inverse a := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [Ring.inverse_unit]
    exact Ring.inverse_unit (-u)
  · have hn : ¬IsUnit (-a) := fun h => ha (by simpa only [neg_neg] using h.neg)
    rw [Ring.inverse_non_unit _ hn, Ring.inverse_non_unit _ ha, neg_zero]

/-- A selfadjoint element has an inverse at every nonreal spectral parameter. -/
theorem selfAdjoint_isUnit_sub_smul_one (a : A) (ha : IsSelfAdjoint a)
    (z : ℂ) (hz : z.im ≠ 0) : IsUnit (a - z • 1) := by
  have hspec : z ∉ spectrum ℂ a := fun h => hz (ha.im_eq_zero_of_mem_spectrum h)
  have hu : IsUnit (z • (1 : A) - a) := by
    simpa only [spectrum.not_mem_iff, spectrum.mem_resolventSet_iff,
      Algebra.algebraMap_eq_smul_one] using hspec
  simpa only [neg_sub] using hu.neg

/-- Both inverse identities for the physical resolvent follow from spectral
reality. -/
theorem selfAdjoint_resolvent_inverse (a : A) (ha : IsSelfAdjoint a)
    (z : ℂ) (hz : z.im ≠ 0) :
    (a - z • 1) * Ring.inverse (a - z • 1) = 1 ∧
      Ring.inverse (a - z • 1) * (a - z • 1) = 1 := by
  have hu := selfAdjoint_isUnit_sub_smul_one a ha z hz
  exact ⟨Ring.mul_inverse_cancel _ hu, Ring.inverse_mul_cancel _ hu⟩

/-- Schwarz reflection follows from adjoint compatibility of inversion. -/
theorem selfAdjoint_resolvent_reflection (a : A) (ha : IsSelfAdjoint a) (z : ℂ) :
    Ring.inverse (a - conj z • 1) = star (Ring.inverse (a - z • 1)) := by
  rw [← Ring.inverse_star, star_sub, star_smul, star_one, ha]
  rfl

/-- The physical resolvent is analytic throughout both open half planes. -/
theorem analyticAt_selfAdjoint_resolvent (a : A) (ha : IsSelfAdjoint a)
    (z : ℂ) (hz : z.im ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ => Ring.inverse (a - w • 1)) z := by
  have hu := selfAdjoint_isUnit_sub_smul_one a ha z hz
  have hi : AnalyticAt ℂ Ring.inverse (a - z • 1) := by
    simpa only [hu.unit_spec] using analyticAt_inverse (𝕜 := ℂ) hu.unit
  have hf : AnalyticAt ℂ (fun w : ℂ => a - w • 1) z :=
    analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  exact hi.comp (f := fun w : ℂ => a - w • 1) hf

/-- The actual resolvent decays at infinity, along arbitrary complex directions. -/
theorem selfAdjoint_resolvent_tendsto_zero (a : A) :
    Tendsto (fun z : ℂ => Ring.inverse (a - z • 1)) (cocompact ℂ) (𝓝 0) := by
  have heq : (fun z : ℂ => Ring.inverse (a - z • 1)) =
      fun z => - resolvent a z := by
    funext z
    rw [resolvent, Algebra.algebraMap_eq_smul_one, ← ring_inverse_neg, neg_sub]
  rw [heq]
  simpa only [neg_zero, Metric.cobounded_eq_cocompact] using
    (spectrum.resolvent_tendsto_cobounded (𝕜 := ℂ) a).neg

end CStar

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The imaginary quadratic form of the shifted selfadjoint operator. -/
theorem selfAdjoint_shift_inner_im (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (x : H) :
    (⟪(A - z • 1) x, x⟫_ℂ).im = z.im * ‖x‖ ^ 2 := by
  have hr : (⟪A x, x⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.mp (hA.isSymmetric.conj_inner_sym x x)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_sub_left, inner_smul_left,
    inner_self_eq_norm_sq_to_K, Complex.sub_im, hr]
  simp [Complex.mul_im, Complex.conj_im, ← Complex.ofReal_pow]

/-- Coercivity at a nonreal parameter gives the sharp scalar imaginary-part
denominator, independently of the Hilbert-space dimension. -/
theorem selfAdjoint_shift_norm_lower (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (x : H) : |z.im| * ‖x‖ ≤ ‖(A - z • 1) x‖ := by
  have hh := (Complex.abs_im_le_norm (⟪(A - z • 1) x, x⟫_ℂ)).trans
    (norm_inner_le_norm ((A - z • 1) x) x)
  rw [selfAdjoint_shift_inner_im A hA z x, abs_mul,
    abs_of_nonneg (sq_nonneg ‖x‖)] at hh
  by_cases hx : x = 0
  · simp [hx]
  · have hn := norm_pos_iff.mpr hx
    nlinarith

/-- The physical operator resolvent satisfies the sharp bound `1/|Im z|`. -/
theorem norm_selfAdjoint_resolvent_le (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) :
    ‖Ring.inverse (A - z • 1)‖ ≤ |z.im|⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (abs_nonneg _))
  intro x
  have hx := congrArg (fun T : H →L[ℂ] H => T x)
    (selfAdjoint_resolvent_inverse A hA z hz).1
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at hx
  have hh := selfAdjoint_shift_norm_lower A hA z (Ring.inverse (A - z • 1) x)
  rw [hx] at hh
  have hb : ‖Ring.inverse (A - z • 1) x‖ ≤ ‖x‖ / |z.im| :=
    (le_div_iff₀ (abs_pos.mpr hz)).mpr (by simpa only [mul_comm] using hh)
  simpa only [div_eq_mul_inv, mul_comm] using hb

/-- The imaginary part of the physical resolvent is positive in the upper
half plane, as an exact quadratic-form identity. -/
theorem selfAdjoint_resolvent_inner_im (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) (x : H) :
    (⟪x, Ring.inverse (A - z • 1) x⟫_ℂ).im =
      z.im * ‖Ring.inverse (A - z • 1) x‖ ^ 2 := by
  have hx := congrArg (fun T : H →L[ℂ] H => T x)
    (selfAdjoint_resolvent_inverse A hA z hz).1
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at hx
  have hh := selfAdjoint_shift_inner_im A hA z (Ring.inverse (A - z • 1) x)
  rwa [hx] at hh

theorem selfAdjoint_resolvent_inner_im_nonneg (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : 0 < z.im) (x : H) :
    0 ≤ (⟪x, Ring.inverse (A - z • 1) x⟫_ℂ).im := by
  rw [selfAdjoint_resolvent_inner_im A hA z (ne_of_gt hz)]
  exact mul_nonneg hz.le (sq_nonneg _)

theorem selfAdjoint_resolvent_inner_im_pos (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : 0 < z.im) (x : H) (hx : x ≠ 0) :
    0 < (⟪x, Ring.inverse (A - z • 1) x⟫_ℂ).im := by
  have hinv := congrArg (fun T : H →L[ℂ] H => T x)
    (selfAdjoint_resolvent_inverse A hA z (ne_of_gt hz)).1
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at hinv
  have hnonzero : Ring.inverse (A - z • 1) x ≠ 0 := by
    intro h
    rw [h, map_zero] at hinv
    exact hx hinv.symm
  rw [selfAdjoint_resolvent_inner_im A hA z (ne_of_gt hz)]
  exact mul_pos hz (sq_pos_of_pos (norm_pos_iff.mpr hnonzero))

end Hilbert
end PolynomialWigner
