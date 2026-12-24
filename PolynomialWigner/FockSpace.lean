import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The concrete full Fock Hilbert space over a finite alphabet.  Creation is
constructed by extending its action on the orthonormal word vectors; annihilation
is its Hilbert-space adjoint.  No free-probability identities are assumed. -/
noncomputable section
open scoped ComplexConjugate InnerProduct InnerProductSpace BigOperators ENNReal
set_option maxHeartbeats 800000
namespace PolynomialWigner
namespace Fock

abbrev Space (k : ℕ) := ℓ²(List (Fin k), ℂ)
abbrev Operator (k : ℕ) := Space k →L[ℂ] Space k

variable {k : ℕ}

/-- The one-dimensional isometric embedding belonging to a word. -/
def wordEmbedding (w : List (Fin k)) : ℂ →ₗᵢ[ℂ] Space k where
  toLinearMap := lp.lsingle (𝕜 := ℂ) (E := fun _ : List (Fin k) => ℂ) 2 w
  norm_map' a := by
    change ‖lp.single (E := fun _ : List (Fin k) => ℂ) 2 w a‖ = ‖a‖
    exact lp.norm_single (p := 2) (E := fun _ : List (Fin k) => ℂ) (by norm_num) w a

@[simp] theorem wordEmbedding_apply (w : List (Fin k)) (a : ℂ) :
    wordEmbedding w a = lp.single 2 w a := rfl

/-- The vacuum vector is the empty word. -/
def vacuum (k : ℕ) : Space k := lp.single 2 [] 1

@[simp] theorem norm_vacuum : ‖vacuum k‖ = 1 := by
  simp [vacuum, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

/-- Prefixing distinct words gives orthogonal one-dimensional subspaces. -/
theorem prefix_orthogonal (r : Fin k) :
    OrthogonalFamily ℂ (fun _ : List (Fin k) => ℂ)
      (fun w => wordEmbedding (r :: w)) := by
  intro w v hwv a b
  rw [wordEmbedding_apply, wordEmbedding_apply, lp.inner_single_left]
  simp [lp.single_apply, List.cons.injEq, hwv, Ne.symm hwv]

/-- Left creation, as an isometric embedding of the complete Hilbert space. -/
def creationIsometry (r : Fin k) : Space k →ₗᵢ[ℂ] Space k :=
  (prefix_orthogonal r).linearIsometry

/-- The bounded left creation operator. -/
def creation (r : Fin k) : Operator k := (creationIsometry r).toContinuousLinearMap

@[simp] theorem creation_single (r : Fin k) (w : List (Fin k)) (a : ℂ) :
    creation r (lp.single 2 w a) = lp.single 2 (r :: w) a := by
  exact (prefix_orthogonal r).linearIsometry_apply_single a

@[simp] theorem norm_creation_apply (r : Fin k) (f : Space k) :
    ‖creation r f‖ = ‖f‖ := (creationIsometry r).norm_map f

/-- Left annihilation is the actual adjoint of left creation. -/
def annihilation (r : Fin k) : Operator k := (creation r)†

/-- Annihilation removes the indicated first letter of a word. -/
@[simp] theorem annihilation_apply (r : Fin k) (f : Space k) (w : List (Fin k)) :
    annihilation r f w = f (r :: w) := by
  have h := (creation r).adjoint_inner_right (lp.single 2 w 1) f
  simpa [annihilation, creation_single, lp.inner_single_left] using h

@[simp] theorem annihilation_single_nil (r : Fin k) (a : ℂ) :
    annihilation r (lp.single 2 [] a) = 0 := by
  ext w
  simp [lp.single_apply]

@[simp] theorem annihilation_vacuum (r : Fin k) : annihilation r (vacuum k) = 0 :=
  annihilation_single_nil r 1

@[simp] theorem annihilation_single_cons (r s : Fin k) (w : List (Fin k)) (a : ℂ) :
    annihilation r (lp.single 2 (s :: w) a) =
      if r = s then lp.single 2 w a else 0 := by
  ext v
  by_cases hrs : r = s
  · subst s
    by_cases hwv : w = v
    · subst v; simp
    · simp [lp.single_apply, Pi.single_apply, hwv, Ne.symm hwv]
  · simp [lp.single_apply, List.cons.injEq, hrs, Ne.symm hrs]

/-- The canonical creation-annihilation relations hold as operator equalities. -/
theorem annihilation_mul_creation (r s : Fin k) :
    annihilation r * creation s = if r = s then 1 else 0 := by
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro w
  apply ContinuousLinearMap.ext
  intro a
  by_cases hrs : r = s <;> simp [ContinuousLinearMap.mul_apply, hrs]

/-- The bounded selfadjoint Fock generator of the semicircular family. -/
def semicircular (r : Fin k) : Operator k := creation r + annihilation r

@[simp] theorem star_creation (r : Fin k) : star (creation r) = annihilation r := rfl
@[simp] theorem star_annihilation (r : Fin k) : star (annihilation r) = creation r :=
  (creation r).adjoint_adjoint

theorem semicircular_selfAdjoint (r : Fin k) : IsSelfAdjoint (semicircular r) := by
  change star (creation r + annihilation r) = creation r + annihilation r
  simp [add_comm]

theorem norm_creation_le_one (r : Fin k) : ‖creation r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simp

theorem norm_semicircular_le_two (r : Fin k) : ‖semicircular r‖ ≤ 2 := by
  calc
    ‖semicircular r‖ ≤ ‖creation r‖ + ‖annihilation r‖ := norm_add_le _ _
    _ = ‖creation r‖ + ‖creation r‖ := by rw [annihilation, LinearIsometryEquiv.norm_map]
    _ ≤ 2 := by linarith [norm_creation_le_one r]

/-- A continuous coordinate functional on the full Fock space. -/
def coefficient (w : List (Fin k)) : Space k →L[ℂ] ℂ :=
  innerSL ℂ (lp.single 2 w 1)

@[simp] theorem coefficient_apply (w : List (Fin k)) (f : Space k) :
    coefficient w f = f w := by
  simp [coefficient, lp.inner_single_left]

@[simp] theorem creation_apply_nil (r : Fin k) (f : Space k) :
    creation r f [] = 0 := by
  have h : (coefficient []).comp (creation r) = 0 := by
    apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    intro w
    apply ContinuousLinearMap.ext
    intro a
    simp
  simpa using congrArg (fun T : Space k →L[ℂ] ℂ => T f) h

@[simp] theorem creation_apply_cons (r s : Fin k) (f : Space k) (w : List (Fin k)) :
    creation r f (s :: w) = if r = s then f w else 0 := by
  have h : (coefficient (s :: w)).comp (creation r) =
      if r = s then coefficient w else 0 := by
    apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    intro v
    apply ContinuousLinearMap.ext
    intro a
    by_cases hrs : r = s
    · subst s
      by_cases hvw : v = w
      · subst v; simp
      · simp [hvw, Ne.symm hvw, lp.single_apply, Pi.single_apply]
    · simp [hrs, Ne.symm hrs, lp.single_apply, Pi.single_apply]
  by_cases hrs : r = s <;>
    simpa [hrs] using congrArg (fun T : Space k →L[ℂ] ℂ => T f) h

/-- Vacuum expectation, as a bounded complex-linear functional on operators. -/
def expectation : Operator k →L[ℂ] ℂ :=
  (coefficient []).comp (ContinuousLinearMap.apply ℂ (Space k) (vacuum k))

@[simp] theorem expectation_apply (A : Operator k) : expectation A = (A (vacuum k)) [] := by simp [expectation]

theorem expectation_eq_inner (A : Operator k) :
    expectation A = ⟪vacuum k, A (vacuum k)⟫_ℂ := rfl

@[simp] theorem expectation_one : expectation (1 : Operator k) = 1 := by
  simp [vacuum]

@[simp] theorem expectation_star (A : Operator k) :
    expectation (star A) = star (expectation A) := by
  rw [expectation_eq_inner, expectation_eq_inner, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

/-- Positivity is proved directly from the Hilbert-space adjoint. -/
theorem expectation_star_mul_self (A : Operator k) :
    expectation (star A * A) = (‖A (vacuum k)‖ : ℂ) ^ 2 := by
  rw [expectation_eq_inner, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  rfl

theorem expectation_star_mul_self_nonneg (A : Operator k) :
    0 ≤ (expectation (star A * A)).re := by
  rw [expectation_star_mul_self]
  simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using sq_nonneg ‖A (vacuum k)‖

theorem norm_expectation_le (A : Operator k) : ‖expectation A‖ ≤ ‖A‖ := by
  rw [expectation_eq_inner]
  calc
    ‖⟪vacuum k, A (vacuum k)⟫_ℂ‖ ≤ ‖vacuum k‖ * ‖A (vacuum k)‖ := norm_inner_le_norm _ _
    _ = ‖A (vacuum k)‖ := by simp
    _ ≤ ‖A‖ * ‖vacuum k‖ := A.le_opNorm _
    _ = ‖A‖ := by simp

@[simp] theorem semicircular_vacuum (r : Fin k) :
    semicircular r (vacuum k) = lp.single 2 [r] 1 := by
  simp [semicircular, vacuum]

@[simp] theorem expectation_semicircular (r : Fin k) : expectation (semicircular r) = 0 := by
  simp

@[simp] theorem expectation_semicircular_mul (r s : Fin k) :
    expectation (semicircular r * semicircular s) = if r = s then 1 else 0 := by
  by_cases hrs : r = s <;>
    simp [ContinuousLinearMap.mul_apply, semicircular, vacuum, hrs]

end Fock
end PolynomialWigner
