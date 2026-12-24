import PolynomialWigner.OperatorResolvent
import PolynomialWigner.LoopEquations
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
# Spectral probability measures of actual selfadjoint operators

The continuous functional calculus and the unit-vector state define a positive
unital functional on the compact spectrum. Riesz–Markov constructs its actual
representing probability measure; spectral reality then places that measure on
the real line. No spectral-measure existence field is assumed.
-/
noncomputable section
open scoped Topology InnerProductSpace ComplexConjugate ContinuousFunctionalCalculus
open MeasureTheory
namespace PolynomialWigner

section Complexify
variable {X : Type*} [TopologicalSpace X]

def complexifyContinuous (f : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

@[simp] theorem complexifyContinuous_apply (f : C(X, ℝ)) (x : X) :
    complexifyContinuous f x = (f x : ℂ) := rfl

@[simp] theorem complexifyContinuous_add (f g : C(X, ℝ)) :
    complexifyContinuous (f + g) = complexifyContinuous f + complexifyContinuous g := by ext; simp

@[simp] theorem complexifyContinuous_smul (r : ℝ) (f : C(X, ℝ)) :
    complexifyContinuous (r • f) = (r : ℂ) • complexifyContinuous f := by ext; simp

@[simp] theorem complexifyContinuous_one : complexifyContinuous (1 : C(X, ℝ)) = 1 := by ext; simp

@[simp] theorem star_complexifyContinuous (f : C(X, ℝ)) : star (complexifyContinuous f) = complexifyContinuous f := by
  ext
  simp

theorem norm_complexifyContinuous_le [CompactSpace X] (f : C(X, ℝ)) :
    ‖complexifyContinuous f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro x
  simpa only [complexifyContinuous_apply, Complex.norm_real] using f.norm_coe_le_norm x

end Complexify

section VectorState
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (A : H →L[ℂ] H) (ha : IsSelfAdjoint A) (ξ : H)

/-- The actual CFC vector state on real functions over the compact spectrum. -/
def operatorSpectralFunctional (f : C(spectrum ℂ A, ℝ)) : ℝ :=
  (inner (𝕜 := ℂ) ξ ((cfcHom ha.isStarNormal (complexifyContinuous f)) ξ)).re

theorem operatorSpectralFunctional_add (f g : C(spectrum ℂ A, ℝ)) :
    operatorSpectralFunctional A ha ξ (f + g) =
      operatorSpectralFunctional A ha ξ f + operatorSpectralFunctional A ha ξ g := by
  simp [operatorSpectralFunctional, inner_add_right]

theorem operatorSpectralFunctional_smul (r : ℝ) (f : C(spectrum ℂ A, ℝ)) :
    operatorSpectralFunctional A ha ξ (r • f) = r * operatorSpectralFunctional A ha ξ f := by
  simp only [operatorSpectralFunctional, complexifyContinuous_smul, map_smul,
    ContinuousLinearMap.smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem operatorSpectralFunctional_abs_le (hξ : ‖ξ‖ = 1) (f : C(spectrum ℂ A, ℝ)) :
    |operatorSpectralFunctional A ha ξ f| ≤ ‖f‖ := by
  calc
    _ ≤ ‖inner (𝕜 := ℂ) ξ ((cfcHom ha.isStarNormal (complexifyContinuous f)) ξ)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖ξ‖ * ‖(cfcHom ha.isStarNormal (complexifyContinuous f)) ξ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ξ‖ * (‖cfcHom ha.isStarNormal (complexifyContinuous f)‖ * ‖ξ‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg ξ)
    _ = ‖complexifyContinuous f‖ := by rw [norm_cfcHom A _ ha.isStarNormal, hξ]; ring
    _ ≤ ‖f‖ := norm_complexifyContinuous_le f

/-- Positivity follows from the continuous square root and adjoint factorization. -/
theorem operatorSpectralFunctional_nonneg (f : C(spectrum ℂ A, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ operatorSpectralFunctional A ha ξ f := by
  let g : C(spectrum ℂ A, ℝ) := ⟨fun x => Real.sqrt (f x), Real.continuous_sqrt.comp f.continuous⟩
  have he : complexifyContinuous f = star (complexifyContinuous g) * complexifyContinuous g := by
    ext x
    change (f x : ℂ) = star (Real.sqrt (f x) : ℂ) * (Real.sqrt (f x) : ℂ)
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hf x)]
  rw [operatorSpectralFunctional, he, map_mul, map_star]
  change 0 ≤ (inner (𝕜 := ℂ) ξ ((ContinuousLinearMap.adjoint (cfcHom ha.isStarNormal (complexifyContinuous g)))
    ((cfcHom ha.isStarNormal (complexifyContinuous g)) ξ))).re
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_nonneg (𝕜 := ℂ)

theorem operatorSpectralFunctional_one (hξ : ‖ξ‖ = 1) :
    operatorSpectralFunctional A ha ξ 1 = 1 := by
  simp only [operatorSpectralFunctional, complexifyContinuous_one, map_one, ContinuousLinearMap.one_apply]
  change RCLike.re (inner (𝕜 := ℂ) ξ ξ) = 1
  rw [inner_self_eq_norm_sq, hξ]
  norm_num

/-- A positive normalized compact functional is now concrete CFC data. -/
def operatorSpectralCompactFunctional (hξ : ‖ξ‖ = 1) : compactLawFunctionals (X := spectrum ℂ A) :=
  ⟨operatorSpectralFunctional A ha ξ,
    (fun f => abs_le.mp (operatorSpectralFunctional_abs_le A ha ξ hξ f)),
    operatorSpectralFunctional_add A ha ξ,
    operatorSpectralFunctional_smul A ha ξ,
    operatorSpectralFunctional_nonneg A ha ξ,
    operatorSpectralFunctional_one A ha ξ hξ⟩

/-- The actual probability measure on the operator's compact spectrum. -/
def operatorSpectralCompactLaw (hξ : ‖ξ‖ = 1) : ProbabilityMeasure (spectrum ℂ A) :=
  compactLawMeasure (operatorSpectralCompactFunctional A ha ξ hξ)

theorem integral_operatorSpectralCompactLaw (hξ : ‖ξ‖ = 1) (f : C(spectrum ℂ A, ℝ)) :
    (∫ x, f x ∂(operatorSpectralCompactLaw A ha ξ hξ : Measure (spectrum ℂ A))) =
      operatorSpectralFunctional A ha ξ f :=
  integral_compactLawMeasure (operatorSpectralCompactFunctional A ha ξ hξ) f

/-- Quadratic values of selfadjoint operators are real. -/
theorem inner_selfAdjoint_eq_ofReal_re (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (v : H) :
    ((inner (𝕜 := ℂ) v (B v)).re : ℂ) = inner (𝕜 := ℂ) v (B v) := by
  have hh : conj (inner (𝕜 := ℂ) v (B v)) = inner (𝕜 := ℂ) v (B v) :=
    (inner_conj_symm (B v) v).trans (hB.isSymmetric v v)
  have hi := congrArg Complex.im hh
  simp only [Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    linarith

/-- The real functional is the full complex vector state on real functions. -/
theorem operatorSpectralFunctional_coe (f : C(spectrum ℂ A, ℝ)) :
    (operatorSpectralFunctional A ha ξ f : ℂ) =
      inner (𝕜 := ℂ) ξ ((cfcHom ha.isStarNormal (complexifyContinuous f)) ξ) := by
  apply inner_selfAdjoint_eq_ofReal_re
  change star (cfcHom ha.isStarNormal (complexifyContinuous f)) = _
  rw [← map_star, star_complexifyContinuous]

/-- Riesz representation extends from real functions to every complex continuous
function, recovering the actual CFC vector state. -/
theorem integral_operatorSpectralCompactLaw_complex (hξ : ‖ξ‖ = 1)
    (f : C(spectrum ℂ A, ℂ)) :
    (∫ x, f x ∂(operatorSpectralCompactLaw A ha ξ hξ : Measure (spectrum ℂ A))) =
      inner (𝕜 := ℂ) ξ ((cfcHom ha.isStarNormal f) ξ) := by
  let fr : C(spectrum ℂ A, ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
  let fi : C(spectrum ℂ A, ℝ) := ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩
  have he : f = complexifyContinuous fr + Complex.I • complexifyContinuous fi := by
    ext x
    simpa [complexifyContinuous, fr, fi, mul_comm] using (Complex.re_add_im (f x)).symm
  have hr := congrArg Complex.ofReal (integral_operatorSpectralCompactLaw A ha ξ hξ fr)
  have hi := congrArg Complex.ofReal (integral_operatorSpectralCompactLaw A ha ξ hξ fi)
  rw [operatorSpectralFunctional_coe] at hr hi
  have hiF : Integrable f (operatorSpectralCompactLaw A ha ξ hξ : Measure (spectrum ℂ A)) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hri := integral_re_add_im hiF
  change Complex.ofReal (∫ x, fr x ∂(operatorSpectralCompactLaw A ha ξ hξ : Measure (spectrum ℂ A))) +
    Complex.ofReal (∫ x, fi x ∂(operatorSpectralCompactLaw A ha ξ hξ : Measure (spectrum ℂ A))) * Complex.I =
    ∫ x, f x ∂(operatorSpectralCompactLaw A ha ξ hξ : Measure (spectrum ℂ A)) at hri
  rw [hr, hi] at hri
  rw [← hri, he, map_add, map_smul]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
    inner_smul_right, smul_eq_mul]
  ring

/-- The representing probability measure on the real line. Spectral reality
will show that this real-part pushforward loses no information. -/
def operatorSpectralLaw (hξ : ‖ξ‖ = 1) : ProbabilityMeasure ℝ :=
  (operatorSpectralCompactLaw A ha ξ hξ).map
    (Complex.continuous_re.comp continuous_subtype_val).measurable.aemeasurable

theorem integral_operatorSpectralLaw (hξ : ‖ξ‖ = 1) (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ x, f x ∂(operatorSpectralLaw A ha ξ hξ : Measure ℝ)) =
      inner (𝕜 := ℂ) ξ ((cfcHom ha.isStarNormal
        ⟨fun x : spectrum ℂ A => f x.val.re, hf.comp (Complex.continuous_re.comp continuous_subtype_val)⟩) ξ) := by
  change (∫ x, f x ∂Measure.map (fun x : spectrum ℂ A => x.val.re)
    (operatorSpectralCompactLaw A ha ξ hξ : Measure (spectrum ℂ A))) = _
  have hm : Measurable (fun x : spectrum ℂ A => x.val.re) :=
    (Complex.continuous_re.comp continuous_subtype_val).measurable
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact integral_operatorSpectralCompactLaw_complex A ha ξ hξ
    ⟨fun x : spectrum ℂ A => f x.val.re, hf.comp (Complex.continuous_re.comp continuous_subtype_val)⟩

/-- The constructed real spectral measure is supported inside the operator-norm
interval. This is concentration on an actual compact set. -/
theorem operatorSpectralLaw_compl_Icc (hξ : ‖ξ‖ = 1) :
    (operatorSpectralLaw A ha ξ hξ : Measure ℝ) (Set.Icc (-‖A‖) ‖A‖)ᶜ = 0 := by
  haveI : Nontrivial H := nontrivial_of_ne ξ 0 (by
    intro hh
    rw [hh, norm_zero] at hξ
    norm_num at hξ)
  change Measure.map (fun x : spectrum ℂ A => x.val.re)
    (operatorSpectralCompactLaw A ha ξ hξ : Measure (spectrum ℂ A)) _ = 0
  have hm : Measurable (fun x : spectrum ℂ A => x.val.re) :=
    (Complex.continuous_re.comp continuous_subtype_val).measurable
  rw [Measure.map_apply hm measurableSet_Icc.compl]
  have he : (fun x : spectrum ℂ A => x.val.re) ⁻¹' (Set.Icc (-‖A‖) ‖A‖)ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    exact hx (abs_le.mp ((Complex.abs_re_le_norm x.val).trans (spectrum.norm_le_norm_of_mem x.property)))
  rw [he, measure_empty]

/-- The CFC of the reciprocal is the genuine ring inverse, proved from both
multiplicative identities rather than a separate spectral theorem. -/
theorem cfcHom_offReal_resolvent (z : ℂ) (hz : z.im ≠ 0) :
    cfcHom ha.isStarNormal
      (⟨fun x : spectrum ℂ A => (x.val - z)⁻¹,
        (continuous_subtype_val.sub continuous_const).inv₀ (fun x => by
          intro hh
          have he : x.val = z := sub_eq_zero.mp hh
          exact hz (he ▸ ha.im_eq_zero_of_mem_spectrum x.property))⟩ : C(spectrum ℂ A, ℂ)) =
      Ring.inverse (A - z • 1) := by
  let r : C(spectrum ℂ A, ℂ) := ⟨fun x => (x.val - z)⁻¹,
    (continuous_subtype_val.sub continuous_const).inv₀ (fun x => by
      intro hh
      have he : x.val = z := sub_eq_zero.mp hh
      exact hz (he ▸ ha.im_eq_zero_of_mem_spectrum x.property))⟩
  let g : C(spectrum ℂ A, ℂ) := (ContinuousMap.id ℂ).restrict (spectrum ℂ A) - ContinuousMap.const _ z
  have hconst : cfcHom ha.isStarNormal (ContinuousMap.const (spectrum ℂ A) z) = z • (1 : H →L[ℂ] H) := by
    change cfcHom ha.isStarNormal (algebraMap ℂ C(spectrum ℂ A, ℂ) z) = _
    rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
  have hg : cfcHom ha.isStarNormal g = A - z • 1 := by
    simp only [g, map_sub, cfcHom_id, hconst]
  have hgr : g * r = 1 := by
    ext x
    change (x.val - z) * (x.val - z)⁻¹ = 1
    apply mul_inv_cancel₀
    intro hh
    have he : x.val = z := sub_eq_zero.mp hh
    exact hz (he ▸ ha.im_eq_zero_of_mem_spectrum x.property)
  have hprod : (A - z • 1) * cfcHom ha.isStarNormal r = 1 := by
    rw [← hg, ← map_mul, hgr, map_one]
  change cfcHom ha.isStarNormal r = _
  calc
    _ = 1 * cfcHom ha.isStarNormal r := (one_mul _).symm
    _ = (Ring.inverse (A - z • 1) * (A - z • 1)) * cfcHom ha.isStarNormal r := by
      rw [(selfAdjoint_resolvent_inverse A ha z hz).2]
    _ = Ring.inverse (A - z • 1) := by rw [mul_assoc, hprod, mul_one]

/-- The actual unit-vector resolvent is exactly the Stieltjes transform of the
constructed compactly supported probability measure. -/
theorem operatorSpectralLaw_resolvent (hξ : ‖ξ‖ = 1) (z : ℂ) (hz : z.im ≠ 0) :
    inner (𝕜 := ℂ) ξ ((Ring.inverse (A - z • 1)) ξ) =
      ∫ x, ((x : ℂ) - z)⁻¹ ∂(operatorSpectralLaw A ha ξ hξ : Measure ℝ) := by
  have hf : Continuous (fun x : ℝ => ((x : ℂ) - z)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ (fun x => by
      intro hh
      have hi := congrArg Complex.im hh
      simp at hi
      exact hz hi)
  rw [integral_operatorSpectralLaw A ha ξ hξ _ hf]
  have he : (⟨fun x : spectrum ℂ A => ((x.val.re : ℂ) - z)⁻¹,
      hf.comp (Complex.continuous_re.comp continuous_subtype_val)⟩ : C(spectrum ℂ A, ℂ)) =
      ⟨fun x => (x.val - z)⁻¹, (continuous_subtype_val.sub continuous_const).inv₀ (fun x => by
        intro hh
        have hx : x.val = z := sub_eq_zero.mp hh
        exact hz (hx ▸ ha.im_eq_zero_of_mem_spectrum x.property))⟩ := by
    ext x
    have hx : (x.val.re : ℂ) = x.val := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using (ha.im_eq_zero_of_mem_spectrum x.property).symm
    change ((x.val.re : ℂ) - z)⁻¹ = (x.val - z)⁻¹
    rw [hx]
  rw [he, cfcHom_offReal_resolvent A ha z hz]

/-- Every continuous scalar test is integrable against the compact spectral law. -/
theorem integrable_operatorSpectralLaw (hξ : ‖ξ‖ = 1) (f : ℝ → ℂ) (hf : Continuous f) :
    Integrable f (operatorSpectralLaw A ha ξ hξ : Measure ℝ) := by
  have hm : Measurable (fun x : spectrum ℂ A => x.val.re) :=
    (Complex.continuous_re.comp continuous_subtype_val).measurable
  apply (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mpr
  exact (hf.comp (Complex.continuous_re.comp continuous_subtype_val)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The same constructed measure represents every operator moment. -/
theorem operatorSpectralLaw_moment (hξ : ‖ξ‖ = 1) (n : ℕ) :
    (∫ x, (x : ℂ) ^ n ∂(operatorSpectralLaw A ha ξ hξ : Measure ℝ)) =
      inner (𝕜 := ℂ) ξ ((A ^ n) ξ) := by
  rw [integral_operatorSpectralLaw A ha ξ hξ _ (Complex.continuous_ofReal.pow n)]
  have he : (⟨fun x : spectrum ℂ A => (x.val.re : ℂ) ^ n,
      (Complex.continuous_ofReal.pow n).comp (Complex.continuous_re.comp continuous_subtype_val)⟩ :
      C(spectrum ℂ A, ℂ)) = ((ContinuousMap.id ℂ).restrict (spectrum ℂ A)) ^ n := by
    ext x
    have hx : (x.val.re : ℂ) = x.val := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using (ha.im_eq_zero_of_mem_spectrum x.property).symm
    change (x.val.re : ℂ) ^ n = x.val ^ n
    rw [hx]
  rw [he, map_pow, cfcHom_id]

include ha in
/-- Spectral probability measures, compact support, and the resolvent formula
are jointly constructed from a selfadjoint operator and a unit vector. -/
theorem exists_operatorSpectralLaw (hξ : ‖ξ‖ = 1) :
    ∃ μ : ProbabilityMeasure ℝ,
      (μ : Measure ℝ) (Set.Icc (-‖A‖) ‖A‖)ᶜ = 0 ∧
      ∀ z : ℂ, z.im ≠ 0 →
        inner (𝕜 := ℂ) ξ ((Ring.inverse (A - z • 1)) ξ) =
          ∫ x, ((x : ℂ) - z)⁻¹ ∂(μ : Measure ℝ) :=
  ⟨operatorSpectralLaw A ha ξ hξ, operatorSpectralLaw_compl_Icc A ha ξ hξ,
    operatorSpectralLaw_resolvent A ha ξ hξ⟩

end VectorState
end PolynomialWigner
