import PolynomialWigner.LoopEquations

/-! A concrete probability space carrying independent standard real Gaussians. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
set_option maxHeartbeats 800000

abbrev GaussianSpace (ι : Type*) := ι → ℝ

def gaussianProduct (ι : Type*) : Measure (GaussianSpace ι) :=
  Measure.infinitePi (fun _ : ι => gaussianReal 0 1)

instance gaussianProduct_probability (ι : Type*) : IsProbabilityMeasure (gaussianProduct ι) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ι => gaussianReal 0 1)))

theorem gaussianProduct_map_eval {ι : Type*} (i : ι) :
    (gaussianProduct ι).map (fun ω => ω i) = gaussianReal 0 1 :=
  infinitePi_map_eval _ i

theorem gaussianProduct_independent {ι : Type*} :
    iIndepFun (fun i (ω : GaussianSpace ι) => ω i) (gaussianProduct ι) :=
  infinitePi_independent_coordinates _

theorem gaussianProduct_integral {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : ι) (f : ℝ → E) (hf : StronglyMeasurable f) :
    (∫ ω, f (ω i) ∂gaussianProduct ι) = ∫ x, f x ∂gaussianReal 0 1 := by
  rw [← gaussianProduct_map_eval i]
  exact (integral_map_of_stronglyMeasurable (measurable_pi_apply i) hf).symm

theorem gaussianProduct_integrable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : ι) (f : ℝ → E) (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun ω => f (ω i)) (gaussianProduct ι) := by
  have h := hf
  rw [← gaussianProduct_map_eval i] at h
  exact h.comp_measurable (measurable_pi_apply i)

theorem gaussianProduct_integrable_abs_pow {ι : Type*} (i : ι) (q : ℕ) :
    Integrable (fun ω => |ω i|^q) (gaussianProduct ι) :=
  gaussianProduct_integrable (E := ℝ) i (fun x => |x|^q)
    (gaussian_integrable_abs_pow 0 1 q)

theorem gaussianProduct_centered {ι : Type*} (i : ι) :
    (∫ ω, ω i ∂gaussianProduct ι) = 0 := by
  rw [gaussianProduct_integral i (fun x : ℝ => x) measurable_id.stronglyMeasurable]
  exact gaussian_integral_id 0 1

theorem gaussianProduct_second_moment {ι : Type*} (i : ι) :
    (∫ ω, (ω i)^2 ∂gaussianProduct ι) = 1 := by
  rw [gaussianProduct_integral i (fun x => x^2)
    ((continuous_id.pow 2).stronglyMeasurable)]
  simpa using gaussian_integral_sq 0 1

theorem gaussianProduct_abs_second_moment {ι : Type*} (i : ι) :
    (∫ ω, |ω i|^2 ∂gaussianProduct ι) = 1 := by
  simpa only [sq_abs] using gaussianProduct_second_moment i

def standardGaussianAbsMoment (q : ℕ) : ℝ :=
  ∫ x : ℝ, |x|^q ∂gaussianReal 0 1

theorem standardGaussianAbsMoment_nonneg (q : ℕ) :
    0 ≤ standardGaussianAbsMoment q := integral_nonneg (fun _ => by positivity)

theorem gaussianProduct_abs_moment {ι : Type*} (i : ι) (q : ℕ) :
    (∫ ω, |ω i|^q ∂gaussianProduct ι) = standardGaussianAbsMoment q :=
  gaussianProduct_integral i _ ((continuous_id.abs.pow q).stronglyMeasurable)

end PolynomialWigner
