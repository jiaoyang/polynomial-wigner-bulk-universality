import PolynomialWigner.TensorPoissonInversion
import PolynomialWigner.StieltjesDensity
import PolynomialWigner.LoopEquations

/-! The actual multivariate Stieltjes transform recovers a finite joint measure
through all signed half-plane boundary values. This is the transform/inversion
interface needed to identify factorial moment densities. -/
noncomputable section
open scoped Topology BigOperators CompactlySupported
open MeasureTheory Filter
namespace PolynomialWigner

/-- The literal joint Cauchy transform, with one resolvent in each coordinate. -/
def tensorStieltjesTransform {q : ℕ} (μ : Measure (Fin q → ℝ)) (z : Fin q → ℂ) : ℂ :=
  ∫ t, ∏ j, ((t j:ℂ)-z j)⁻¹ ∂μ

def signedBoundaryPoint {q : ℕ} (η : Fin q → Bool) (c : ℝ) (x : Fin q → ℝ) : Fin q → ℂ :=
  fun j => (x j:ℂ)+CMS.signValue (η j)*(c⁻¹:ℝ)*Complex.I

lemma signedBoundaryPoint_im_ne_zero {q : ℕ} (η : Fin q → Bool) {c : ℝ}
    (hc : 0<c) (x : Fin q → ℝ) (j : Fin q) : (signedBoundaryPoint η c x j).im ≠ 0 := by
  cases h : η j <;> simp [signedBoundaryPoint,CMS.signValue,h,hc.ne']

theorem integrable_tensorStieltjes {q : ℕ} (μ : Measure (Fin q → ℝ)) [IsFiniteMeasure μ]
    {z : Fin q → ℂ} (hz : ∀j,(z j).im ≠ 0) :
    Integrable (fun t : Fin q → ℝ => ∏ j, ((t j:ℂ)-z j)⁻¹) μ := by
  have hcont : Continuous (fun t : Fin q → ℝ => ∏ j, ((t j:ℂ)-z j)⁻¹) := by
    apply continuous_finset_prod
    intro j _
    exact (((Complex.continuous_ofReal.comp (continuous_apply j)).sub continuous_const).inv₀
      (fun t => real_sub_offReal_ne_zero (t j) (hz j)))
  apply (integrable_const (∏ j, |(z j).im|⁻¹)).mono' hcont.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  rw [norm_prod]
  exact Finset.prod_le_prod (fun j _ => norm_nonneg _)
    (fun j _ => norm_scalar_resolvent_le (hz j) (t j))

lemma poissonKernel_signed_resolvent {c : ℝ} (hc : 0<c) (t x : ℝ) :
    (∑ b : Bool, CMS.signValue b *
      ((t:ℂ)-((x:ℂ)+CMS.signValue b*(c⁻¹:ℝ)*Complex.I))⁻¹) =
      (2*(Real.pi:ℂ)*Complex.I)*(poissonKernel c (t-x):ℂ) := by
  have hconj : ((t:ℂ)-((x:ℂ)-(c⁻¹:ℝ)*Complex.I))⁻¹ =
      star (((t:ℂ)-((x:ℂ)+(c⁻¹:ℝ)*Complex.I))⁻¹) := by
    simp only [star_inv₀,star_sub,star_add,star_mul,Complex.star_def,
      Complex.conj_ofReal,Complex.conj_I]
    congr 1
    ring
  have hkernel := poissonKernel_eq_resolvent_im hc x t
  have him : (((t:ℂ)-((x:ℂ)+(c⁻¹:ℝ)*Complex.I))⁻¹).im =
      c⁻¹ / Complex.normSq ((t:ℂ)-((x:ℂ)+(c⁻¹:ℝ)*Complex.I)) := by
    simp [Complex.inv_im]
  simp only [Fintype.sum_bool,CMS.signValue,Bool.false_eq_true,↓reduceIte,
    one_mul,neg_one_mul]
  rw [show (x:ℂ)+ -(c⁻¹:ℝ)*Complex.I = (x:ℂ)-(c⁻¹:ℝ)*Complex.I by ring,
    ← sub_eq_add_neg,hconj,Complex.star_def,Complex.sub_conj]
  rw [hkernel,← him]
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

/-- All signed resolvent products give precisely the positive product Poisson
kernel. The identity includes the full `2^q` sum and its normalization. -/
theorem tensorPoissonKernel_eq_signedStieltjes {q : ℕ}
    (μ : Measure (Fin q → ℝ)) [IsFiniteMeasure μ]
    {c : ℝ} (hc : 0<c) (x : Fin q → ℝ) :
    ((∫ t, tensorPoissonKernel c t x ∂μ : ℝ):ℂ) =
      (∑ η : Fin q → Bool, (∏ j,CMS.signValue (η j))*
        tensorStieltjesTransform μ (signedBoundaryPoint η c x)) /
        (2*(Real.pi:ℂ)*Complex.I)^q := by
  classical
  have hi (η : Fin q → Bool) := integrable_tensorStieltjes μ
    (signedBoundaryPoint_im_ne_zero η hc x)
  have hscalar : (2*(Real.pi:ℂ)*Complex.I)^q ≠ 0 := by
    apply pow_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  apply (eq_div_iff hscalar).mpr
  rw [← integral_complex_ofReal]
  simp only [tensorStieltjesTransform,← integral_const_mul]
  rw [← integral_finset_sum _ (fun η _ => (hi η).const_mul _)]
  rw [← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [show (∑ η : Fin q → Bool, (∏ j,CMS.signValue (η j))*
      (∏ j,((t j:ℂ)-signedBoundaryPoint η c x j)⁻¹)) =
      ∏ j, ∑ b : Bool,CMS.signValue b*
        ((t j:ℂ)-((x j:ℂ)+CMS.signValue b*(c⁻¹:ℝ)*Complex.I))⁻¹ by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro η _
    simp [Finset.prod_mul_distrib,signedBoundaryPoint]]
  simp_rw [poissonKernel_signed_resolvent hc]
  simp [tensorPoissonKernel,Finset.prod_mul_distrib,mul_comm]

/-- Multivariate Stieltjes inversion as an actual limit of compact tensor
pairings of all `2^q` half-plane transforms. -/
theorem tendsto_signed_tensorStieltjes_pairing {q : ℕ}
    (μ : Measure (Fin q → ℝ)) [IsFiniteMeasure μ]
    (f : Fin q → ℝ →C_c ℝ) :
    Tendsto (fun n : ℕ => ∫ x, (∏j,f j (x j))*
      ((∑η : Fin q → Bool,(∏j,CMS.signValue (η j))*
        tensorStieltjesTransform μ (signedBoundaryPoint η ((n:ℝ)+1) x)) /
        (2*(Real.pi:ℂ)*Complex.I)^q).re) atTop
      (𝓝 (∫t,∏j,f j (t j) ∂μ)) := by
  convert tendsto_tensorPoissonKernel_measure_pairing μ f using 1
  funext n
  congr 1
  funext x
  rw [← tensorPoissonKernel_eq_signedStieltjes μ (by positivity : 0<(n:ℝ)+1) x,
    Complex.ofReal_re]

/-- A bounded signed boundary density is the density of the original joint
measure on every compact tensor test, rather than merely a formal transform. -/
theorem signed_tensorStieltjes_boundary_integral {q : ℕ}
    (μ : Measure (Fin q → ℝ)) [IsFiniteMeasure μ]
    (f : Fin q → ℝ →C_c ℝ) (ρ : (Fin q → ℝ) → ℝ)
    (hρ : AEStronglyMeasurable ρ (volume : Measure (Fin q → ℝ)))
    (hlimit : ∀x,Tendsto (fun n : ℕ =>
      ((∑η : Fin q → Bool,(∏j,CMS.signValue (η j))*
        tensorStieltjesTransform μ (signedBoundaryPoint η ((n:ℝ)+1) x)) /
        (2*(Real.pi:ℂ)*Complex.I)^q).re) atTop (𝓝 (ρ x)))
    (C : ℝ) (hC : 0≤C)
    (hbound : ∀(n : ℕ) x,(∀j,x j ∈ tsupport (f j)) →
      |((∑η : Fin q → Bool,(∏j,CMS.signValue (η j))*
        tensorStieltjesTransform μ (signedBoundaryPoint η ((n:ℝ)+1) x)) /
        (2*(Real.pi:ℂ)*Complex.I)^q).re| ≤ C) :
    (∫t,∏j,f j (t j) ∂μ) = ∫x,(∏j,f j (x j))*ρ x := by
  refine tensorPoisson_boundary_integral μ f ρ hρ ?_ C hC ?_
  · intro x
    convert hlimit x using 1
    funext n
    rw [← tensorPoissonKernel_eq_signedStieltjes μ (by positivity : 0<(n:ℝ)+1) x,
      Complex.ofReal_re]
  · intro n x hx
    simpa only [← tensorPoissonKernel_eq_signedStieltjes μ
      (by positivity : 0<(n:ℝ)+1) x,Complex.ofReal_re] using hbound n x hx

end PolynomialWigner
