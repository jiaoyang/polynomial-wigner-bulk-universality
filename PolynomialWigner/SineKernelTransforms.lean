import PolynomialWigner.OneRatioFormula
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.Matrix

/-! The signed Cauchy-determinant transform and its genuine confluent limit.
The removable diagonal is fixed by the derivative of sine, so the resulting
kernel has the article's normalization, including coincident arguments. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace PolynomialWigner

/-- The entire removable extension of `sin z / z`. -/
def complexSinc (z : ℂ) : ℂ := dslope Complex.sin 0 z

@[simp] theorem complexSinc_zero : complexSinc 0 = 1 := by
  simp [complexSinc, dslope_same, Complex.deriv_sin]

theorem complexSinc_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    complexSinc z = Complex.sin z / z := by
  simp [complexSinc, dslope_of_ne _ hz, slope_def_field, div_eq_mul_inv, mul_comm]

theorem continuous_complexSinc : Continuous complexSinc := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    exact continuousAt_dslope_same.mpr (Complex.differentiable_sin 0)
  · exact (continuousAt_dslope_of_ne hz).mpr Complex.continuous_sin.continuousAt

/-- The complex sine kernel; on the real diagonal it is exactly `1 / π`. -/
def complexSineKernel (x y : ℂ) : ℂ := complexSinc (x-y) / (Real.pi : ℂ)

@[simp] theorem complexSineKernel_self (x : ℂ) :
    complexSineKernel x x = (Real.pi : ℂ)⁻¹ := by
  simp [complexSineKernel]

theorem complexSineKernel_real_of_ne {x y : ℝ} (hxy : x ≠ y) :
    complexSineKernel x y = (Real.sin (x-y) / (Real.pi*(x-y)) : ℝ) := by
  have hn : (x:ℂ)-(y:ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hxy)
  rw [complexSineKernel, complexSinc_of_ne_zero hn]
  push_cast
  rw [div_div, mul_comm (↑x-↑y : ℂ)]

/-- Multilinearity in all columns simultaneously, including arbitrary weights. -/
theorem sum_weighted_column_determinants {ι α R : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [CommRing R]
    (w : ι → α → R) (A : α → Matrix ι ι R) :
    (∑ e : ι → α, (∏ j, w j (e j)) * Matrix.det (fun i j => A (e j) i j)) =
      Matrix.det (fun i j => ∑ b, w j b * A b i j) := by
  classical
  simp only [Matrix.det_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.prod_mul_distrib]
  ring

/-- A Cauchy ratio determinant with the denominator-half-plane signs explicit. -/
def signedCauchyRatio {q : ℕ} (η : Fin q → Bool) (u v : Fin q → ℂ) : ℂ :=
  Matrix.det (fun i j =>
    Complex.exp (-CMS.signValue (η j)*(u i-v j)*Complex.I)/(u i-v j)) /
      Matrix.det (fun i j => (u i-v j)⁻¹)

theorem signed_exponential_difference {z : ℂ} (hz : z ≠ 0) :
    (∑ b : Bool, CMS.signValue b *
      (Complex.exp (-CMS.signValue b*z*Complex.I)/z)) =
      (-2*Complex.I)*complexSinc z := by
  rw [complexSinc_of_ne_zero hz]
  simp only [Fintype.sum_bool, CMS.signValue, Bool.false_eq_true, ↓reduceIte, neg_one_mul, neg_neg, one_mul]
  rw [show -z*Complex.I = (-z)*Complex.I from rfl, Complex.exp_mul_I,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- Summing all upper/lower boundary choices turns the exponential Cauchy
matrix into the sine matrix. This identity is uniform in the correlation order. -/
theorem signedCauchyRatio_alternating_sum {q : ℕ} (u v : Fin q → ℂ)
    (huv : ∀ i j, u i ≠ v j) :
    (∑ η : Fin q → Bool, (∏ j, CMS.signValue (η j))*signedCauchyRatio η u v) =
      (-2*Complex.I)^q * Matrix.det (fun i j => complexSinc (u i-v j)) /
        Matrix.det (fun i j => (u i-v j)⁻¹) := by
  classical
  simp only [signedCauchyRatio, ← mul_div_assoc, ← Finset.sum_div]
  rw [sum_weighted_column_determinants (fun _ b => CMS.signValue b)
    (fun b i j => Complex.exp (-CMS.signValue b*(u i-v j)*Complex.I)/(u i-v j))]
  have hmat : (fun i j => ∑ b : Bool, CMS.signValue b *
      (Complex.exp (-CMS.signValue b*(u i-v j)*Complex.I)/(u i-v j))) =
      (-2*Complex.I) • (fun i j => complexSinc (u i-v j)) := by
    funext i j
    exact signed_exponential_difference (sub_ne_zero.mpr (huv i j))
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

/-- Clearing just the matching Cauchy poles gives a matrix continuous at
`u=v`; its value there is the identity when the denominator labels differ. -/
def normalizedCauchyMatrix {q : ℕ} (u v : Fin q → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fun i j => if i=j then 1 else (u j-v j)/(u i-v j)

theorem normalizedCauchyMatrix_self {q : ℕ} (v : Fin q → ℂ)
    (hv : Function.Injective v) : normalizedCauchyMatrix v v = 1 := by
  ext i j
  by_cases hij : i=j
  · simp [normalizedCauchyMatrix,hij,Matrix.one_apply]
  · simp [normalizedCauchyMatrix,hij,Matrix.one_apply]

theorem normalizedCauchyMatrix_eq_column_scaling {q : ℕ} (u v : Fin q → ℂ)
    (huv : ∀ i j, u i ≠ v j) :
    normalizedCauchyMatrix u v = fun i j => (u j-v j)*(u i-v j)⁻¹ := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp [normalizedCauchyMatrix, sub_ne_zero.mpr (huv i i)]
  · simp [normalizedCauchyMatrix,hij,div_eq_mul_inv]

theorem continuousAt_normalizedCauchyMatrix {q : ℕ} (v : Fin q → ℂ)
    (hv : Function.Injective v) :
    ContinuousAt (fun u => normalizedCauchyMatrix u v) v := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  by_cases hij : i=j
  · simp only [normalizedCauchyMatrix,hij,if_true]
    exact continuousAt_const
  · simp only [normalizedCauchyMatrix,hij,if_false]
    exact ((continuous_apply j).continuousAt.sub continuousAt_const).div
      ((continuous_apply i).continuousAt.sub continuousAt_const) (sub_ne_zero.mpr (hv.ne hij))

/-- The normalized jump has a continuous extension across every numerator
collision, including all matching numerator/denominator pairs. -/
def confluentSineTransform {q : ℕ} (u v : Fin q → ℂ) : ℂ :=
  Matrix.det (fun i j => complexSineKernel (u i) (v j)) /
    Matrix.det (normalizedCauchyMatrix u v)

/-- Exact pole-clearing identity for the signed ratio transform. No limiting
or differentiability assumption is hidden in this normalization. -/
theorem confluentSineTransform_eq_normalized_jump {q : ℕ} (u v : Fin q → ℂ)
    (huv : ∀ i j, u i ≠ v j) :
    confluentSineTransform u v =
      (∑ η : Fin q → Bool, (∏ j, CMS.signValue (η j))*signedCauchyRatio η u v) /
        ((-2*(Real.pi:ℂ)*Complex.I)^q * ∏ j, (u j-v j)) := by
  classical
  rw [signedCauchyRatio_alternating_sum u v huv]
  have hpi : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (-2*Complex.I:ℂ) ≠ 0 := by simp
  have hprod : (∏ j, (u j-v j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (huv j j))
  unfold confluentSineTransform
  rw [normalizedCauchyMatrix_eq_column_scaling u v huv]
  have hdet := Matrix.det_mul_row (fun j => u j-v j)
    (fun i j => (u i-v j)⁻¹)
  change Matrix.det (fun i j => (u j-v j)*(u i-v j)⁻¹) = _ at hdet
  rw [hdet]
  have hnum : (fun i j => complexSineKernel (u i) (v j)) =
      (Real.pi:ℂ)⁻¹ • (fun i j => complexSinc (u i-v j)) := by
    funext i j
    simp [complexSineKernel,div_eq_mul_inv,mul_comm]
  rw [hnum,Matrix.det_smul,Fintype.card_fin]
  rw [show (-2*(Real.pi:ℂ)*Complex.I)^q = (-2*Complex.I)^q*(Real.pi:ℂ)^q by
    rw [← mul_pow]; congr 1; ring]
  by_cases hd : Matrix.det (fun i j => (u i-v j)⁻¹) = 0
  · simp [hd]
  · field_simp only [hI,hpi,hprod,hd]
    ring_nf
    rw [mul_assoc _ (Complex.I^q) (Complex.I⁻¹^q), ← mul_pow,
      mul_inv_cancel₀ Complex.I_ne_zero, one_pow, mul_one,
      mul_assoc _ ((-2:ℂ)⁻¹^q) ((-2:ℂ)^q), ← mul_pow,
      inv_mul_cancel₀ (by norm_num : (-2:ℂ) ≠ 0), one_pow, mul_one]

theorem tendsto_confluentSineTransform {q : ℕ} (v : Fin q → ℂ)
    (hv : Function.Injective v) :
    Tendsto (fun u => confluentSineTransform u v) (𝓝 v)
      (𝓝 (Matrix.det (fun i j => complexSineKernel (v i) (v j)))) := by
  have hnum : ContinuousAt (fun u : Fin q → ℂ =>
      Matrix.det (fun i j => complexSineKernel (u i) (v j))) v := by
    apply (continuous_id.matrix_det.continuousAt).comp
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact ((continuous_complexSinc.continuousAt.comp
      ((continuous_apply i).continuousAt.sub continuousAt_const)).div_const _)
  have hden : ContinuousAt (fun u => Matrix.det (normalizedCauchyMatrix u v)) v :=
    continuous_id.matrix_det.continuousAt.comp (continuousAt_normalizedCauchyMatrix v hv)
  have hn : Matrix.det (normalizedCauchyMatrix v v) = 1 := by
    rw [normalizedCauchyMatrix_self v hv,Matrix.det_one]
  simpa only [confluentSineTransform,Pi.div_apply,hn,div_one] using
    (hnum.div hden (by rw [hn]; exact one_ne_zero)).tendsto

end PolynomialWigner
