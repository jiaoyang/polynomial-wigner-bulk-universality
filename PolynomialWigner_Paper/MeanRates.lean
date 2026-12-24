import PolynomialWigner_Paper.RegularHS

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {η x : ℝ}

theorem ratesEq (hn : 0 < N) (he : 0 < η) :
    threeRates N η = rho N η * psi N η + gainRate N η +
      gainRate N η * Real.sqrt (psi N η) := by
  have hN : 0 < (N:ℝ) := by positivity
  have h3 (t : ℝ) (ht : 0 < t) : t^((3:ℝ)/2) = t*Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    rw [show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add ht,Real.rpow_one]
  have h5 : η^((5:ℝ)/2) = η^2*Real.sqrt η := by
    rw [show (5:ℝ)/2 = 2+1/2 by norm_num,Real.rpow_add he,Real.sqrt_eq_rpow,
      Real.rpow_two]
  unfold threeRates psi gainRate rho
  rw [h3 η he,h3 _ hN,h5,Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_mul hN.le,
    Real.sqrt_sq he.le]
  ring

structure Rates (N : ℕ) (η t : ℝ) : Prop where
  pos : 0 ≤ t
  inv : (N:ℝ)⁻¹ ≤ t
  first : rho N η ≤ t
  product : rho N η * psi N η ≤ t
  gain : gainRate N η ≤ t
  both : gainRate N η * (1 + Real.sqrt (psi N η)) ≤ t

theorem rates (hn : 0 < N) (he : 0 < η) (hu : η ≤ 1) :
    Rates N η (threeRates N η) := by
  rw [ratesEq hn he]
  have hr : 0 ≤ rho N η := by unfold rho; positivity
  have hp : 0 ≤ psi N η := by unfold psi; positivity
  have hg : 0 ≤ gainRate N η := by unfold gainRate; positivity
  have h1 : (N:ℝ)⁻¹ ≤ rho N η := by
    rw [rho,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_of_le_one_right (by positivity) hu)
  have h2 : rho N η ≤ gainRate N η := le_div_self hr (by positivity) (Real.sqrt_le_one.mpr hu)
  have h3 := mul_nonneg hr hp
  have h4 := mul_nonneg hg (Real.sqrt_nonneg (psi N η))
  constructor <;> linarith

theorem sqrtPairRate (hn : 0 < N) (he : 0 < η) (hx : 1 ≤ x) {B : ℝ} (hb : 0 ≤ B) :
    (N:ℝ)⁻¹^2 * Real.sqrt ((N:ℝ)/η) *
      Real.sqrt (B*x*(N:ℝ)/η^2*(1+psi N η)) ≤
      Real.sqrt B * x * (gainRate N η * (1 + Real.sqrt (psi N η))) := by
  have hx' := zero_le_one.trans hx
  have hN : 0 < (N:ℝ) := by positivity
  have ha : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx',by nlinarith⟩
  have hp : 0 ≤ psi N η := by unfold psi; positivity
  have h1 : Real.sqrt (1+psi N η) ≤ 1+Real.sqrt (psi N η) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [Real.sq_sqrt hp,Real.sqrt_nonneg (psi N η)]⟩
  rw [Real.sqrt_mul (by positivity : 0 ≤ B*x*(N:ℝ)/η^2),Real.sqrt_div (by positivity),
    Real.sqrt_div (by positivity),Real.sqrt_sq he.le,Real.sqrt_mul (by positivity),
    Real.sqrt_mul hb]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg B)) (Real.sqrt_nonneg _)) he.le)
    h1 (by positivity) (by positivity)) (by positivity))
  unfold gainRate rho
  apply le_of_eq
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hN.le]
  ring

#print axioms rates
end PolynomialWigner.Paper45
