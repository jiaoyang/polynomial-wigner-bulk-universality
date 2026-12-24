import PolynomialWigner.GaussianLinearMoments

/-! Lower even moments follow from a normalized high moment with an absolute
constant loss. This elementary comparison avoids any regularity of a density. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integral_lower_even_power_bound (f : Ω→ℝ) (hf : Measurable f)
    (hf0 : ∀ω,0≤f ω) (C : ℝ) (hC : 0<C) (N m : ℕ) (hm : m≤N)
    (hI : Integrable (fun ω=>f ω^(2*N)) μ)
    (hM : (∫ω,f ω^(2*N) ∂μ)≤C^N) :
    Integrable (fun ω=>f ω^(2*m)) μ ∧ (∫ω,f ω^(2*m) ∂μ)≤(2*C)^m := by
  by_cases hm0 : m=0
  · subst m
    simpa using (show Integrable (fun _ : Ω=>(1:ℝ)) μ ∧
      (∫_ : Ω,(1:ℝ) ∂μ)≤1 from ⟨integrable_const _,by simp⟩)
  have hm1 : 1≤m := Nat.one_le_iff_ne_zero.mpr hm0
  let u := fun ω=>f ω^2/C
  have hu0 (ω:Ω) : 0≤u ω := div_nonneg (sq_nonneg _) hC.le
  have huI : Integrable (fun ω=>u ω^N) μ := by
    simpa only [u,div_pow,←pow_mul] using hI.div_const (C^N)
  have huM : (∫ω,u ω^N ∂μ)≤1 := by
    simp only [u,div_pow,←pow_mul,integral_div]
    exact (div_le_iff₀ (pow_pos hC N)).mpr (by simpa using hM)
  have hup (ω:Ω) : u ω^m≤1+u ω^N := by
    by_cases hu : u ω≤1
    · exact (pow_le_one₀ (hu0 ω) hu).trans (le_add_of_nonneg_right (pow_nonneg (hu0 ω) _))
    · exact (pow_le_pow_right₀ (le_of_not_ge hu) hm).trans (le_add_of_nonneg_left zero_le_one)
  have humI : Integrable (fun ω=>u ω^m) μ :=
    ((integrable_const (1:ℝ)).add huI).mono' ((hf.pow_const 2).div_const C |>.pow_const m).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω=>by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hu0 ω) _)] using hup ω))
  have humM : (∫ω,u ω^m ∂μ)≤2 := by
    calc
      _ ≤ ∫ω,(1:ℝ)+u ω^N ∂μ := integral_mono humI ((integrable_const _).add huI) hup
      _ = 1+∫ω,u ω^N ∂μ := by rw [integral_add (integrable_const _) huI]; simp
      _ ≤ 2 := by linarith
  have he (ω:Ω) : f ω^(2*m)=C^m*u ω^m := by
    dsimp [u]
    rw [div_pow,←pow_mul]
    field_simp
  have hIm : Integrable (fun ω=>f ω^(2*m)) μ := by
    simp_rw [he]
    exact humI.const_mul _
  refine ⟨hIm,?_⟩
  calc
    _ = C^m*(∫ω,u ω^m ∂μ) := by simp_rw [he]; rw [integral_const_mul]
    _ ≤ C^m*2 := mul_le_mul_of_nonneg_left humM (pow_nonneg hC.le _)
    _ ≤ C^m*2^m := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC.le _)
      simpa using pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hm1
    _ = _ := by rw [←mul_pow,mul_comm]

end PolynomialWigner
