import PolynomialWigner.LoopPolynomialGrowth
import PolynomialWigner.StochasticMoments

/-! Rough second moments of the loop polynomial and of a scalar-reduction
error. These bounds are proved before using the microscopic loop hierarchy. -/
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem norm_sub_sq_le_two (a b : ℂ) :
    ‖a-b‖^2≤2*‖a‖^2+2*‖b‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (a-b)) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem rough_second_moment_sub [IsProbabilityMeasure μ]
    (F L : ℕ → Ω → ℂ) (c : ℂ) (b d C D : ℝ) (hC : 0≤C) (hD : 0≤D)
    (hF : ∀ᶠ N in atTop,Measurable (F N) ∧ Integrable (fun ω=>‖F N ω‖^2) μ ∧
      (∫ω,‖F N ω‖^2 ∂μ)≤C*(N:ℝ)^b)
    (hL : ∀ᶠ N in atTop,Measurable (L N) ∧ Integrable (fun ω=>‖L N ω‖^2) μ ∧
      (∫ω,‖L N ω‖^2 ∂μ)≤D*(N:ℝ)^d) :
    ∀ᶠ N in atTop,
      Measurable (fun ω=>F N ω-c*L N ω) ∧
      Integrable (fun ω=>‖F N ω-c*L N ω‖^2) μ ∧
      (∫ω,‖F N ω-c*L N ω‖^2 ∂μ)≤(2*C+2*‖c‖^2*D)*(N:ℝ)^(max b d) := by
  filter_upwards [hF,hL,eventually_ge_atTop 1] with N hFN hLN hN
  have hn : 1≤(N:ℝ) := by exact_mod_cast hN
  have hm := hFN.1.sub (hLN.1.const_mul c)
  have hb : ∀ω,‖F N ω-c*L N ω‖^2≤2*‖F N ω‖^2+2*‖c‖^2*‖L N ω‖^2 := by
    intro ω
    simpa only [norm_mul,mul_pow,mul_assoc] using norm_sub_sq_le_two (F N ω) (c*L N ω)
  have hi := (hFN.2.1.const_mul 2).add (hLN.2.1.const_mul (2*‖c‖^2))
  have hei : Integrable (fun ω=>‖F N ω-c*L N ω‖^2) μ := by
    apply hi.mono' (hm.norm.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall (fun ω=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖F N ω-c*L N ω‖)]
      exact hb ω)
  refine ⟨hm,hei,?_⟩
  calc
    _ ≤ ∫ω,2*‖F N ω‖^2+2*‖c‖^2*‖L N ω‖^2 ∂μ := integral_mono hei hi hb
    _ = 2*(∫ω,‖F N ω‖^2 ∂μ)+2*‖c‖^2*(∫ω,‖L N ω‖^2 ∂μ) := by
      rw [integral_add (hFN.2.1.const_mul 2) (hLN.2.1.const_mul (2*‖c‖^2)),
        integral_const_mul,integral_const_mul]
    _ ≤ 2*(C*(N:ℝ)^b)+2*‖c‖^2*(D*(N:ℝ)^d) := by gcongr; exact hFN.2.2; exact hLN.2.2
    _ ≤ 2*(C*(N:ℝ)^(max b d))+2*‖c‖^2*(D*(N:ℝ)^(max b d)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn (le_max_left b d)) hC) (by norm_num))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn (le_max_right b d)) hD) (by positivity))
    _ = _ := by ring

theorem compact_loopIntegrand_rough_second_moment [IsProbabilityMeasure μ]
    {n : ℕ} (β : Beta) (x : (N : ℕ) → Ω → Fin N → ℝ)
    (hx : ∀N i,Measurable (fun ω=>x N ω i)) (center : ℝ)
    (K : Set ℂ) (hK : IsCompact K) (hoff : ∀z∈K,z.im≠0)
    (p : ℕ → K × (Fin n → K)) :
    ∃D : ℝ,0≤D ∧ ∀ᶠ N in atTop,
      let L := fun ω=>loopIntegrand β (x N ω) center (p N).1 (fun j=>(p N).2 j)
      Measurable L ∧ Integrable (fun ω=>‖L ω‖^2) μ ∧
        (∫ω,‖L ω‖^2 ∂μ)≤D*(N:ℝ)^(2*(n+3):ℕ) := by
  obtain ⟨C,hC,hbound⟩ := compact_loopIntegrand_polynomial_bound (n:=n) β center hK hoff
  refine ⟨C^2*2^(2*(n+3)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : 1≤(N:ℝ) := by exact_mod_cast hN
  let L := fun ω=>loopIntegrand β (x N ω) center (p N).1 (fun j=>(p N).2 j)
  have hm : Measurable L := measurable_loopIntegrand (hx N) β center
    (hoff _ (p N).1.property) (fun j=>(p N).2 j) (fun j=>hoff _ ((p N).2 j).property)
  have hb (ω : Ω) : ‖L ω‖^2≤(C^2*2^(2*(n+3)))*(N:ℝ)^(2*(n+3):ℕ) := by
    have hl := hbound N (x N ω) (p N).1 (p N).1.property
      (fun j=>((p N).2 j:ℂ)) (fun j=>((p N).2 j).property)
    have hnp : ((N:ℝ)+1)^(n+3)≤(2*(N:ℝ))^(n+3) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h := pow_le_pow_left₀ (norm_nonneg (L ω))
      (hl.trans (mul_le_mul_of_nonneg_left hnp hC)) 2
    convert h using 1 <;> ring
  have hi : Integrable (fun ω=>‖L ω‖^2) μ := by
    apply (integrable_const ((C^2*2^(2*(n+3)))*(N:ℝ)^(2*(n+3):ℕ))).mono'
      (hm.norm.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall (fun ω=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖L ω‖)]
      exact hb ω)
  refine ⟨hm,hi,?_⟩
  exact (integral_mono hi (integrable_const _) hb).trans_eq (by simp)

end PolynomialWigner
