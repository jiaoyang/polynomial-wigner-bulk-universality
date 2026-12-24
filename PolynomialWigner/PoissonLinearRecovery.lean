import PolynomialWigner.PoissonSquareExpectation

/-! The lower-degree linear term vanishes in cubic collision recovery, with a
uniform anchor envelope. No linear-drift or simplicity hypothesis is required. -/
noncomputable section
open scoped Topology CompactlySupported
open MeasureTheory Filter
namespace PolynomialWigner
set_option maxHeartbeats 800000

lemma norm_horizontal_nevanlinna_small_height (s : AnchoredCountingState)
    {R y x : ℝ} (hR : 0≤R) (hy : 0<y) (hy1 : y≤1) (hx : |x|≤R) :
    y^2*‖anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      (R+3+(R+1)^2)*y*‖s.val.2‖ := by
  have hz : (((x:ℂ)+(y:ℂ)*Complex.I):ℂ).im≠0 := by simpa using hy.ne'
  have hzn : ‖((x:ℂ)+(y:ℂ)*Complex.I)‖≤R+1 := by
    apply (norm_add_le _ _).trans
    simpa only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one,abs_of_pos hy]
      using add_le_add hx hy1
  have hz2 : ‖1+((x:ℂ)+(y:ℂ)*Complex.I)^2‖≤1+(R+1)^2 := by
    apply (norm_add_le _ _).trans
    simpa only [norm_one,norm_pow] using add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hzn 2) 1
  have h := norm_anchoredNevanlinna_le_anchor s hz
  have him : |(((x:ℂ)+(y:ℂ)*Complex.I):ℂ).im|=y := by simp [hy.le]
  rw [him] at h
  have hb : (1+‖((x:ℂ)+(y:ℂ)*Complex.I)‖+‖1+((x:ℂ)+(y:ℂ)*Complex.I)^2‖/y) ≤
      (R+3+(R+1)^2)/y := by
    apply (add_le_add (add_le_add_left hzn 1) (div_le_div_of_nonneg_right hz2 hy.le)).trans
    apply (le_div_iff₀ hy).mpr
    rw [add_mul,div_mul_cancel₀ _ hy.ne']
    nlinarith
  calc
    _ ≤ y^2*((R+3+(R+1)^2)/y*‖s.val.2‖) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (sq_nonneg _)
    _ = _ := by field_simp; ring

theorem exists_integrated_linear_small_height_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀s:AnchoredCountingState,∀y:ℝ,0<y → y≤1 →
      ‖y^2*(∫x,f x*(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im)‖≤C*y*‖s.val.2‖ := by
  obtain ⟨R,hR⟩ := f.hasCompactSupport.isBounded.exists_norm_le
  let B := |R|+3+(|R|+1)^2
  let C := B*(∫x,‖f x‖)
  have hB : 0≤B := by dsimp [B]; positivity
  have hC : 0≤C := mul_nonneg hB (integral_nonneg fun x=>norm_nonneg (f x))
  refine ⟨C,hC,?_⟩
  intro s y hy hy1
  rw [← integral_const_mul]
  have hfi := (f.continuous.integrable_of_hasCompactSupport (μ:=volume) f.hasCompactSupport).norm
  have hi : Integrable (fun x:ℝ=>‖f x‖*(B*y*‖s.val.2‖)) := hfi.mul_const _
  calc
    _ ≤ ∫x,‖f x‖*(B*y*‖s.val.2‖) := by
      apply norm_integral_le_of_norm_le hi
      apply Eventually.of_forall
      intro x
      by_cases hx : f x=0
      · simp [hx]
      · have hxR₀ : |x|≤R := by simpa only [Real.norm_eq_abs] using hR x (subset_tsupport f hx)
        have hxR : |x|≤|R| := hxR₀.trans (le_abs_self R)
        have hb := norm_horizontal_nevanlinna_small_height s (abs_nonneg R) hy hy1 hxR
        rw [norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
        have him := Complex.abs_im_le_norm (anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I))
        calc
          _ = ‖f x‖*(y^2*|(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im|) := by simp only [Real.norm_eq_abs]; ring
          _ ≤ ‖f x‖*(B*y*‖s.val.2‖) := mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left him (sq_nonneg _)).trans hb) (norm_nonneg _)
    _ = C*y*‖s.val.2‖ := by rw [integral_mul_const]; dsimp [C]; ring

theorem tendsto_integrated_linear_recovery (s : AnchoredCountingState) (f : ℝ →C_c ℝ) :
    Tendsto (fun n:ℕ=>atomRecoveryHeight n^2*(∫x,f x*(anchoredNevanlinna s
      ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I)).im)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := exists_integrated_linear_small_height_bound f
  have hy (n:ℕ) : atomRecoveryHeight n≤1 := by
    dsimp [atomRecoveryHeight]
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  apply squeeze_zero_norm (fun n=>hb s _ (atomRecoveryHeight_pos n) (hy n))
  simpa using (tendsto_atomRecoveryHeight.const_mul C).mul_const ‖s.val.2‖

theorem exists_integrated_linear_anchor_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀s:AnchoredCountingState,∀n:ℕ,
      ‖atomRecoveryHeight n^2*(∫x,f x*(anchoredNevanlinna s
        ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I)).im)‖≤C*‖s.val.2‖ := by
  obtain ⟨C,hC,hb⟩ := exists_integrated_linear_small_height_bound f
  refine ⟨C,hC,?_⟩
  intro s n
  have hy : atomRecoveryHeight n≤1 := by
    dsimp [atomRecoveryHeight]
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact (hb s _ (atomRecoveryHeight_pos n) hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hy) (norm_nonneg _))

end PolynomialWigner
