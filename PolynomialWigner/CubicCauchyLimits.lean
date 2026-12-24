import PolynomialWigner.CubicCauchyRecovery

/-! Dominated microscopic pole profiles prove the full-diagonal cubic and
pair-derivative limits, with the exact pi/2 residue normalization. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexConjugate CompactlySupported
namespace PolynomialWigner
set_option maxHeartbeats 1400000

 theorem norm_inv_real_add_I_sq (u : ℝ) :
    ‖((u:ℂ)+Complex.I)⁻¹‖^2=(1+u^2)⁻¹ := by
  rw [Complex.sq_norm,Complex.normSq_inv]
  congr 1
  simp [Complex.normSq_apply,pow_two,add_comm]

 theorem cubic_profile_diagonal (c u : ℝ) :
    ((-((1+c^2:ℝ):ℂ)*((u:ℂ)+Complex.I)⁻¹)*
      conj (-((1+c^2:ℝ):ℂ)*((u:ℂ)+Complex.I)⁻¹)).re*((1+c^2)/(1+u^2))=
      (1+c^2)^3*((1+u^2)⁻¹)^2 := by
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_mul,Complex.normSq_neg,
    Complex.normSq_ofReal,Complex.normSq_inv]
  have hn : Complex.normSq ((u:ℂ)+Complex.I)=1+u^2 := by
    simp [Complex.normSq_apply,pow_two,add_comm]
  rw [hn]
  ring

 theorem tendsto_cubicCauchyProfile (f : ℝ →C_c ℝ) (a b c u : ℝ) :
    Tendsto (fun n:ℕ=>f (c+atomRecoveryHeight n*u)*
      (scaledCauchyProfile (atomRecoveryHeight n) c u a*
        conj (scaledCauchyProfile (atomRecoveryHeight n) c u b)).re*((1+c^2)/(1+u^2)))
      atTop (𝓝 ((if a=c ∧ b=c then f c*(1+c^2)^3 else 0)*((1+u^2)⁻¹)^2)) := by
  have hf : Tendsto (fun n:ℕ=>f (c+atomRecoveryHeight n*u)) atTop (𝓝 (f c)) :=
    f.continuous.continuousAt.tendsto.comp (by
      simpa only [mul_zero,zero_mul,add_zero] using
        (tendsto_const_nhds (x:=c)).add (tendsto_atomRecoveryHeight.mul_const u))
  have ha := tendsto_scaled_weightedCauchyKernel_profile a c u
  have hb := tendsto_scaled_weightedCauchyKernel_profile b c u
  have h := (hf.mul (Complex.continuous_re.tendsto _ |>.comp
    (ha.mul (Complex.continuous_conj.tendsto _ |>.comp hb)))).mul_const ((1+c^2)/(1+u^2))
  convert h using 1
  by_cases hac : a=c <;> by_cases hbc : b=c <;> simp only [hac,hbc,if_true,if_false,
    and_true,and_false,false_and,zero_mul,mul_zero,map_zero,Complex.zero_re]
  · congr 1
    linear_combination -(f c)*(cubic_profile_diagonal c u)

 theorem tendsto_weightedCauchyCubicIntegral (f : ℝ →C_c ℝ) (a b c : ℝ) :
    Tendsto (fun n:ℕ=>weightedCauchyCubicIntegral f (atomRecoveryHeight n) a b c) atTop
      (𝓝 ((Real.pi/2)*(if a=c ∧ b=c then
        f c/(nevanlinnaWeight a*nevanlinnaWeight b*nevanlinnaWeight c) else 0))) := by
  obtain ⟨B,hB,hb⟩ := exists_scaled_weightedCauchyKernel_bound f
  obtain ⟨A,hA⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hA0 : 0≤A := (norm_nonneg (f 0)).trans (hA 0)
  let H : ℕ → ℝ → ℝ := fun n u=>f (c+atomRecoveryHeight n*u)*
    (scaledCauchyProfile (atomRecoveryHeight n) c u a*
      conj (scaledCauchyProfile (atomRecoveryHeight n) c u b)).re*((1+c^2)/(1+u^2))
  have hmeas (n : ℕ) : AEStronglyMeasurable (H n) volume := by
    apply Continuous.aestronglyMeasurable
    exact ((f.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
      (Complex.continuous_re.comp ((continuous_scaledCauchyProfile (atomRecoveryHeight_pos n).ne' c a).mul
        (Complex.continuous_conj.comp (continuous_scaledCauchyProfile (atomRecoveryHeight_pos n).ne' c b))))).mul
      (continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun u=>by positivity))
  have hbound (n : ℕ) : ∀ᵐu:ℝ,‖H n u‖≤(A*B^2*(1+c^2))*((1+u^2)⁻¹) := by
    apply Eventually.of_forall
    intro u
    by_cases hx : f (c+atomRecoveryHeight n*u)=0
    · simp only [H,hx,zero_mul,norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hA0 (sq_nonneg B)) (by positivity)) (by positivity)
    have ha' := hb (c+atomRecoveryHeight n*u) a (atomRecoveryHeight n)
      (atomRecoveryHeight_pos n) (atomRecoveryHeight_le_one n) hx
    have hb' := hb (c+atomRecoveryHeight n*u) b (atomRecoveryHeight n)
      (atomRecoveryHeight_pos n) (atomRecoveryHeight_le_one n) hx
    have hprod : |(scaledCauchyProfile (atomRecoveryHeight n) c u a*
      conj (scaledCauchyProfile (atomRecoveryHeight n) c u b)).re|≤B^2 := by
      calc
        _≤‖scaledCauchyProfile (atomRecoveryHeight n) c u a*
          conj (scaledCauchyProfile (atomRecoveryHeight n) c u b)‖ := Complex.abs_re_le_norm _
        _=‖scaledCauchyProfile (atomRecoveryHeight n) c u a‖*
          ‖scaledCauchyProfile (atomRecoveryHeight n) c u b‖ := by rw [norm_mul,RCLike.norm_conj]
        _≤B*B := mul_le_mul ha' hb' (norm_nonneg _) hB
        _=B^2 := by ring
    dsimp only [H]
    simp only [norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤(1+c^2)/(1+u^2))]
    calc
      _≤(A*B^2)*((1+c^2)/(1+u^2)) := mul_le_mul_of_nonneg_right
        (mul_le_mul (hA _) hprod (abs_nonneg _) hA0) (by positivity)
      _=_ := by ring
  have hlim := tendsto_integral_of_dominated_convergence
    (bound:=fun u:ℝ=>(A*B^2*(1+c^2))*((1+u^2)⁻¹)) hmeas
    (integrable_inv_one_add_sq.const_mul _) hbound
    (Eventually.of_forall (fun u=>tendsto_cubicCauchyProfile f a b c u))
  have he : (∫u:ℝ,(if a=c ∧ b=c then f c*(1+c^2)^3 else 0)*((1+u^2)⁻¹)^2)=
      (Real.pi/2)*(if a=c ∧ b=c then f c/(nevanlinnaWeight a*nevanlinnaWeight b*nevanlinnaWeight c) else 0) := by
    rw [integral_const_mul,integral_inv_one_add_sq_squared]
    by_cases hh : a=c ∧ b=c
    · rcases hh with ⟨rfl,rfl⟩
      simp only [if_pos (and_self_iff.mpr rfl),nevanlinnaWeight]
      field_simp
      <;> ring
    · simp [hh]
  rw [he] at hlim
  apply hlim.congr
  intro n
  exact (weightedCauchyCubicIntegral_profile f (atomRecoveryHeight_pos n) a b c).symm

theorem derivative_profile_diagonal (a u : ℝ) :
    (((1+a^2:ℝ):ℂ)*((u:ℂ)+Complex.I)⁻¹^2*
      conj (-((1+a^2:ℝ):ℂ)*((u:ℂ)+Complex.I)⁻¹)).im=
      (1+a^2)^2*((1+u^2)⁻¹)^2 := by
  let v : ℂ := ((u:ℂ)+Complex.I)⁻¹
  let A : ℂ := ((1+a^2:ℝ):ℂ)
  have he : A*v^2*conj (-A*v)= -A^2*(v*conj v)*v := by
    dsimp [A]
    simp only [map_mul,map_neg,Complex.conj_ofReal]
    ring
  change (A*v^2*conj (-A*v)).im=_
  rw [he,Complex.mul_conj]
  have hn : Complex.normSq ((u:ℂ)+Complex.I)=1+u^2 := by
    simp [Complex.normSq_apply,pow_two,add_comm]
  simp only [A,v,Complex.normSq_inv,hn,←Complex.ofReal_pow,Complex.mul_im,
    Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,zero_sub,add_zero,zero_add,neg_zero,Complex.inv_im,
    Complex.add_im,Complex.I_im]
  ring


 theorem tendsto_derivativeCauchyProfile (f : ℝ →C_c ℝ) (a b u : ℝ) :
    Tendsto (fun n:ℕ=>f (a+atomRecoveryHeight n*u)*
      (((1+a^2:ℝ):ℂ)*((u:ℂ)+Complex.I)⁻¹^2*
        conj (scaledCauchyProfile (atomRecoveryHeight n) a u b)).im)
      atTop (𝓝 ((if a=b then f a*(1+a^2)^2 else 0)*((1+u^2)⁻¹)^2)) := by
  have hf : Tendsto (fun n:ℕ=>f (a+atomRecoveryHeight n*u)) atTop (𝓝 (f a)) :=
    f.continuous.continuousAt.tendsto.comp (by
      simpa only [zero_mul,add_zero] using
        (tendsto_const_nhds (x:=a)).add (tendsto_atomRecoveryHeight.mul_const u))
  have hb := tendsto_scaled_weightedCauchyKernel_profile b a u
  have h := hf.mul (Complex.continuous_im.tendsto _ |>.comp
    ((Complex.continuous_conj.tendsto _ |>.comp hb).const_mul
      (((1+a^2:ℝ):ℂ)*((u:ℂ)+Complex.I)⁻¹^2)))
  convert h using 1
  by_cases hab : a=b
  · simp only [hab,if_true,derivative_profile_diagonal]
    congr 1
    ring
  · simp only [hab,Ne.symm hab,if_false,map_zero,mul_zero,zero_mul,Complex.zero_im]

 theorem tendsto_weightedCauchyDerivativePairIntegral (f : ℝ →C_c ℝ) (a b : ℝ) :
    Tendsto (fun n:ℕ=>weightedCauchyDerivativePairIntegral f (atomRecoveryHeight n) a b) atTop
      (𝓝 ((Real.pi/2)*(if a=b then f a/(nevanlinnaWeight a*nevanlinnaWeight b) else 0))) := by
  obtain ⟨B,hB,hb⟩ := exists_scaled_weightedCauchyKernel_bound f
  obtain ⟨A,hA⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hA0 : 0≤A := (norm_nonneg (f 0)).trans (hA 0)
  let H : ℕ → ℝ → ℝ := fun n u=>f (a+atomRecoveryHeight n*u)*
    (((1+a^2:ℝ):ℂ)*((u:ℂ)+Complex.I)⁻¹^2*
      conj (scaledCauchyProfile (atomRecoveryHeight n) a u b)).im
  have hu (u:ℝ) : (u:ℂ)+Complex.I≠0 := by
    intro h
    have hh := congrArg Complex.im h
    simpa using hh
  have hmeas (n : ℕ) : AEStronglyMeasurable (H n) volume := by
    apply Continuous.aestronglyMeasurable
    exact (f.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
      (Complex.continuous_im.comp ((continuous_const.mul
        (((Complex.continuous_ofReal.add continuous_const).inv₀ hu).pow 2)).mul
          (Complex.continuous_conj.comp (continuous_scaledCauchyProfile (atomRecoveryHeight_pos n).ne' a b))))
  have hbound (n : ℕ) : ∀ᵐu:ℝ,‖H n u‖≤(A*B*(1+a^2))*((1+u^2)⁻¹) := by
    apply Eventually.of_forall
    intro u
    by_cases hx : f (a+atomRecoveryHeight n*u)=0
    · simp only [H,hx,zero_mul,norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hA0 hB) (by positivity)) (by positivity)
    have hb' := hb (a+atomRecoveryHeight n*u) b (atomRecoveryHeight n)
      (atomRecoveryHeight_pos n) (atomRecoveryHeight_le_one n) hx
    have hn : ‖((1+a^2:ℝ):ℂ)*((u:ℂ)+Complex.I)⁻¹^2‖=(1+a^2)*(1+u^2)⁻¹ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<1+a^2),
        norm_pow,norm_inv_real_add_I_sq]
    have hi : |(((1+a^2:ℝ):ℂ)*((u:ℂ)+Complex.I)⁻¹^2*
      conj (scaledCauchyProfile (atomRecoveryHeight n) a u b)).im|≤((1+a^2)*(1+u^2)⁻¹)*B := by
      calc
        _≤‖((1+a^2:ℝ):ℂ)*((u:ℂ)+Complex.I)⁻¹^2*
          conj (scaledCauchyProfile (atomRecoveryHeight n) a u b)‖ := Complex.abs_im_le_norm _
        _=‖((1+a^2:ℝ):ℂ)*((u:ℂ)+Complex.I)⁻¹^2‖*
          ‖scaledCauchyProfile (atomRecoveryHeight n) a u b‖ := by rw [norm_mul,RCLike.norm_conj]
        _≤((1+a^2)*(1+u^2)⁻¹)*B := by rw [hn];exact mul_le_mul_of_nonneg_left hb' (by positivity)
    dsimp only [H]
    simp only [norm_mul,Real.norm_eq_abs]
    calc
      _≤A*(((1+a^2)*(1+u^2)⁻¹)*B) := mul_le_mul (hA _) hi (abs_nonneg _) hA0
      _=_ := by ring
  have hlim := tendsto_integral_of_dominated_convergence
    (bound:=fun u:ℝ=>(A*B*(1+a^2))*((1+u^2)⁻¹)) hmeas
    (integrable_inv_one_add_sq.const_mul _) hbound
    (Eventually.of_forall (fun u=>tendsto_derivativeCauchyProfile f a b u))
  have he : (∫u:ℝ,(if a=b then f a*(1+a^2)^2 else 0)*((1+u^2)⁻¹)^2)=
      (Real.pi/2)*(if a=b then f a/(nevanlinnaWeight a*nevanlinnaWeight b) else 0) := by
    rw [integral_const_mul,integral_inv_one_add_sq_squared]
    by_cases hh : a=b
    · subst b
      simp only [if_pos rfl,nevanlinnaWeight]
      field_simp
      <;> ring
    · simp [hh]
  rw [he] at hlim
  apply hlim.congr
  intro n
  exact (weightedCauchyDerivativePairIntegral_profile f (atomRecoveryHeight_pos n) a b).symm

end PolynomialWigner
