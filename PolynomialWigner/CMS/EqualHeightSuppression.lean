import PolynomialWigner.CMS.EqualHeightAsymptotic

/-! Exponential suppression of every competing numerator sign pattern on a
shifted equal-height ray with fixed distinct real parts. -/
noncomputable section
open scoped Topology BigOperators
open Filter
namespace PolynomialWigner.CMS

def realDeltaBound {q : ℕ} (ξ : Fin q → ℝ) (τ : Fin q → Sign) : ℝ :=
  ∏ p ∈ oppositePairs τ, |ξ p.1-ξ p.2|⁻¹

theorem realDeltaBound_nonneg {q : ℕ} (ξ : Fin q → ℝ) (τ : Fin q → Sign) :
    0 ≤ realDeltaBound ξ τ := Finset.prod_nonneg (fun _ _ => inv_nonneg.mpr (abs_nonneg _))

theorem norm_delta_le_realDeltaBound {q : ℕ} (ξ : Fin q → ℝ) (τ : Fin q → Sign)
    (hξ : Function.Injective ξ) (z : Point q) (hre : ∀ j,(z j).re = ξ j) :
    ‖delta τ z‖ ≤ realDeltaBound ξ τ := by
  unfold delta realDeltaBound
  rw [norm_prod]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro p hp
  have hne : ξ p.1-ξ p.2 ≠ 0 := sub_ne_zero.mpr (fun he =>
    (ne_of_lt (Finset.mem_filter.mp hp).2.1) (hξ he))
  have hnorm : |ξ p.1-ξ p.2| ≤ ‖z p.1-z p.2‖ := by
    simpa only [Complex.sub_re,hre] using Complex.abs_re_le_norm (z p.1-z p.2)
  rw [norm_inv]
  exact (inv_le_inv₀ ((abs_pos.mpr hne).trans_le hnorm) (abs_pos.mpr hne)).mpr hnorm

def realCrossBound {q : ℕ} (ξ ζ : Fin q → ℝ) (τ η : Fin q → Sign) : ℝ :=
  ∏ p ∈ crossSamePairs τ η, (|ξ p.1-ζ p.2|+2)

theorem realCrossBound_nonneg {q : ℕ} (ξ ζ : Fin q → ℝ) (τ η : Fin q → Sign) :
    0 ≤ realCrossBound ξ ζ τ η := Finset.prod_nonneg (fun _ _ => by positivity)

theorem norm_crossRaySlope_le {q : ℕ} (ε η : Fin q → Sign) (p : Fin q × Fin q) :
    ‖crossRaySlope ε η p‖ ≤ 2 := by
  cases h1 : ε p.1 <;> cases h2 : η p.2 <;>
    norm_num [crossRaySlope,signValue,h1,h2,norm_mul]

theorem norm_crossSameProduct_equalHeight_le {q : ℕ} (ξ ζ : Fin q → ℝ)
    (ε η τ : Fin q → Sign) {R : ℝ} (hR : 0 ≤ R) :
    ‖crossSameProduct τ η (equalHeightNumerators ξ ε R) (equalHeightDenominators ζ η R)‖ ≤
      realCrossBound ξ ζ τ η*(R+1)^(crossSamePairs τ η).card := by
  unfold crossSameProduct
  rw [norm_prod]
  calc
    _ ≤ ∏ p ∈ crossSamePairs τ η, (|ξ p.1-ζ p.2|+2)*(R+1) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro p _
      rw [equalHeight_cross_sub]
      calc
        _ ≤ ‖(ξ p.1:ℂ)-(ζ p.2:ℂ)‖+‖(R:ℂ)*crossRaySlope ε η p‖ := norm_add_le _ _
        _ = |ξ p.1-ζ p.2|+R*‖crossRaySlope ε η p‖ := by
          rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,norm_mul,
            Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR]
        _ ≤ |ξ p.1-ζ p.2|+R*2 := add_le_add_left
          (mul_le_mul_of_nonneg_left (norm_crossRaySlope_le ε η p) hR) _
        _ ≤ _ := by nlinarith [abs_nonneg (ξ p.1-ζ p.2)]
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const]; rfl

theorem phase_real_coordinates_re {q : ℕ} (ξ : Fin q → ℝ) (τ : Fin q → Sign) :
    (phase τ (fun j => (ξ j:ℂ))).re = 0 := by
  unfold phase
  simp only [Complex.mul_re,Complex.I_re,zero_mul,Complex.I_im,one_mul,Complex.im_sum]
  have h (j : Fin q) : (signValue (τ j)*(ξ j:ℂ)).im = 0 := by
    cases τ j <;> simp [signValue]
  simp only [h,Finset.sum_const_zero,sub_self]

theorem norm_exp_phase_equalHeightRay {q : ℕ} (ξ ζ : Fin q → ℝ)
    (ε η τ : Fin q → Sign) (R : ℝ) :
    ‖Complex.exp (phase τ (fun j => (ξ j:ℂ))+phase η (fun j => (ζ j:ℂ))+
      ((R*(equalHeightRate ε τ-q):ℝ):ℂ))‖ =
        Real.exp (-(q-equalHeightRate ε τ)*R) := by
  rw [Complex.norm_exp]
  simp only [Complex.add_re,phase_real_coordinates_re,Complex.ofReal_re,zero_add]
  congr 1
  ring

theorem norm_originalBranch_equalHeight_le {q : ℕ} (ξ ζ : Fin q → ℝ)
    (ε η τ : Fin q → Sign) (hξζ : Function.Injective (Fin.append ξ ζ))
    {R : ℝ} (hR : 0 ≤ R) :
    ‖originalBranch (n := q) (m := q) (Fin.append τ η) (equalHeightRay ξ ζ ε η R)‖ ≤
      (realDeltaBound ξ τ*realDeltaBound ζ η*realCrossBound ξ ζ τ η)*
        ((R+1)^(crossSamePairs τ η).card*Real.exp (-(q-equalHeightRate ε τ)*R)) := by
  have hξ : Function.Injective ξ := by
    intro i j he
    have hj := hξζ (show Fin.append ξ ζ (Fin.castAdd q i) = Fin.append ξ ζ (Fin.castAdd q j) by simpa only [Fin.append_left] using he)
    exact (Fin.castAdd_injective q q) hj
  have hζ : Function.Injective ζ := by
    intro i j he
    have hj := hξζ (show Fin.append ξ ζ (Fin.natAdd q i) = Fin.append ξ ζ (Fin.natAdd q j) by simpa only [Fin.append_right] using he)
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hj))
  rw [originalBranch_equalHeightRay_formula ξ ζ ε η τ hξζ R]
  simp only [norm_mul,norm_exp_phase_equalHeightRay]
  calc
    _ ≤ Real.exp (-(q-equalHeightRate ε τ)*R)*realDeltaBound ξ τ*realDeltaBound ζ η*
        (realCrossBound ξ ζ τ η*(R+1)^(crossSamePairs τ η).card) := by
      gcongr
      · exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (realDeltaBound_nonneg ξ τ)) (realDeltaBound_nonneg ζ η)
      · exact mul_nonneg (Real.exp_nonneg _) (realDeltaBound_nonneg ξ τ)
      · exact norm_delta_le_realDeltaBound ξ τ hξ _ (equalHeightNumerators_re ξ ε R)
      · exact norm_delta_le_realDeltaBound ζ η hζ _ (equalHeightDenominators_re ζ η R)
      · exact norm_crossSameProduct_equalHeight_le ξ ζ ε η τ hR
    _ = _ := by ring

theorem tendsto_one_add_pow_mul_exp_neg (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun R : ℝ => (R+1)^n*Real.exp (-c*R)) atTop (nhds 0) := by
  have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) c hc
  simp only [Real.rpow_natCast] at hbase
  have hplus : Tendsto (fun R : ℝ => R+1) atTop atTop :=
    tendsto_atTop_mono (fun R => by dsimp; linarith) tendsto_id
  have h := (hbase.comp hplus).const_mul (Real.exp c)
  apply (show Tendsto (fun R : ℝ => Real.exp c*((R+1)^n*Real.exp (-c*(R+1)))) atTop (nhds 0) by
    simpa only [mul_zero] using h).congr'
  apply Filter.Eventually.of_forall
  intro R
  dsimp only
  rw [show -c*R = c+(-c*(R+1)) by ring,Real.exp_add]
  ring

/-- Competing numerator signs are exponentially suppressed even before any
polynomial normalization. The real offsets prevent collisions uniformly. -/
theorem tendsto_equalHeight_competing_branch {q : ℕ} (ξ ζ : Fin q → ℝ)
    (ε η τ : Fin q → Sign) (hξζ : Function.Injective (Fin.append ξ ζ)) (hne : τ ≠ ε) :
    Tendsto (fun R : ℝ =>
      originalBranch (n := q) (m := q) (Fin.append τ η) (equalHeightRay ξ ζ ε η R))
      atTop (nhds (0:ℂ)) := by
  have hdecay := (tendsto_one_add_pow_mul_exp_neg (crossSamePairs τ η).card
    (sub_pos.mpr (equalHeightRate_lt ε τ hne))).const_mul
      (realDeltaBound ξ τ*realDeltaBound ζ η*realCrossBound ξ ζ τ η)
  apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hdecay)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  exact norm_originalBranch_equalHeight_le ξ ζ ε η τ hξζ hR

end PolynomialWigner.CMS
