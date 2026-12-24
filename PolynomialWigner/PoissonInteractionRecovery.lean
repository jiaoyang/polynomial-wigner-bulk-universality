import PolynomialWigner.PoissonSquareRecovery
import PolynomialWigner.LoopEquations

/-! The linear interaction in the mixed loop recovers the original counting
measure. This computation does not require simplicity. -/
noncomputable section
open scoped Topology CompactlySupported ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
set_option maxHeartbeats 1600000

lemma nevanlinnaWeight_le_one (a : ℝ) : nevanlinnaWeight a ≤ 1 := by
  dsimp [nevanlinnaWeight]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg a])

lemma reciprocal_interaction_conj_im_poisson {c : ℝ} (hc : 0<c) (x a : ℝ) :
    (((a:ℂ)-((x:ℂ)+(c⁻¹:ℝ)*Complex.I))⁻¹ *
      (((a:ℂ)-starRingEnd ℂ ((x:ℂ)+(c⁻¹:ℝ)*Complex.I))⁻¹)^2).im =
      -(Real.pi^2*c)*(poissonKernel c (a-x))^2 := by
  let z : ℂ := (x:ℂ)+(c⁻¹:ℝ)*Complex.I
  have he : ((a:ℂ)-starRingEnd ℂ z)⁻¹=starRingEnd ℂ (((a:ℂ)-z)⁻¹) := by simp
  change ((((a:ℂ)-z)⁻¹)*(((a:ℂ)-starRingEnd ℂ z)⁻¹)^2).im=_
  rw [he,pow_two,←mul_assoc,Complex.mul_conj,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,Complex.conj_im,Complex.normSq_inv,Complex.inv_im]
  have hs : Complex.normSq ((a:ℂ)-z)=(a-x)^2+c⁻¹^2 := by
    dsimp [z,Complex.normSq_apply]
    ring
  rw [hs]
  have him : ((a:ℂ)-z).im= -c⁻¹ := by simp [z]
  rw [him]
  have hd : (a-x)^2+c⁻¹^2≠0 := ne_of_gt (by positivity)
  have hd' : 1+(c*(a-x))^2≠0 := by positivity
  dsimp [poissonKernel,cauchyDensity]
  field_simp [hc.ne',Real.pi_ne_zero,hd,hd']
  ring

lemma anchoredInteraction_conj_im_poisson (s : AnchoredCountingState)
    {c : ℝ} (hc : 0<c) (x : ℝ) :
    (anchoredInteraction s ((x:ℂ)+(c⁻¹:ℝ)*Complex.I)
      (starRingEnd ℂ ((x:ℂ)+(c⁻¹:ℝ)*Complex.I))).im =
      -(Real.pi^2*c)*(∫a,(poissonKernel c (a-x))^2 ∂s.val.1.measure) := by
  have hz : (((x:ℂ)+(c⁻¹:ℝ)*Complex.I):ℂ).im≠0 := by simp [hc.ne']
  have hv : (starRingEnd ℂ ((x:ℂ)+(c⁻¹:ℝ)*Complex.I)).im≠0 := by simpa using neg_ne_zero.mpr hz
  rw [anchoredInteraction_eq_integral s hz hv]
  change RCLike.im (∫a,((a:ℂ)-((x:ℂ)+(c⁻¹:ℝ)*Complex.I))⁻¹ *
    (((a:ℂ)-starRingEnd ℂ ((x:ℂ)+(c⁻¹:ℝ)*Complex.I))⁻¹)^2 ∂s.val.1.measure)=_
  rw [← integral_im (integrable_reciprocal_interaction s hz hv)]
  change (∫a,(((a:ℂ)-((x:ℂ)+(c⁻¹:ℝ)*Complex.I))⁻¹ *
    (((a:ℂ)-starRingEnd ℂ ((x:ℂ)+(c⁻¹:ℝ)*Complex.I))⁻¹)^2).im ∂s.val.1.measure)=_
  simp_rw [reciprocal_interaction_conj_im_poisson hc]
  exact integral_const_mul _ _

lemma weightedCountingStateMeasure_integral_div_weight (s : AnchoredCountingState)
    (g : ℝ → ℝ) :
    (∫a,g a/nevanlinnaWeight a ∂weightedCountingStateMeasure s)=∫a,g a ∂s.val.1.measure := by
  rw [weightedCountingStateMeasure,integral_withDensity_eq_integral_toReal_smul
    continuous_nevanlinnaWeight.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun a=>by
    dsimp only
    rw [ENNReal.toReal_ofReal (nevanlinnaWeight_nonneg a),smul_eq_mul]
    exact mul_div_cancel₀ _ (by dsimp [nevanlinnaWeight]; positivity))

lemma integrable_weightedPoisson_diagonal_pair (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) {c : ℝ} (hc : 1≤c) :
    Integrable (fun p:ℝ×ℝ=>(weightedPoissonKernel c p.1 p.2)^2*
      nevanlinnaWeight p.2*f p.1) (volume.prod μ) := by
  obtain ⟨B,hB,hb⟩ := weightedPoissonKernel_bound_on_compact f
  have hc0 : 0<c := lt_of_lt_of_le zero_lt_one hc
  have hi := (f.continuous.integrable_of_hasCompactSupport (μ:=volume) f.hasCompactSupport).norm.mul_prod
    (integrable_const (μ:=μ) ((B*c)^2))
  apply hi.mono' ?_ (Eventually.of_forall fun p=>?_)
  · exact (((continuous_weightedPoissonKernel c).pow 2).mul
      (continuous_nevanlinnaWeight.comp continuous_snd)).mul
        (f.continuous.comp continuous_fst) |>.aestronglyMeasurable
  · dsimp only
    by_cases hx : f p.1=0
    · simp [hx]
    · rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
        Real.norm_eq_abs,abs_of_nonneg (nevanlinnaWeight_nonneg _)]
      have hm := pow_le_pow_left₀ (weightedPoissonKernel_nonneg hc0.le _ _) (hb c hc p.1 p.2 hx) 2
      calc
        _ ≤ (B*c)^2*1*‖f p.1‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul hm (nevanlinnaWeight_le_one _) (nevanlinnaWeight_nonneg _) (sq_nonneg _)) (norm_nonneg _)
        _ = _ := by change _ = ‖f p.1‖*(B*c)^2; ring

lemma integrated_interaction_eq_weighted_pair (s : AnchoredCountingState)
    (f : ℝ →C_c ℝ) {c : ℝ} (hc : 1≤c) :
    c⁻¹^2*(∫x,f x*(anchoredInteraction s ((x:ℂ)+(c⁻¹:ℝ)*Complex.I)
      (starRingEnd ℂ ((x:ℂ)+(c⁻¹:ℝ)*Complex.I))).im) =
      -Real.pi^2*(∫a,weightedPoissonPairIntegral f c a a*nevanlinnaWeight a
        ∂weightedCountingStateMeasure s) := by
  have hc0 : 0<c := lt_of_lt_of_le zero_lt_one hc
  have hi := integrable_weightedPoisson_diagonal_pair (weightedCountingStateMeasure s) f hc
  have hw (x:ℝ) : (∫a,(poissonKernel c (a-x))^2 ∂s.val.1.measure) =
      ∫a,(weightedPoissonKernel c x a)^2*nevanlinnaWeight a ∂weightedCountingStateMeasure s := by
    rw [← weightedCountingStateMeasure_integral_div_weight s (fun a=>(poissonKernel c (a-x))^2)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun a=>by
      unfold weightedPoissonKernel
      field_simp [show nevanlinnaWeight a≠0 by dsimp [nevanlinnaWeight]; positivity]
      ring)
  simp_rw [anchoredInteraction_conj_im_poisson s hc0,hw]
  have he : (∫x,f x*(-(Real.pi^2*c)*(∫a,(weightedPoissonKernel c x a)^2*
      nevanlinnaWeight a ∂weightedCountingStateMeasure s))) =
      -(Real.pi^2*c)*(∫a,(∫x,(weightedPoissonKernel c x a)^2*nevanlinnaWeight a*f x)
        ∂weightedCountingStateMeasure s) := by
    simp_rw [show ∀x:ℝ,f x*(-(Real.pi^2*c)*(∫a,(weightedPoissonKernel c x a)^2*
      nevanlinnaWeight a ∂weightedCountingStateMeasure s)) =
      -(Real.pi^2*c)*(∫a,(weightedPoissonKernel c x a)^2*nevanlinnaWeight a*f x
        ∂weightedCountingStateMeasure s) by intro x; rw [integral_mul_const]; ring]
    rw [integral_const_mul,integral_integral_swap hi]
  rw [he]
  rw [← integral_const_mul,← integral_const_mul]
  conv_rhs => rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro a
  dsimp only
  rw [weightedPoissonPairIntegral_eq]
  have he' : (∫x,(weightedPoissonKernel c x a)^2*nevanlinnaWeight a*f x) =
      (∫x,weightedPoissonKernel c x a*weightedPoissonKernel c x a*f x)*nevanlinnaWeight a := by
    rw [← integral_mul_const]
    congr 1
    ext x
    ring
  rw [he']
  field_simp
  ring

lemma integrable_weightedPoisson_diagonal_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) {c : ℝ} (hc : 1≤c) :
    Integrable (fun a=>weightedPoissonPairIntegral f c a a*nevanlinnaWeight a) μ := by
  have hi := (integrable_weightedPoisson_diagonal_pair μ f hc).integral_prod_right.const_mul c⁻¹
  convert hi using 1
  ext a
  rw [weightedPoissonPairIntegral_eq,mul_assoc,← integral_mul_const]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x=>by dsimp only; ring)

theorem tendsto_integrated_interaction_recovery (s : AnchoredCountingState)
    (f : ℝ →C_c ℝ) :
    Tendsto (fun n:ℕ=>atomRecoveryHeight n^2*(∫x,f x*(anchoredInteraction s
      ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I)
      (starRingEnd ℂ ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I))).im))
      atTop (𝓝 (-(Real.pi/2)*(∫x,f x ∂s.val.1.measure))) := by
  obtain ⟨C,hC,hb⟩ := exists_weightedPoissonPairIntegral_bound f
  have hlim := tendsto_integral_of_dominated_convergence (μ:=weightedCountingStateMeasure s)
    (F:=fun n a=>weightedPoissonPairIntegral f ((n:ℝ)+1) a a*nevanlinnaWeight a)
    (f:=fun a=>(2*Real.pi)⁻¹*(f a/nevanlinnaWeight a)) (fun _=>C)
    (fun n=>(integrable_weightedPoisson_diagonal_integral _ f (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1≤(n:ℝ)+1)).aestronglyMeasurable)
    (integrable_const C) (fun n=>Eventually.of_forall fun a=>?_)
    (Eventually.of_forall fun a=>?_)
  · have h := hlim.const_mul (-Real.pi^2)
    rw [integral_const_mul,weightedCountingStateMeasure_integral_div_weight] at h
    convert h using 1
    · ext n
      simpa only [atomRecoveryHeight,one_div] using
        integrated_interaction_eq_weighted_pair s f (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1≤(n:ℝ)+1)
    · congr 1
      field_simp
      ring
  · rw [norm_mul,Real.norm_of_nonneg (nevanlinnaWeight_nonneg _)]
    exact (mul_le_mul (hb _ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) a a) (nevanlinnaWeight_le_one a)
      (nevanlinnaWeight_nonneg a) hC).trans_eq (mul_one C)
  · have h := ((tendsto_weightedPoissonPairIntegral f a a).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).mul_const (nevanlinnaWeight a)
    simp only [if_true] at h
    convert h using 1
    have hw : nevanlinnaWeight a≠0 := by dsimp [nevanlinnaWeight]; positivity
    field_simp
    ring

theorem exists_integrated_interaction_anchor_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀s:AnchoredCountingState,∀n:ℕ,
      ‖atomRecoveryHeight n^2*(∫x,f x*(anchoredInteraction s
        ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I)
        (starRingEnd ℂ ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I))).im)‖≤C*‖s.val.2‖ := by
  obtain ⟨C,hC,hb⟩ := exists_weightedPoissonPairIntegral_bound f
  refine ⟨Real.pi^2*C,by positivity,?_⟩
  intro s n
  have hm : (weightedCountingStateMeasure s Set.univ).toReal≤‖s.val.2‖ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (weightedCountingStateMeasure_univ_le s)).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))
  simp only [atomRecoveryHeight,one_div]
  rw [integrated_interaction_eq_weighted_pair s f (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1≤(n:ℝ)+1),
    norm_mul,norm_neg,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hb' (a:ℝ) : ‖weightedPoissonPairIntegral f ((n:ℝ)+1) a a*nevanlinnaWeight a‖≤C := by
    rw [norm_mul,Real.norm_of_nonneg (nevanlinnaWeight_nonneg _)]
    exact (mul_le_mul (hb _ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) a a) (nevanlinnaWeight_le_one a)
      (nevanlinnaWeight_nonneg a) hC).trans_eq (mul_one C)
  have h := norm_integral_le_of_norm_le_const (μ:=weightedCountingStateMeasure s)
    (Eventually.of_forall hb')
  calc
    _ ≤ Real.pi^2*(C*(weightedCountingStateMeasure s Set.univ).toReal) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ ≤ (Real.pi^2*C)*‖s.val.2‖ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (mul_nonneg (sq_nonneg _) hC)

end PolynomialWigner
