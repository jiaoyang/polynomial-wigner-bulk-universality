import PolynomialWigner.WeightedPoissonPair

/-! Diagonal recovery for a finite weighted measure by genuine Fubini and
bounded dominated convergence. -/
noncomputable section
open scoped Topology CompactlySupported ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
set_option maxHeartbeats 1600000

theorem integrable_weightedPoissonPair_triple (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) {c : ℝ} (hc : 1≤c) :
    Integrable (fun p:ℝ×(ℝ×ℝ)=>weightedPoissonKernel c p.1 p.2.1*
      weightedPoissonKernel c p.1 p.2.2*f p.1) (volume.prod (μ.prod μ)) := by
  obtain ⟨B,hB,hb⟩ := weightedPoissonKernel_bound_on_compact f
  have hc0 : 0<c := lt_of_lt_of_le zero_lt_one hc
  have hi := (f.continuous.integrable_of_hasCompactSupport (μ:=volume) f.hasCompactSupport).norm.mul_prod
    (integrable_const (μ:=μ.prod μ) ((B*c)^2))
  apply hi.mono' ?_ (Eventually.of_forall fun p=>?_)
  · exact ((((continuous_weightedPoissonKernel c).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      ((continuous_weightedPoissonKernel c).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).mul
      (f.continuous.comp continuous_fst)).aestronglyMeasurable
  · dsimp only
    by_cases hx : f p.1=0
    · simp [hx]
    · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
        (weightedPoissonKernel_nonneg hc0.le _ _) (weightedPoissonKernel_nonneg hc0.le _ _))]
      have hm := mul_le_mul (hb c hc p.1 p.2.1 hx) (hb c hc p.1 p.2.2 hx)
        (weightedPoissonKernel_nonneg hc0.le _ _) (mul_nonneg hB hc0.le)
      change weightedPoissonKernel c p.1 p.2.1*weightedPoissonKernel c p.1 p.2.2*‖f p.1‖≤‖f p.1‖*(B*c)^2
      calc
        _ ≤ ((B*c)*(B*c))*‖f p.1‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
        _ = _ := by ring

theorem weightedPoissonPair_measure_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) {c : ℝ} (hc : 1≤c) :
    (c⁻¹*∫x,f x*(∫a,weightedPoissonKernel c x a ∂μ)^2) =
      ∫ab:ℝ×ℝ,weightedPoissonPairIntegral f c ab.1 ab.2 ∂μ.prod μ := by
  have hc0 : 0<c := lt_of_lt_of_le zero_lt_one hc
  have hi := integrable_weightedPoissonPair_triple μ f hc
  calc
    _ = c⁻¹*∫x,∫ab:ℝ×ℝ,weightedPoissonKernel c x ab.1*weightedPoissonKernel c x ab.2*f x ∂μ.prod μ := by
      congr 1
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp only
      rw [integral_mul_const,integral_prod_mul,sq]
      ring
    _ = c⁻¹*∫ab:ℝ×ℝ,(∫x:ℝ,weightedPoissonKernel c x ab.1*weightedPoissonKernel c x ab.2*f x) ∂μ.prod μ := by
      rw [integral_integral_swap hi]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun ab=>(weightedPoissonPairIntegral_eq f c ab.1 ab.2).symm)

theorem tendsto_weightedPoissonPair_measure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) :
    Tendsto (fun n:ℕ=>(((n:ℝ)+1)⁻¹)*∫x,f x*(∫a,weightedPoissonKernel ((n:ℝ)+1) x a ∂μ)^2)
      atTop (𝓝 ((2*Real.pi)⁻¹*(∫ab:ℝ×ℝ,if ab.1=ab.2 then
        f ab.1/(nevanlinnaWeight ab.1*nevanlinnaWeight ab.2) else 0 ∂μ.prod μ))) := by
  obtain ⟨C,hC,hb⟩ := exists_weightedPoissonPairIntegral_bound f
  have hlim := tendsto_integral_of_dominated_convergence (μ:=μ.prod μ)
    (F:=fun n ab=>weightedPoissonPairIntegral f ((n:ℝ)+1) ab.1 ab.2)
    (f:=fun ab=>(2*Real.pi)⁻¹*(if ab.1=ab.2 then
      f ab.1/(nevanlinnaWeight ab.1*nevanlinnaWeight ab.2) else 0))
    (fun _=>C) (fun n=>?_) (integrable_const C)
    (fun n=>Eventually.of_forall fun ab=>hb _ (by linarith [(show (0:ℝ)≤(n:ℝ) by positivity)]) ab.1 ab.2)
    (Eventually.of_forall fun ab=>(tendsto_weightedPoissonPairIntegral f ab.1 ab.2).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  · rw [integral_const_mul] at hlim
    exact hlim.congr (fun n=>(weightedPoissonPair_measure_eq μ f (by linarith [(show (0:ℝ)≤(n:ℝ) by positivity)] : 1≤(n:ℝ)+1)).symm)
  · have hi := (integrable_weightedPoissonPair_triple μ f (show 1≤(n:ℝ)+1 by linarith [(show (0:ℝ)≤(n:ℝ) by positivity)])).integral_prod_right
    convert hi.aestronglyMeasurable.const_mul (((n:ℝ)+1)⁻¹) using 1
    ext ab
    exact weightedPoissonPairIntegral_eq f _ _ _

theorem exists_weightedPoissonSquare_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀(μ:Measure ℝ) [IsFiniteMeasure μ],∀c:ℝ,1≤c →
      ‖c⁻¹*∫x,f x*(∫a,weightedPoissonKernel c x a ∂μ)^2‖≤C*(μ Set.univ).toReal^2 := by
  obtain ⟨C,hC,hb⟩ := exists_weightedPoissonPairIntegral_bound f
  refine ⟨C,hC,?_⟩
  intro μ hμ c hc
  rw [weightedPoissonPair_measure_eq μ f hc]
  have h := norm_integral_le_of_norm_le_const (μ:=μ.prod μ)
    (Eventually.of_forall fun ab:ℝ×ℝ=>hb c hc ab.1 ab.2)
  convert h using 1
  rw [measureReal_def,show (Set.univ:Set (ℝ×ℝ))=Set.univ×ˢSet.univ from Set.univ_prod_univ.symm,
    Measure.prod_prod,ENNReal.toReal_mul]
  ring

end PolynomialWigner
