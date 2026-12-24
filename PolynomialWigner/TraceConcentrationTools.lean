import PolynomialWigner.StochasticFiniteAlgebra

/-! High-moment decay gives overwhelming convergence of normalized traces. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace PolynomialWigner
set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The natural scale of the elementary centered-trace moment bound. -/
def traceFluctuationScale (N : ℕ) : ℝ := (Real.sqrt (N:ℝ))⁻¹

lemma traceFluctuationScale_pos : ∀ᶠ N : ℕ in atTop,0<traceFluctuationScale N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast (show 0<N by omega)))

/-- Arbitrary even moments of size N^(-q) give fluctuation size N^(-1/2). -/
theorem traceFluctuation_stochasticallyDominated (F : ℕ → Ω → ℂ)
    (hi : ∀N q,Integrable (fun ω=>‖F N ω‖^(2*q)) μ)
    (hm : ∀q,∃C:ℝ,0≤C ∧ ∀N,0<N →
      (∫ω,‖F N ω‖^(2*q) ∂μ)≤C*(N:ℝ)⁻¹^q) :
    StochasticallyDominated μ (fun N ω=>‖F N ω‖) traceFluctuationScale := by
  apply stochasticallyDominated_of_even_moments _ _ traceFluctuationScale_pos
  intro q
  obtain ⟨C,hC,hm⟩ := hm q
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : 0<N := by omega
  have hNpos : (0:ℝ)<N := by exact_mod_cast hN0
  have he (ω : Ω) : |‖F N ω‖/traceFluctuationScale N|^(2*q)=
      (N:ℝ)^q*‖F N ω‖^(2*q) := by
    simp only [traceFluctuationScale,div_inv_eq_mul,abs_mul,abs_norm,
      abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,pow_mul,Real.sq_sqrt (Nat.cast_nonneg N)]
    ring
  simp_rw [he]
  refine ⟨(hi N q).const_mul _,?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (hm N hN0) (pow_nonneg hNpos.le q)).trans_eq
  rw [←mul_assoc,mul_comm ((N:ℝ)^q) C,mul_assoc,←mul_pow,mul_inv_cancel₀ hNpos.ne',one_pow,mul_one]

/-- At every fixed tolerance the fluctuation scale is negligible, with any
prescribed polynomial bound on the exceptional probability. -/
theorem eventually_measure_norm_gt_of_traceFluctuation
    {F : ℕ → Ω → ℂ}
    (hF : StochasticallyDominated μ (fun N ω=>‖F N ω‖) traceFluctuationScale)
    {ε D : ℝ} (hε : 0<ε) (hD : 0<D) :
    ∀ᶠ N : ℕ in atTop, μ {ω|ε<‖F N ω‖}≤ENNReal.ofReal ((N:ℝ)^(-D)) := by
  have hlim : Tendsto (fun N : ℕ=>(N:ℝ)^(1/4:ℝ)*traceFluctuationScale N) atTop (𝓝 0) := by
    have hl := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
    apply hl.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    rw [traceFluctuationScale,Real.sqrt_eq_rpow,←Real.rpow_neg hp.le,←Real.rpow_add hp]
    norm_num
  filter_upwards [hF.2 (1/4) D (by norm_num) hD,hlim.eventually (gt_mem_nhds hε)] with N hN hsmall
  apply (measure_mono ?_).trans hN
  intro ω hω
  simpa only [abs_of_nonneg (norm_nonneg _)] using hsmall.trans hω

/-- Adding an actually convergent deterministic mean retains overwhelming
convergence at every fixed tolerance. No rate for the mean is assumed. -/
theorem eventually_measure_norm_sub_limit_gt
    {F : ℕ → Ω → ℂ} {m : ℕ → ℂ} {L : ℂ}
    (hF : StochasticallyDominated μ (fun N ω=>‖F N ω-m N‖) traceFluctuationScale)
    (hm : Tendsto m atTop (𝓝 L)) {ε D : ℝ} (hε : 0<ε) (hD : 0<D) :
    ∀ᶠ N : ℕ in atTop,μ {ω|ε<‖F N ω-L‖}≤ENNReal.ofReal ((N:ℝ)^(-D)) := by
  have hb := (tendsto_iff_norm_sub_tendsto_zero.mp hm).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [eventually_measure_norm_gt_of_traceFluctuation hF (half_pos hε) hD,hb] with N hN hmean
  apply (measure_mono ?_).trans hN
  intro ω hω
  change ε<‖F N ω-L‖ at hω
  have ht := norm_add_le (F N ω-m N) (m N-L)
  rw [sub_add_sub_cancel] at ht
  change ε/2<‖F N ω-m N‖
  linarith

/-- A fixed finite family can be controlled on one overwhelming event. -/
theorem eventually_measure_exists_norm_sub_gt {ι : Type*} [Fintype ι]
    (F : ι → ℕ → Ω → ℂ) (L : ι → ℂ)
    (hF : ∀i,∀ε D:ℝ,0<ε → 0<D → ∀ᶠ N : ℕ in atTop,
      μ {ω|ε<‖F i N ω-L i‖}≤ENNReal.ofReal ((N:ℝ)^(-D)))
    {ε D : ℝ} (hε : 0<ε) (hD : 0<D) :
    ∀ᶠ N : ℕ in atTop,μ {ω|∃i,ε<‖F i N ω-L i‖}≤ENNReal.ofReal ((N:ℝ)^(-D)) := by
  classical
  have hall : ∀ᶠ N : ℕ in atTop,∀i,μ {ω|ε<‖F i N ω-L i‖}≤
      ENNReal.ofReal ((N:ℝ)^(-(D+1))) :=
    Filter.eventually_all.mpr (fun i=>hF i ε (D+1) hε (by linarith))
  filter_upwards [hall,eventually_ge_atTop (max (Fintype.card ι) 1)] with N hN hn
  have hnpos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hk : (Fintype.card ι:ℝ)≤N := by exact_mod_cast (le_max_left (Fintype.card ι) 1).trans hn
  have hpow : 0≤(N:ℝ)^(-(D+1)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc
    _=μ (⋃i : ι,{ω|ε<‖F i N ω-L i‖}) := by congr 1; ext ω; simp
    _≤∑'i : ι,μ {ω|ε<‖F i N ω-L i‖} := measure_iUnion_le _
    _≤∑'i : ι,ENNReal.ofReal ((N:ℝ)^(-(D+1))) := ENNReal.tsum_le_tsum hN
    _=ENNReal.ofReal ((Fintype.card ι:ℝ)*(N:ℝ)^(-(D+1))) := by
      rw [tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>hpow)]
      simp
    _≤ENNReal.ofReal ((N:ℝ)*(N:ℝ)^(-(D+1))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hk hpow)
    _=ENNReal.ofReal ((N:ℝ)^(-D)) := by
      congr 1
      rw [show -(D+1)=-D-1 by ring,Real.rpow_sub hnpos,Real.rpow_one]
      field_simp

end PolynomialWigner
