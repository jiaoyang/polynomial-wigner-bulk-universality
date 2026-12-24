import PolynomialWigner.RealPowerDenominators

/-! Uniform real-q microscopic denominator bounds on the original counting
 event. For q≥2 no spectral diameter or logarithmic loss is needed. -/
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace PolynomialWigner

theorem real_power_le_bound_mul_sq {a M q : ℝ} (ha : 0≤a) (haM : a≤M) (hq : 2≤q) :
    a^q≤M^(q-2)*a^2 := by
  by_cases hz : a=0
  · subst a
    simp [Real.zero_rpow (show q≠0 by linarith)]
  · have hap : 0<a := lt_of_le_of_ne ha (Ne.symm hz)
    calc
      a^q=a^(q-2)*a^2 := by
        rw [←Real.rpow_natCast a 2,←Real.rpow_add hap]
        congr 1
        norm_num
      _≤M^(q-2)*a^2 := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ha haM (by linarith)) (sq_nonneg _)

/-- The budget depends only on the compact parameter rectangle and q. -/
def microscopicRealPowerBudget (σ R m q : ℝ) : ℝ :=
  (σ/m)^(q-2)*(2*(R/σ+1)*σ^2/m^2+16/(2*(R/σ+1)))

theorem microscopicRealPowerBudget_nonneg {σ R m q : ℝ}
    (hσ : 0<σ) (hR : 0≤R) (hm : 0<m) :
    0≤microscopicRealPowerBudget σ R m q := by
  unfold microscopicRealPowerBudget
  positivity

/-- Simultaneous in every spectral parameter in a fixed rectangle, on the
same actual particle-count event. -/
theorem normalizedRealReciprocalPowerSum_le_densityBudget {N : ℕ} (hN : 1≤N)
    (x : Fin N → ℝ) (E σ R m q : ℝ) (hσ : 0<σ) (hR : 0≤R) (hm : 0<m)
    (hq : 2≤q) (w : ℂ) (hw : ‖w‖≤R) (hwi : m≤|w.im|) :
    normalizedRealReciprocalPowerSum x (spectralParameter N E σ w) q≤
      microscopicRealPowerBudget σ R m q*particleDensityBudget x E := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let a : ℝ := 2*(R/σ+1)
  have ha : 0<a := by dsimp [a]; positivity
  have hgeo := microscopic_parameter_count_geometry N hN E σ R m hσ hR hm w hw hwi
  have hsq := sum_norm_reciprocal_sq_le_of_count_bound x E (a/(N:ℝ))
    ((N:ℝ)*particleDensityBudget x E) (spectralParameter N E σ w)
    (div_pos ha hn) (mul_nonneg hn.le (particleDensityBudget_nonneg _ _))
    hgeo.2.1 hgeo.2.2.1 (fun u hu=>by
      simpa only [abs_of_nonneg (particleDensityBudget_nonneg x E)] using
        particleCount_le_densityBudget x E u (by omega : N≠0) (hgeo.1.trans hu))
  have him : |(spectralParameter N E σ w).im|=|w.im|/((N:ℝ)*σ) := by
    rw [spectralParameter_im,abs_div,abs_of_pos (mul_pos hn hσ)]
  have hsq' : (∑i,‖((x i:ℂ)-spectralParameter N E σ w)⁻¹‖^2)≤
      (N:ℝ)^2*particleDensityBudget x E*(a*σ^2/m^2+16/a) := by
    apply hsq.trans
    rw [him]
    have hd : m^2≤|w.im|^2 := pow_le_pow_left₀ hm.le hwi 2
    have he : (N:ℝ)*particleDensityBudget x E*(a/(N:ℝ)) /
        (|w.im|/((N:ℝ)*σ))^2+16*((N:ℝ)*particleDensityBudget x E)/(a/(N:ℝ)) =
        (N:ℝ)^2*particleDensityBudget x E*(a*σ^2/|w.im|^2+16/a) := by
      field_simp [ne_of_gt hn,ne_of_gt ha,ne_of_gt hσ,abs_pos.mp (hm.trans_le hwi)]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm) hd) _)
      (mul_nonneg (sq_nonneg _) (particleDensityBudget_nonneg _ _))
  have hi (i : Fin N) : ‖((x i:ℂ)-spectralParameter N E σ w)⁻¹‖/(N:ℝ)≤σ/m := by
    have hh := normalized_microscopic_reciprocal_bound x E σ (by omega : N≠0)
      hσ.ne' w (abs_pos.mp (hm.trans_le hwi)) i
    rw [norm_mul,norm_inv,Complex.norm_natCast,abs_of_pos hσ] at hh
    rw [inv_mul_eq_div] at hh
    exact hh.trans (div_le_div_of_nonneg_left hσ.le hm hwi)
  have hb : (∑i,(‖((x i:ℂ)-spectralParameter N E σ w)⁻¹‖/(N:ℝ))^2)≤
      particleDensityBudget x E*(a*σ^2/m^2+16/a) := by
    simp_rw [div_pow]
    rw [←Finset.sum_div]
    exact (div_le_div_of_nonneg_right hsq' (sq_nonneg _)).trans_eq (by field_simp; ring)
  calc
    normalizedRealReciprocalPowerSum x (spectralParameter N E σ w) q≤
        (σ/m)^(q-2)*∑i,(‖((x i:ℂ)-spectralParameter N E σ w)⁻¹‖/(N:ℝ))^2 := by
      unfold normalizedRealReciprocalPowerSum
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _=>real_power_le_bound_mul_sq (by positivity) (hi i) hq
    _≤(σ/m)^(q-2)*(particleDensityBudget x E*(a*σ^2/m^2+16/a)) :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (by positivity) _)
    _=microscopicRealPowerBudget σ R m q*particleDensityBudget x E := by
      unfold microscopicRealPowerBudget
      dsimp [a]
      ring

/-- The exceptional set is simultaneous in all w, not merely in a chosen
 deterministic sequence. This is the literal compact-uniform form of (3.7). -/
theorem microscopic_real_reciprocal_power_uniform_of_densityBudget
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : (N : ℕ) → Ω → Fin N → ℝ) (E σ R m q : ℝ)
    (hσ : 0<σ) (hR : 0≤R) (hm : 0<m) (hq : 2≤q)
    (hcount : StochasticallyDominated μ
      (fun N ω=>particleDensityBudget (x N ω) E) (fun _=>1)) :
    ∀ε D : ℝ,0<ε → 0<D → ∀ᶠ N : ℕ in atTop,
      μ {ω | ∃w : ℂ,‖w‖≤R ∧ m≤|w.im| ∧
        (N:ℝ)^ε*(N:ℝ)^q<∑i,‖((x N ω i:ℂ)-spectralParameter N E σ w)⁻¹‖^q}≤
        ENNReal.ofReal ((N:ℝ)^(-D)) := by
  intro ε D hε hD
  have hh := hcount.const_mul (microscopicRealPowerBudget σ R m q)
  filter_upwards [hh.2 ε D hε hD,eventually_ge_atTop 1] with N htail hN
  apply (measure_mono ?_).trans htail
  rintro ω ⟨w,hw,hwi,hbad⟩
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hb := normalizedRealReciprocalPowerSum_le_densityBudget hN (x N ω) E σ R m q
    hσ hR hm hq w hw hwi
  change (N:ℝ)^ε*1 < |microscopicRealPowerBudget σ R m q*particleDensityBudget (x N ω) E|
  rw [mul_one,abs_of_nonneg (mul_nonneg (microscopicRealPowerBudget_nonneg hσ hR hm)
    (particleDensityBudget_nonneg _ _))]
  rw [sum_norm_reciprocal_rpow_eq_normalized (by omega : N≠0)] at hbad
  by_contra hc
  have hb' := hb.trans (le_of_not_gt hc)
  exact (not_lt_of_ge (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb' (Real.rpow_nonneg hn.le q))) hbad

end PolynomialWigner
