import PolynomialWigner.RealPowerCounting
import PolynomialWigner.MicroscopicReciprocalFamily
import PolynomialWigner.SpectralWindowDenominators
import PolynomialWigner.StochasticContractionBudget

/-! The real-exponent form of (3.7). A deterministic imaginary-gap bound
compares every real power q≥1 with the actual absolute reciprocal sum.
The latter is derived from the scalar local-law/count event. -/
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace PolynomialWigner

 theorem real_power_le_bound_mul {a M q : ℝ} (ha : 0≤a) (haM : a≤M) (hq : 1≤q) :
    a^q≤M^(q-1)*a := by
  by_cases hz : a=0
  · subst a
    simp [Real.zero_rpow (show q≠0 by linarith)]
  · have hap : 0<a := lt_of_le_of_ne ha (Ne.symm hz)
    have he : a^q=a^(q-1)*a := by
      calc
        a^q=a^((q-1)+1) := by congr 1; ring
        _=a^(q-1)*a := by rw [Real.rpow_add hap,Real.rpow_one]
    rw [he]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha haM (by linarith)) ha

 theorem sum_real_power_le_bound_mul_sum {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (M q : ℝ) (hf : ∀i,0≤f i) (hM : ∀i,f i≤M) (hq : 1≤q) :
    (∑i,(f i)^q)≤M^(q-1)*∑i,f i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=>real_power_le_bound_mul (hf i) (hM i) hq)

/-- The sum with each physical reciprocal normalized by N before taking a
real power. -/
def normalizedRealReciprocalPowerSum {N : ℕ} (x : Fin N → ℝ) (z : ℂ) (q : ℝ) : ℝ :=
  ∑i,(‖((x i:ℂ)-z)⁻¹‖/(N:ℝ))^q

 theorem normalizedRealReciprocalPowerSum_nonneg {N : ℕ}
    (x : Fin N → ℝ) (z : ℂ) (q : ℝ) : 0≤normalizedRealReciprocalPowerSum x z q := by
  apply Finset.sum_nonneg
  intro i _
  exact Real.rpow_nonneg (by positivity) _

 theorem sum_norm_reciprocal_rpow_eq_normalized {N : ℕ} (hN : N≠0)
    (x : Fin N → ℝ) (z : ℂ) (q : ℝ) :
    (∑i,‖((x i:ℂ)-z)⁻¹‖^q)=(N:ℝ)^q*normalizedRealReciprocalPowerSum x z q := by
  have hn : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  unfold normalizedRealReciprocalPowerSum
  simp_rw [Real.div_rpow (norm_nonneg _) hn.le]
  rw [←Finset.sum_div]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hn q)]

 theorem normalizedRealReciprocalPowerSum_le_first {N : ℕ} (hN : N≠0)
    (x : Fin N → ℝ) (E σ m : ℝ) (hσ : 0<σ) (hm : 0<m)
    (w : ℂ) (hw : m≤|w.im|) (q : ℝ) (hq : 1≤q) :
    normalizedRealReciprocalPowerSum x (spectralParameter N E σ w) q≤
      (σ/m)^(q-1)*normalizedReciprocalSum x (spectralParameter N E σ w) := by
  have hwi : w.im≠0 := abs_pos.mp (hm.trans_le hw)
  have hi (i : Fin N) : ‖((x i:ℂ)-spectralParameter N E σ w)⁻¹‖/(N:ℝ)≤σ/m := by
    have hh := normalized_microscopic_reciprocal_bound x E σ hN hσ.ne' w hwi i
    rw [norm_mul,norm_inv,Complex.norm_natCast,abs_of_pos hσ] at hh
    have he : (N:ℝ)⁻¹*‖((x i:ℂ)-spectralParameter N E σ w)⁻¹‖=
        ‖((x i:ℂ)-spectralParameter N E σ w)⁻¹‖/(N:ℝ) := by ring
    rw [he] at hh
    exact hh.trans (div_le_div_of_nonneg_left hσ.le hm hw)
  apply (sum_real_power_le_bound_mul_sum
    (fun i=>‖((x i:ℂ)-spectralParameter N E σ w)⁻¹‖/(N:ℝ)) (σ/m) q
      (fun _=>by positivity) hi hq).trans_eq
  rw [←Finset.sum_div]
  unfold normalizedReciprocalSum
  ring

 theorem normalizedRealReciprocalPowerSum_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : (N : ℕ) → Ω → Fin N → ℝ) (E σ m q : ℝ)
    (hσ : 0<σ) (hm : 0<m) (hq : 1≤q) (w : ℕ → ℂ)
    (hw : ∀ᶠ N : ℕ in atTop,m≤|(w N).im|)
    (hfirst : StochasticallyDominated μ
      (fun N ω=>normalizedReciprocalSum (x N ω) (spectralParameter N E σ (w N))) (fun _=>1)) :
    StochasticallyDominated μ
      (fun N ω=>normalizedRealReciprocalPowerSum (x N ω) (spectralParameter N E σ (w N)) q)
      (fun _=>1) := by
  apply (hfirst.const_mul ((σ/m)^(q-1))).mono _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [hw,eventually_ge_atTop 1] with N hwN hN
  intro ω
  rw [abs_of_nonneg (normalizedRealReciprocalPowerSum_nonneg _ _ _)]
  exact (normalizedRealReciprocalPowerSum_le_first (by omega) (x N ω) E σ m hσ hm
    (w N) hwN q hq).trans (le_abs_self _)

/-- The unnormalized real-q microscopic sum has precisely the scale N^q. -/
theorem microscopic_real_reciprocal_power_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : (N : ℕ) → Ω → Fin N → ℝ) (E σ m q : ℝ)
    (hσ : 0<σ) (hm : 0<m) (hq : 1≤q) (w : ℕ → ℂ)
    (hw : ∀ᶠ N : ℕ in atTop,m≤|(w N).im|)
    (hfirst : StochasticallyDominated μ
      (fun N ω=>normalizedReciprocalSum (x N ω) (spectralParameter N E σ (w N))) (fun _=>1)) :
    StochasticallyDominated μ
      (fun N ω=>∑i,‖((x N ω i:ℂ)-spectralParameter N E σ (w N))⁻¹‖^q)
      (fun N=>(N:ℝ)^q) := by
  have hh := (stochasticallyDominated_nat_rpow (μ:=μ) q).mul
    (normalizedRealReciprocalPowerSum_stochasticallyDominated x E σ m q hσ hm hq w hw hfirst)
  simp only [mul_one] at hh
  apply hh.mono _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro ω
  rw [sum_norm_reciprocal_rpow_eq_normalized (by omega)]

/-- Equation (3.7) for every real q≥1, derived from the actual scalar counting
budget and a polynomial spectral diameter, uniformly over compact parameter
sequences in either half-plane. -/
theorem microscopic_real_reciprocal_power_of_counts
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : (N : ℕ) → Ω → Fin N → ℝ) (E σ R m q : ℝ)
    (hσ : 0<σ) (hR : 0≤R) (hm : 0<m) (hq : 1≤q) (w : ℕ → ℂ)
    (hw : ∀ᶠ N : ℕ in atTop,‖w N‖≤R ∧ m≤|(w N).im|)
    (B : ℕ) (Count : ℕ → Ω → ℝ) (hCount : StochasticallyDominated μ Count (fun _=>1))
    (G : ℕ → Set Ω)
    (hG : ∀D : ℝ,0<D → ∀ᶠ N : ℕ in atTop,μ (G N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hdiam : ∀ᶠ N : ℕ in atTop,∀ω∈G N,∀i,|x N ω i-E|≤(N:ℝ)^B)
    (hcount : ∀ᶠ N : ℕ in atTop,∀ω∈G N,∀v,1/(N:ℝ)≤v →
      particleCount (x N ω) (E-v) (E+v)≤(N:ℝ)*|Count N ω| *v) :
    StochasticallyDominated μ
      (fun N ω=>∑i,‖((x N ω i:ℂ)-spectralParameter N E σ (w N))⁻¹‖^q)
      (fun N=>(N:ℝ)^q) := by
  apply microscopic_real_reciprocal_power_stochasticallyDominated x E σ m q hσ hm hq w
    (hw.mono fun _ h=>h.2)
  apply normalizedReciprocalSum_stochasticallyDominated_of_counts x E
    (fun N=>spectralParameter N E σ (w N)) (fun N=>2*(R/σ+1)/(N:ℝ))
    B 1 (2*(R+σ)/m) (by norm_num) (by positivity) Count hCount G hG _ hdiam hcount
  filter_upwards [hw,eventually_ge_atTop 1] with N hwN hN
  exact microscopic_parameter_count_geometry N hN E σ R m hσ hR hm (w N) hwN.1 hwN.2

/-- No count or real-power sum estimate is assumed in this local-law form of
(3.7): the actual scalar Stieltjes event supplies the particle budget. -/
theorem microscopic_real_reciprocal_power_of_stieltjes_event
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : (N : ℕ) → Ω → Fin N → ℝ) (E σ R m q a M : ℝ)
    (hσ : 0<σ) (hR : 0≤R) (hm : 0<m) (hq : 1≤q) (ha : 0<a) (hM : 0≤M)
    (w : ℕ → ℂ) (hw : ∀ᶠ N : ℕ in atTop,‖w N‖≤R ∧ m≤|(w N).im|)
    (Glocal : ℝ → ℕ → Set Ω)
    (hGlocal : ∀δ,0<δ → δ<1 → ∀D : ℝ,0<D → ∀ᶠ N : ℕ in atTop,
      μ (Glocal δ N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hlocal : ∀δ,0<δ → δ<1 → ∀ᶠ N : ℕ in atTop,∀ω∈Glocal δ N,∀η,
      (N:ℝ)^(δ-1)≤η → η≤a →
        (physicalStieltjes (x N ω) ((E:ℂ)+(η:ℂ)*Complex.I)).im≤M)
    (B : ℕ) (G : ℕ → Set Ω)
    (hG : ∀D : ℝ,0<D → ∀ᶠ N : ℕ in atTop,μ (G N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hdiam : ∀ᶠ N : ℕ in atTop,∀ω∈G N,∀i,|x N ω i-E|≤(N:ℝ)^B) :
    StochasticallyDominated μ
      (fun N ω=>∑i,‖((x N ω i:ℂ)-spectralParameter N E σ (w N))⁻¹‖^q)
      (fun N=>(N:ℝ)^q) := by
  apply microscopic_real_reciprocal_power_of_counts x E σ R m q hσ hR hm hq w hw B
    (fun N ω=>particleDensityBudget (x N ω) E)
    (particleDensityBudget_stochasticallyDominated x E a M ha hM Glocal hGlocal hlocal)
    G hG hdiam
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro ω _ v hv
  exact particleCount_le_densityBudget (x N ω) E v (by omega) hv

end PolynomialWigner
