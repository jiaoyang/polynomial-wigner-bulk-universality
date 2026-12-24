import PolynomialWigner.OrdinaryCountBudget

/-! Lemma 3.3, equation (3.8), for every real exponent q>1. A finite dyadic
cover and a convergent geometric series derive the tail bound from the actual
cumulative particle counts. No inverse-power estimate is assumed. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner

/-- The constant from summing real-power dyadic annuli. -/
def realPowerTailConstant (q : ℝ) : ℝ := 2/(1-(2:ℝ)^(1-q))

 theorem realPowerTailConstant_pos {q : ℝ} (hq : 1<q) : 0<realPowerTailConstant q := by
  have hr : (2:ℝ)^(1-q)<1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (show 1-q<0 by linarith)
  exact div_pos (by norm_num) (sub_pos.mpr hr)

 theorem inverseRealPowerTail_le_dyadic_counts {N J : ℕ}
    (r : Fin N → ℝ) (t q : ℝ) (ht : 0<t) (hq : 0≤q)
    (hJ : ∀i,r i<(2:ℝ)^J*t) :
    (∑i,if t<r i then 1/(r i)^q else 0)≤
      ∑j∈Finset.range J,radiusCount r ((2:ℝ)^(j+1)*t)/((2:ℝ)^j*t)^q := by
  classical
  have hp (i : Fin N) : (if t<r i then 1/(r i)^q else 0)≤
      ∑j∈Finset.range J,(if r i≤(2:ℝ)^(j+1)*t then 1 else 0)/((2:ℝ)^j*t)^q := by
    have hn (j : ℕ) : 0≤(if r i≤(2:ℝ)^(j+1)*t then 1 else 0)/((2:ℝ)^j*t)^q := by
      split_ifs <;> positivity
    by_cases hi : t<r i
    · rw [if_pos hi]
      obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near
        (show (1:ℝ)≤r i/t by rw [le_div_iff₀ ht]; linarith) (by norm_num : (1:ℝ)<2)
      have hlo : (2:ℝ)^m*t≤r i := (le_div_iff₀ ht).mp hm
      have hhi : r i<(2:ℝ)^(m+1)*t := (div_lt_iff₀ ht).mp hm'
      have hmJ : m<J := by
        by_contra! hh
        have hh' := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hh) ht.le
        linarith [hJ i]
      calc
        1/(r i)^q≤1/((2:ℝ)^m*t)^q := one_div_le_one_div_of_le
          (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hlo hq)
        _=(if r i≤(2:ℝ)^(m+1)*t then 1 else 0)/((2:ℝ)^m*t)^q := by rw [if_pos hhi.le]
        _≤_ := Finset.single_le_sum (fun j _=>hn j) (Finset.mem_range.mpr hmJ)
    · rw [if_neg hi]
      exact Finset.sum_nonneg (fun j _=>hn j)
  apply (Finset.sum_le_sum (fun i _=>hp i)).trans_eq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_div]
  rfl

/-- Exact real-exponent tail bound from linear cumulative counts. The constant
is finite for every q>1, including 1<q<2. -/
theorem inverseRealPowerTail_le_of_count_bound {N : ℕ}
    (r : Fin N → ℝ) (t A q : ℝ) (ht : 0<t) (hA : 0≤A) (hq : 1<q)
    (hcount : ∀u : ℝ,t≤u → radiusCount r u≤A*u) :
    (∑i,if t<r i then 1/(r i)^q else 0)≤realPowerTailConstant q*A*t^(1-q) := by
  classical
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt
    ((∑i,|r i|)/t+1) (by norm_num : (1:ℝ)<2)
  have hJ' (i) : r i<(2:ℝ)^J*t := by
    have hi := Finset.single_le_sum (fun i _=>abs_nonneg (r i)) (Finset.mem_univ i)
    have hd := div_le_div_of_nonneg_right ((le_abs_self (r i)).trans hi) ht.le
    exact (div_lt_iff₀ ht).mp (lt_of_le_of_lt (by linarith : r i/t≤(∑i,|r i|)/t+1) hJ)
  have hr0 : 0≤(2:ℝ)^(1-q) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2:ℝ)^(1-q)<1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (show 1-q<0 by linarith)
  have hterm (j : ℕ) :
      radiusCount r ((2:ℝ)^(j+1)*t)/((2:ℝ)^j*t)^q≤
        (2*A*t^(1-q))*((2:ℝ)^(1-q))^j := by
    have htu : t≤(2:ℝ)^(j+1)*t :=
      le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
    apply (div_le_div_of_nonneg_right (hcount _ htu) (Real.rpow_nonneg (by positivity) _)).trans_eq
    have hpow : ((2:ℝ)^j)^q=((2:ℝ)^q)^j := by
      rw [←Real.rpow_natCast_mul (by norm_num),←Real.rpow_mul_natCast (by norm_num)]
      congr 1
      ring
    rw [Real.mul_rpow (by positivity) ht.le,hpow,Real.rpow_sub ht,Real.rpow_one,
      Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one,div_pow,pow_succ]
    field_simp
    ring
  apply (inverseRealPowerTail_le_dyadic_counts r t q ht (by linarith) hJ').trans
  calc
    (∑j∈Finset.range J,radiusCount r ((2:ℝ)^(j+1)*t)/((2:ℝ)^j*t)^q)≤
        ∑j∈Finset.range J,(2*A*t^(1-q))*((2:ℝ)^(1-q))^j :=
      Finset.sum_le_sum (fun j _=>hterm j)
    _=(2*A*t^(1-q))*∑j∈Finset.range J,((2:ℝ)^(1-q))^j := (Finset.mul_sum ..).symm
    _≤(2*A*t^(1-q))*(1/(1-(2:ℝ)^(1-q))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using geom_sum_Ico_le_of_lt_one hr0 hr1 (m:=0) (n:=J)
    _=realPowerTailConstant q*A*t^(1-q) := by unfold realPowerTailConstant; ring

/-- Local count control suffices: outside the fixed local-law radius only the
trivial total number N of particle labels is used. -/
theorem inverseRealPowerTail_le_of_local_count_bound {N : ℕ}
    (x : Fin N → ℝ) (E t t₀ C q : ℝ) (ht : 0<t) (ht₀ : 0<t₀) (hC : 0≤C) (hq : 1<q)
    (hcount : ∀u : ℝ,t≤u → u≤t₀ → particleCount x (E-u) (E+u)≤C*(N:ℝ)*u) :
    (∑i,if t< |x i-E| then 1/|x i-E|^q else 0)≤
      realPowerTailConstant q*(C*(N:ℝ)+(N:ℝ)/t₀)*t^(1-q) := by
  apply inverseRealPowerTail_le_of_count_bound _ t _ q ht (by positivity) hq
  apply radiusCount_le_all_radii_of_local_bound _ t t₀ _ ht ht₀ (by positivity)
  intro u hu hut
  rw [radiusCount_abs_sub]
  exact hcount u hu hut

/-- Real q>1 version of (3.8) derived directly from the actual averaged
Stieltjes-transform bound, with no tail hypothesis. -/
theorem inverseRealPowerTail_le_of_physicalStieltjes_im_le {N : ℕ} (hN : N≠0)
    (x : Fin N → ℝ) (E t t₀ C q : ℝ) (ht : 0<t) (ht₀ : 0<t₀) (hC : 0≤C) (hq : 1<q)
    (hm : ∀u : ℝ,t≤u → u≤t₀ → 
      (physicalStieltjes x ((E:ℂ)+(u:ℂ)*Complex.I)).im≤C) :
    (∑i,if t< |x i-E| then 1/|x i-E|^q else 0)≤
      realPowerTailConstant q*(2*C*(N:ℝ)+(N:ℝ)/t₀)*t^(1-q) := by
  apply inverseRealPowerTail_le_of_local_count_bound x E t t₀ (2*C) q ht ht₀ (by positivity) hq
  intro u hu hut
  have hh := particleCount_le_of_physicalStieltjes_im_le hN x E u C (ht.trans_le hu) (hm u hu hut)
  nlinarith


/-- The actual normalized particle-label tail in equation (3.8). -/
def normalizedInverseRealPowerTail {N : ℕ} (x : Fin N → ℝ) (E t q : ℝ) : ℝ :=
  (∑i,if t < |x i-E| then 1/|x i-E|^q else 0)/(N:ℝ)

 theorem normalizedInverseRealPowerTail_nonneg {N : ℕ} (x : Fin N → ℝ) (E t q : ℝ) :
    0≤normalizedInverseRealPowerTail x E t q := by
  apply div_nonneg _ (Nat.cast_nonneg N)
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> positivity

/-- A single actual all-radius particle-count budget controls every real-power
tail simultaneously at all cutoffs at least N⁻¹. -/
theorem normalizedInverseRealPowerTail_le_densityBudget {N : ℕ} (hN : N≠0)
    (x : Fin N → ℝ) (E t q : ℝ) (ht : 1/(N:ℝ)≤t) (hq : 1<q) :
    normalizedInverseRealPowerTail x E t q≤
      realPowerTailConstant q*particleDensityBudget x E*t^(1-q) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have htp : 0<t := (one_div_pos.mpr hn).trans_le ht
  have hc : ∀u : ℝ,t≤u → radiusCount (fun i => |x i-E|) u≤
      ((N:ℝ)*|particleDensityBudget x E|)*u := by
    intro u hu
    rw [radiusCount_abs_sub]
    exact particleCount_le_densityBudget x E u hN (ht.trans hu)
  have hb := inverseRealPowerTail_le_of_count_bound (fun i => |x i-E|) t
    ((N:ℝ)*|particleDensityBudget x E|) q htp (by positivity) hq hc
  unfold normalizedInverseRealPowerTail
  apply (div_le_div_of_nonneg_right hb hn.le).trans_eq
  rw [abs_of_nonneg (particleDensityBudget_nonneg x E)]
  field_simp
  ring

/-- Uniform version of (3.8) for every real q>1. The exceptional event is
simultaneous in all cutoffs t≥N⁻¹, hence also on every mesoscopic interval in
the article. -/
theorem normalizedInverseRealPowerTail_uniform_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : (N : ℕ) → Ω → Fin N → ℝ) (E q : ℝ) (hq : 1<q)
    (hcount : StochasticallyDominated μ
      (fun N ω=>particleDensityBudget (x N ω) E) (fun _=>1)) :
    ∀ε D : ℝ,0<ε → 0<D → ∀ᶠ N : ℕ in atTop,
      μ {ω | ∃t : ℝ,1/(N:ℝ)≤t ∧
        (N:ℝ)^ε*t^(1-q)<normalizedInverseRealPowerTail (x N ω) E t q}≤
        ENNReal.ofReal ((N:ℝ)^(-D)) := by
  intro ε D hε hD
  have hb := hcount.const_mul (realPowerTailConstant q)
  filter_upwards [hb.2 ε D hε hD,eventually_ge_atTop 1] with N htail hN
  apply (measure_mono ?_).trans htail
  rintro ω ⟨t,ht,hbad⟩
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have htp : 0<t := (one_div_pos.mpr hn).trans_le ht
  have hc := normalizedInverseRealPowerTail_le_densityBudget (by omega : N≠0)
    (x N ω) E t q ht hq
  change (N:ℝ)^ε*1 < |realPowerTailConstant q*particleDensityBudget (x N ω) E|
  rw [mul_one,abs_of_nonneg (mul_nonneg (realPowerTailConstant_pos hq).le
    (particleDensityBudget_nonneg _ _))]
  by_contra hh
  exact (not_lt_of_ge (hc.trans (mul_le_mul_of_nonneg_right (le_of_not_gt hh)
    (Real.rpow_nonneg htp.le _)))) hbad

/-- Sequence formulation of the same uniform real-exponent estimate. -/
theorem normalizedInverseRealPowerTail_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : (N : ℕ) → Ω → Fin N → ℝ) (E q : ℝ) (hq : 1<q)
    (hcount : StochasticallyDominated μ
      (fun N ω=>particleDensityBudget (x N ω) E) (fun _=>1))
    (t : ℕ → ℝ) (ht : ∀ᶠ N : ℕ in atTop,1/(N:ℝ)≤t N) :
    StochasticallyDominated μ
      (fun N ω=>normalizedInverseRealPowerTail (x N ω) E (t N) q)
      (fun N=>(t N)^(1-q)) := by
  refine ⟨?_,?_⟩
  · filter_upwards [ht,eventually_ge_atTop 1] with N htN hN
    exact Real.rpow_pos_of_pos ((one_div_pos.mpr (by exact_mod_cast hN : (0:ℝ)<N)).trans_le htN) _
  · intro ε D hε hD
    filter_upwards [normalizedInverseRealPowerTail_uniform_stochasticallyDominated x E q hq hcount ε D hε hD,ht]
      with N htail htN
    apply (measure_mono ?_).trans htail
    intro ω hω
    change (N:ℝ)^ε*(t N)^(1-q) < |normalizedInverseRealPowerTail (x N ω) E (t N) q| at hω
    rw [abs_of_nonneg (normalizedInverseRealPowerTail_nonneg _ _ _ _)] at hω
    exact ⟨t N,htN,hω⟩

/-- The real-q tail event is obtained from the ordinary scalar local-law event
itself; no stochastic count or tail estimate remains as an input. -/
theorem normalizedInverseRealPowerTail_uniform_of_stieltjes_event
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : (N : ℕ) → Ω → Fin N → ℝ) (E a M q : ℝ)
    (ha : 0<a) (hM : 0≤M) (hq : 1<q) (G : ℝ → ℕ → Set Ω)
    (hG : ∀δ,0<δ → δ<1 → ∀D : ℝ,0<D → ∀ᶠ N : ℕ in atTop,
      μ (G δ N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hlocal : ∀δ,0<δ → δ<1 → ∀ᶠ N : ℕ in atTop,∀ω∈G δ N,∀η,
      (N:ℝ)^(δ-1)≤η → η≤a →
        (physicalStieltjes (x N ω) ((E:ℂ)+(η:ℂ)*Complex.I)).im≤M) :
    ∀ε D : ℝ,0<ε → 0<D → ∀ᶠ N : ℕ in atTop,
      μ {ω | ∃t : ℝ,1/(N:ℝ)≤t ∧
        (N:ℝ)^ε*t^(1-q)<normalizedInverseRealPowerTail (x N ω) E t q}≤
        ENNReal.ofReal ((N:ℝ)^(-D)) :=
  normalizedInverseRealPowerTail_uniform_stochasticallyDominated x E q hq
    (particleDensityBudget_stochasticallyDominated x E a M ha hM G hG hlocal)

end PolynomialWigner
