import PolynomialWigner.StochasticMoments
import PolynomialWigner.StochasticClosure

/-! Uniform overwhelming events and polynomial rough moments imply sharp
moments at any scale bounded below by a fixed inverse power of the size.
The parameter family may depend on N and need not be finite. -/
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem uniform_norm_moment_of_shifted_overwhelming_event
    {ι : ℕ → Type*} (F : ∀N,ι N→Ω→ℂ) (a : ∀N,ι N→ℝ)
    (G : ℝ→ℕ→Set Ω) (p : ℕ) (hp : 0 < p) (c C b : ℝ) (hC : 0 ≤ C)
    (hrough : ∀ᶠ N : ℕ in atTop,∀j : ι N,Measurable (F N j) ∧
      Integrable (fun ω=>‖F N j ω‖^(2*p)) μ ∧
      (∫ω,‖F N j ω‖^(2*p) ∂μ) ≤ C*((N+1:ℕ):ℝ)^b)
    (hscale : ∀ᶠ N : ℕ in atTop,∀j : ι N,((N+1:ℕ):ℝ)^(-c) ≤ a N j)
    (htail : ∀e s : ℝ,0 < e→0 < s→∀ᶠ N : ℕ in atTop,
      μ (G e N)ᶜ ≤ ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s)))
    (hgood : ∀e : ℝ,0 < e→∀ᶠ N : ℕ in atTop,∀j : ι N,∀ω∈G e N,
      ‖F N j ω‖ ≤ ((N+1:ℕ):ℝ)^e*a N j)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,∀j : ι N,
      (∫ω,‖F N j ω‖^p ∂μ) ≤ ((N+1:ℕ):ℝ)^ε*(a N j)^p := by
  let e := ε/(2*(p:ℝ))
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have he : 0 < e := by dsimp [e]; positivity
  let s := max (b+2*c*(p:ℝ)) 0+1
  have hs : 0 < s := by dsimp [s]; positivity
  have hconstant := (tendsto_add_atTop_nat 1).eventually
    (eventually_constant_le_nat_rpow (1+Real.sqrt C) (ε/2) (by positivity))
  filter_upwards [hrough,hscale,htail e s he hs,hgood e he,hconstant,eventually_ge_atTop 1]
    with N hr ha ht hg hc hN
  intro j
  have hn : (0:ℝ) < (N+1:ℕ) := by positivity
  have hn1 : (1:ℝ) ≤ (N+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have haj : 0 ≤ a N j := (Real.rpow_pos_of_pos hn (-c)).le.trans (ha j)
  have hfj := hr j
  have hmeas : Measurable (fun ω=>‖F N j ω‖^p) := hfj.1.norm.pow_const p
  have hint : Integrable (fun ω=>(‖F N j ω‖^p)^2) μ := by
    simpa only [←pow_mul,Nat.mul_comm p 2] using hfj.2.1
  have hsecond : (∫ω,(‖F N j ω‖^p)^2 ∂μ) ≤ C*((N+1:ℕ):ℝ)^b := by
    simpa only [←pow_mul,Nat.mul_comm p 2] using hfj.2.2
  have hbad : μ {ω | (((N+1:ℕ):ℝ)^e*a N j)^p < |‖F N j ω‖^p|} ≤
      ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s)) := by
    apply (measure_mono ?_).trans ht
    intro ω hω
    change ω∉G e N
    intro hωgood
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hg j ω hωgood) p
    exact (not_lt_of_ge hh) (by simpa only [abs_of_nonneg (pow_nonneg (norm_nonneg _) p)] using hω)
  have hsplit := integral_abs_le_threshold_add_sqrt_tail hmeas hint
    (show 0 ≤ (((N+1:ℕ):ℝ)^e*a N j)^p by positivity) (Real.rpow_nonneg hn.le (-s)) hsecond hbad
  simp only [abs_of_nonneg (pow_nonneg (norm_nonneg _) p)] at hsplit
  have hprod : ((N+1:ℕ):ℝ)^b*((N+1:ℕ):ℝ)^(-s) ≤ (((N+1:ℕ):ℝ)^(-c*(p:ℝ)))^2 := by
    rw [←Real.rpow_add hn,←Real.rpow_mul_natCast hn.le]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    dsimp [s]
    norm_num
    linarith [le_max_left (b+2*c*(p:ℝ)) 0]
  have hroot : Real.sqrt (C*((N+1:ℕ):ℝ)^b)*Real.sqrt (((N+1:ℕ):ℝ)^(-s)) ≤
      Real.sqrt C*(a N j)^p := by
    calc
      _ = Real.sqrt (C*(((N+1:ℕ):ℝ)^b*((N+1:ℕ):ℝ)^(-s))) := by
        rw [←Real.sqrt_mul (mul_nonneg hC (Real.rpow_nonneg hn.le _))]
        congr 1
        ring
      _ ≤ Real.sqrt (C*(((N+1:ℕ):ℝ)^(-c*(p:ℝ)))^2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hprod hC)
      _ = Real.sqrt C*(((N+1:ℕ):ℝ)^(-c))^p := by
        rw [Real.sqrt_mul hC,Real.sqrt_sq (Real.rpow_nonneg hn.le _),Real.rpow_mul_natCast hn.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) (ha j) p) (Real.sqrt_nonneg _)
  have hepow : (((N+1:ℕ):ℝ)^e*a N j)^p=((N+1:ℕ):ℝ)^(ε/2)*(a N j)^p := by
    rw [mul_pow,←Real.rpow_mul_natCast hn.le]
    congr 2
    dsimp [e]
    field_simp
    ring
  have hnε : 1 ≤ ((N+1:ℕ):ℝ)^(ε/2) := Real.one_le_rpow hn1 (by positivity)
  calc
    (∫ω,‖F N j ω‖^p ∂μ) ≤ (((N+1:ℕ):ℝ)^e*a N j)^p+Real.sqrt (C*((N+1:ℕ):ℝ)^b)*Real.sqrt (((N+1:ℕ):ℝ)^(-s)) := hsplit
    _ ≤ (((N+1:ℕ):ℝ)^(ε/2)+Real.sqrt C)*(a N j)^p := by rw [hepow]; nlinarith [hroot]
    _ ≤ ((1+Real.sqrt C)*((N+1:ℕ):ℝ)^(ε/2))*(a N j)^p := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg haj p)
      nlinarith [mul_le_mul_of_nonneg_left hnε (Real.sqrt_nonneg C)]
    _ ≤ (((N+1:ℕ):ℝ)^(ε/2)*((N+1:ℕ):ℝ)^(ε/2))*(a N j)^p := by gcongr
    _ = ((N+1:ℕ):ℝ)^ε*(a N j)^p := by rw [←Real.rpow_add hn]; congr 2; ring

end PolynomialWigner
