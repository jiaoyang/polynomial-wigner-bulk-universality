import PolynomialWigner.MesoscopicCounting
import PolynomialWigner.StochasticArithmetic
import PolynomialWigner.StochasticClosure

/-! Uniform local particle counts from the ordinary scalar resolvent event.
The budget is defined directly from the actual finite counting function. -/
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace PolynomialWigner
variable {N : ℕ}

theorem particleCount_radius_mono (x : Fin N → ℝ) (E : ℝ) {r t : ℝ} (hrt : r≤t) :
    particleCount x (E-r) (E+r)≤particleCount x (E-t) (E+t) := by
  unfold particleCount
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : x i∈Set.Icc (E-r) (E+r)
  · have h' : x i∈Set.Icc (E-t) (E+t) := ⟨by linarith [h.1],by linarith [h.2]⟩
    simp [h,h']
  · simp only [if_neg h]
    split <;> norm_num

/-- The maximal normalized centered count over every radius at least N⁻¹. -/
def particleDensityBudget (x : Fin N → ℝ) (E : ℝ) : ℝ :=
  sSup (Set.range (fun v : {v : ℝ // 1/(N:ℝ)≤v} =>
    particleCount x (E-v) (E+v)/((N:ℝ)*v)))

private theorem particleDensityBudget_range_nonempty (x : Fin N → ℝ) (E : ℝ) :
    (Set.range (fun v : {v : ℝ // 1/(N:ℝ)≤v} =>
      particleCount x (E-v) (E+v)/((N:ℝ)*v))).Nonempty := by
  exact ⟨_,Set.mem_range_self ⟨1/(N:ℝ),le_rfl⟩⟩

private theorem particleDensityBudget_bddAbove (x : Fin N → ℝ) (E : ℝ) :
    BddAbove (Set.range (fun v : {v : ℝ // 1/(N:ℝ)≤v} =>
      particleCount x (E-v) (E+v)/((N:ℝ)*v))) := by
  refine ⟨N,?_⟩
  rintro y ⟨v,rfl⟩
  by_cases hN : N=0
  · subst N
    simp
  · have hn : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hv : 0<(v:ℝ) := (one_div_pos.mpr hn).trans_le v.property
    have hNv : 1≤(N:ℝ)*v := by
      simpa only [mul_comm] using (div_le_iff₀ hn).mp v.property
    apply (div_le_iff₀ (mul_pos hn hv)).mpr
    exact (particleCount_le_card x _ _).trans (by nlinarith)

theorem particleDensityBudget_nonneg (x : Fin N → ℝ) (E : ℝ) :
    0≤particleDensityBudget x E := by
  have hn : 0≤(N:ℝ)*(1/(N:ℝ)) := by positivity
  apply le_trans (div_nonneg (particleCount_nonneg x (E-1/(N:ℝ)) (E+1/(N:ℝ))) hn)
  exact le_csSup (particleDensityBudget_bddAbove x E)
    (Set.mem_range_self (⟨1/(N:ℝ),le_rfl⟩ : {v : ℝ // 1/(N:ℝ)≤v}))

theorem particleDensityBudget_le (x : Fin N → ℝ) (E C : ℝ)
    (hC : ∀v,1/(N:ℝ)≤v → particleCount x (E-v) (E+v)/((N:ℝ)*v)≤C) :
    particleDensityBudget x E≤C := by
  apply csSup_le (particleDensityBudget_range_nonempty x E)
  rintro y ⟨v,rfl⟩
  exact hC v v.property

theorem particleCount_le_densityBudget (x : Fin N → ℝ) (E v : ℝ) (hN : N≠0)
    (hv : 1/(N:ℝ)≤v) :
    particleCount x (E-v) (E+v)≤(N:ℝ)*|particleDensityBudget x E| * v := by
  have hn : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hvp : 0<v := (one_div_pos.mpr hn).trans_le hv
  have hb := le_csSup (particleDensityBudget_bddAbove x E)
    (Set.mem_range_self (⟨v,hv⟩ : {v : ℝ // 1/(N:ℝ)≤v}))
  change particleCount x (E-v) (E+v)/((N:ℝ)*v)≤particleDensityBudget x E at hb
  rw [abs_of_nonneg (particleDensityBudget_nonneg x E)]
  exact ((div_le_iff₀ (mul_pos hn hvp)).mp hb).trans_eq (by ring)

/-- A bounded imaginary part above a mesoscopic lower height controls every
radius down to N⁻¹. The large-radius part uses only the total particle count. -/
theorem particleDensityBudget_le_of_stieltjes (x : Fin N → ℝ) (E t a M : ℝ)
    (hN : N≠0) (ht : 0<t) (ha : 0<a) (hta : t≤a) (hM : 0≤M)
    (hlocal : ∀η,t≤η → η≤a →
      (physicalStieltjes x ((E:ℂ)+(η:ℂ)*Complex.I)).im≤M) :
    particleDensityBudget x E≤2*M*(1+(N:ℝ)*t)+a⁻¹ := by
  have hn : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  apply particleDensityBudget_le
  intro v hv
  have hvp : 0<v := (one_div_pos.mpr hn).trans_le hv
  have hNv : 1≤(N:ℝ)*v := by simpa only [mul_comm] using (div_le_iff₀ hn).mp hv
  by_cases hva : v≤a
  · have hs := particleCount_le_of_physicalStieltjes_im_le hN x E (max v t) M
      (ht.trans_le (le_max_right _ _)) (hlocal _ (le_max_right _ _) (max_le hva hta))
    have hc := (particleCount_radius_mono x E (le_max_left v t)).trans hs
    have hmax : max v t≤v*(1+(N:ℝ)*t) := by
      apply max_le
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_right hNv ht.le]
    apply (div_le_iff₀ (mul_pos hn hvp)).mpr
    have hmul := mul_le_mul_of_nonneg_left hmax (show 0≤2*(N:ℝ)*M by positivity)
    have htail : 0≤a⁻¹*((N:ℝ)*v) := by positivity
    nlinarith
  · have hav : a≤v := le_of_lt (lt_of_not_ge hva)
    calc
      _ ≤ (N:ℝ)/((N:ℝ)*v) := div_le_div_of_nonneg_right (particleCount_le_card x _ _) (by positivity)
      _ = v⁻¹ := by field_simp [hn.ne',hvp.ne']
      _ ≤ a⁻¹ := inv_anti₀ ha hav
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- An overwhelming ordinary scalar-resolvent bound at every mesoscopic
lower height produces the actual all-radius count budget `≺ 1`. -/
theorem particleDensityBudget_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : (N : ℕ) → Ω → Fin N → ℝ) (E a M : ℝ) (ha : 0<a) (hM : 0≤M)
    (G : ℝ → ℕ → Set Ω)
    (hG : ∀δ,0<δ → δ<1 → ∀D : ℝ,0<D → ∀ᶠ N in atTop,
      μ (G δ N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hlocal : ∀δ,0<δ → δ<1 → ∀ᶠ N in atTop,∀ω∈G δ N,∀η,
      (N:ℝ)^(δ-1)≤η → η≤a →
        (physicalStieltjes (x N ω) ((E:ℂ)+(η:ℂ)*Complex.I)).im≤M) :
    StochasticallyDominated μ (fun N ω=>particleDensityBudget (x N ω) E) (fun _=>1) := by
  refine ⟨Eventually.of_forall (fun _=>zero_lt_one),?_⟩
  intro ε D hε hD
  let δ : ℝ := min (ε/2) (1/2)
  have hδ : 0<δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ<1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδε : 0<ε-δ := by have := min_le_left (ε/2) (1/2); dsimp [δ]; linarith
  have ht : Tendsto (fun N : ℕ=>(N:ℝ)^(δ-1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0<1-δ by linarith)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop)
    simpa only [neg_sub] using h
  have hta : ∀ᶠ N : ℕ in atTop,(N:ℝ)^(δ-1)<a := ht.eventually (eventually_lt_nhds ha)
  have hC : ∀ᶠ N : ℕ in atTop,4*M+a⁻¹≤(N:ℝ)^(ε-δ) :=
    eventually_constant_le_nat_rpow _ _ hδε
  filter_upwards [hG δ hδ hδ1 D hD,hlocal δ hδ hδ1,hta,hC,eventually_ge_atTop 1]
    with N htail hloc htN hCN hN
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hn : 0<(N:ℝ) := zero_lt_one.trans_le hn1
  apply le_trans (measure_mono ?_) htail
  intro ω hω
  change ω∉G δ N
  intro hg
  have hb := particleDensityBudget_le_of_stieltjes (x N ω) E ((N:ℝ)^(δ-1)) a M
    (by omega) (Real.rpow_pos_of_pos hn _) ha htN.le hM (hloc ω hg)
  have hNt : (N:ℝ)*(N:ℝ)^(δ-1)=(N:ℝ)^δ := by
    nth_rw 1 [←Real.rpow_one (N:ℝ)]
    rw [←Real.rpow_add hn]
    congr 1
    ring
  rw [hNt] at hb
  have hpow : 1≤(N:ℝ)^δ := Real.one_le_rpow hn1 hδ.le
  have hb' : |particleDensityBudget (x N ω) E|≤(N:ℝ)^ε := by
    rw [abs_of_nonneg (particleDensityBudget_nonneg _ _)]
    calc
      _ ≤ 2*M*(1+(N:ℝ)^δ)+a⁻¹ := hb
      _ ≤ (4*M+a⁻¹)*(N:ℝ)^δ := by
        have hi : 0≤a⁻¹ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hpow hM,mul_le_mul_of_nonneg_left hpow hi]
      _ ≤ (N:ℝ)^(ε-δ)*(N:ℝ)^δ := mul_le_mul_of_nonneg_right hCN (Real.rpow_nonneg hn.le _)
      _ = _ := by rw [←Real.rpow_add hn]; congr 1; ring
  exact (not_lt_of_ge hb') (by simpa only [mul_one] using hω)

end PolynomialWigner
