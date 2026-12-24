import PolynomialWigner.DifferentiatedFactorAllocation

/-! The three pointwise cumulant cases for a genuine differentiated monomial. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- Exact factor allocation, the initial square-sum gains, and the weak
spectral scale imply a uniform channel bound for each expanded monomial. -/
theorem monomial_cumulant_channel_bound {ι α : Type*} [Fintype α]
    (l : JetMonomial (Option ι)) (F : JetFactor (Option ι) → α → ℂ)
    (base : JetFactor (Option ι) → ℂ) (κ : α → ℂ) (D ℓ : ℕ) (n η Z C : ℝ)
    (hcount : JetMonomial.coefficientCount l = 1) (hdegree : l.length ≤ D)
    (horder : JetMonomial.order l = ℓ) (hℓ : 2 ≤ ℓ)
    (hn : 1 ≤ n) (hη : 0 < η) (hZ : 1 ≤ Z) (hC : 1 ≤ C) (hweak : 1 ≤ n^3*η^2)
    (hκ : ∀ i, ‖κ i‖ ≤ C/n^(ℓ+1))
    (hzero : ∀ f ∈ l, f.label ≠ none → f.totalOrder = 0 → ∀ i, F f i = base f)
    (hbase : ∀ f ∈ l, f.label ≠ none → f.totalOrder = 0 → ‖base f‖ ≤ Z)
    (hΦsq : ∀ f ∈ l, f.label = none →
      (∑ i, ‖F f i‖^2) ≤ (C*Real.sqrt Z/η*initialSquareGain n (f.totalOrder=0))^2)
    (hΦmax : ∀ f ∈ l, f.label = none → ∀ i, ‖F f i‖ ≤ C/(n^2*η))
    (hTsq : ∀ f ∈ l, f.label ≠ none → 0 < f.totalOrder →
      (∑ i, ‖F f i‖^2) ≤ (C*Real.sqrt Z/η^2*initialSquareGain n (f.totalOrder=1))^2)
    (hTmax : ∀ f ∈ l, f.label ≠ none → 0 < f.totalOrder → ∀ i, ‖F f i‖ ≤ C/(n^2*η^2))
    (hNoFactor : ∀ f ∈ l, f.label = none → f.totalOrder = ℓ →
      ‖∑ i, κ i*F f i‖ ≤ C^2*Real.sqrt Z/(n^2*η*Real.sqrt η)) :
    ‖∑ i, κ i*(l.map (fun f => F f i)).prod‖ ≤
      C^(D+2)*(Real.sqrt Z*Z^(D-1)/(n^2*η*Real.sqrt η)+Z^(D-1)/(n^4*η^3)) := by
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨a,r,hperm,ha,hr⟩ := JetMonomial.exists_coefficient_perm l hcount
  have hamem : a ∈ l := hperm.mem_iff.mpr List.mem_cons_self
  have hrmem (f) (hf : f ∈ r) : f ∈ l := hperm.mem_iff.mpr (List.mem_cons_of_mem _ hf)
  let ds := JetMonomial.differentiated r
  let us := JetMonomial.undifferentiated r
  let U := (us.map base).prod
  have hdmem (f) (hf : f ∈ ds) : f ∈ r ∧ 0 < f.totalOrder :=
    (JetMonomial.mem_differentiated r f).mp hf
  have humem (f) (hf : f ∈ us) : f ∈ r ∧ f.totalOrder = 0 :=
    (JetMonomial.mem_undifferentiated r f).mp hf
  have hU : ‖U‖ ≤ Z^us.length := JetMonomial.norm_product_le_power us base Z hZ0 (by
    intro f hf
    obtain ⟨hfr,hfo⟩ := humem f hf
    exact hbase f (hrmem f hfr) (hr f hfr) hfo)
  have hsize : ds.length+us.length+1 ≤ D := by
    have hl := hperm.length_eq
    have hs := JetMonomial.length_split r
    simp only [List.length_cons] at hl
    change r.length = ds.length+us.length at hs
    omega
  have halloc : a.totalOrder+JetMonomial.order ds = ℓ := by
    have ho := JetMonomial.order_eq_of_perm hperm
    rw [JetMonomial.order] at ho
    change a.totalOrder+JetMonomial.order (JetMonomial.differentiated r) = ℓ
    rw [JetMonomial.order_differentiated]
    omega
  have hp (i : α) : (l.map (fun f => F f i)).prod =
      F a i*(ds.map (fun f => F f i)).prod*U := by
    rw [(hperm.map (fun f => F f i)).prod_eq,List.map_cons,List.prod_cons,
      JetMonomial.product_split r]
    have hu : (us.map (fun f => F f i)).prod = U := by
      apply congrArg List.prod
      apply List.map_congr_left
      intro f hf
      obtain ⟨hfr,hfo⟩ := humem f hf
      exact hzero f (hrmem f hfr) (hr f hfr) hfo i
    change F a i*((ds.map (fun f => F f i)).prod*(us.map (fun f => F f i)).prod) = _
    rw [hu,mul_assoc]
  have hsum : (∑ i, κ i*(l.map (fun f => F f i)).prod) =
      (∑ i, κ i*F a i*(ds.map (fun f => F f i)).prod)*U := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hp]
    ring
  rw [hsum,norm_mul]
  by_cases hd : ds = []
  · have hao : a.totalOrder = ℓ := by simpa only [hd,JetMonomial.order,add_zero] using halloc
    have hs := hNoFactor a hamem ha hao
    simp only [hd,List.map_nil,List.prod_nil,mul_one]
    calc
      _ ≤ (C^2*Real.sqrt Z/(n^2*η*Real.sqrt η))*Z^us.length :=
        mul_le_mul hs hU (norm_nonneg _) (by positivity)
      _ = C^2*(Real.sqrt Z*Z^us.length/(n^2*η*Real.sqrt η)) := by ring
      _ ≤ C^(D+2)*(Real.sqrt Z*Z^(D-1)/(n^2*η*Real.sqrt η)) := by
        apply mul_le_mul (pow_le_pow_right₀ hC (by omega)) _ (by positivity) (by positivity)
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ (by omega)) (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · let ts := ds.map (fun f => (f.totalOrder,F f))
    have hs := differentiated_list_cumulant_bound κ (F a) ts a.totalOrder ℓ n η Z C
      hn hη hZ0 hC0 hweak hℓ (by
        intro hh
        have hlen := congrArg List.length hh
        simp only [ts,List.length_map,List.length_nil] at hlen
        exact hd (List.length_eq_zero_iff.mp hlen))
      (by
        intro t ht
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
        exact (hdmem f hf).2)
      (by simpa only [ts,List.map_map,Function.comp_def,← JetMonomial.order_eq_sum] using halloc)
      hκ (hΦsq a hamem ha) (hΦmax a hamem ha)
      (by
        intro t ht
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
        obtain ⟨hfr,hfo⟩ := hdmem f hf
        exact hTsq f (hrmem f hfr) (hr f hfr) hfo)
      (by
        intro t ht
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
        obtain ⟨hfr,hfo⟩ := hdmem f hf
        exact hTmax f (hrmem f hfr) (hr f hfr) hfo)
    simp only [ts,List.map_map,Function.comp_def,List.length_map] at hs
    have hdn : 1 ≤ ds.length := List.length_pos_iff.mpr hd
    calc
      _ ≤ (C^(ds.length+2)*Z/(n^4*η^3))*Z^us.length := mul_le_mul hs hU (norm_nonneg _) (by positivity)
      _ = C^(ds.length+2)*(Z^(us.length+1)/(n^4*η^3)) := by rw [pow_succ]; ring
      _ ≤ C^(D+2)*(Z^(D-1)/(n^4*η^3)) := by
        apply mul_le_mul (pow_le_pow_right₀ hC (by omega)) _ (by positivity) (by positivity)
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hZ (by omega)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

end PolynomialWigner
