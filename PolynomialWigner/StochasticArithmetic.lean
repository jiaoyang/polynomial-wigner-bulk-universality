import PolynomialWigner.Stochastic

/-! Fixed constants and finite polynomial operations in stochastic bounds. -/
noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem stochasticallyDominated_const (C : ℝ) :
    StochasticallyDominated μ (fun _ _ => C) (fun _ => 1) := by
  refine ⟨Filter.Eventually.of_forall fun _ => zero_lt_one,?_⟩
  intro ε D hε hD
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop |C|)] with N hN
  have he : {ω : Ω | |C| > (N:ℝ)^ε*1}=∅ := by
    simp only [mul_one]
    exact Set.eq_empty_iff_forall_not_mem.mpr fun _ h => (not_lt_of_ge hN) h
  rw [he,measure_empty]
  exact zero_le _

theorem StochasticallyDominated.remove_constant_scale {A : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    {C : ℝ} (hC : 0<C)
    (hA : StochasticallyDominated μ A (fun N => C*a N)) :
    StochasticallyDominated μ A a := by
  have ha : ∀ᶠ N in atTop, 0<a N := hA.1.mono fun N hN => (mul_pos_iff_of_pos_left hC).mp hN
  refine ⟨ha,?_⟩
  intro ε D hε hD
  have hε2 : 0<ε/2 := by positivity
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop hε2).comp tendsto_natCast_atTop_atTop
  filter_upwards [hA.2 (ε/2) D hε2 hD,ha,
    ht.eventually (eventually_ge_atTop C),eventually_ge_atTop 1] with N htail haN hCN hN
  apply (measure_mono ?_).trans htail
  intro ω hω
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  have hp : (N:ℝ)^ε=(N:ℝ)^(ε/2)*(N:ℝ)^(ε/2) := by
    rw [←Real.rpow_add hNp]
    congr 1
    ring
  have hb : (N:ℝ)^(ε/2)*(C*a N)≤(N:ℝ)^ε*a N := by
    rw [hp]
    nlinarith [mul_le_mul_of_nonneg_left hCN (mul_nonneg (Real.rpow_nonneg hNp.le (ε/2)) haN.le)]
  exact lt_of_le_of_lt hb hω

theorem StochasticallyDominated.const_mul {A : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    (hA : StochasticallyDominated μ A a) (C : ℝ) :
    StochasticallyDominated μ (fun N ω => C*A N ω) a := by
  simpa only [one_mul] using (stochasticallyDominated_const (μ:=μ) C).mul hA

theorem StochasticallyDominated.add_one_scale {A B : ℕ → Ω → ℝ}
    (hA : StochasticallyDominated μ A (fun _ => 1))
    (hB : StochasticallyDominated μ B (fun _ => 1)) :
    StochasticallyDominated μ (fun N ω => A N ω+B N ω) (fun _ => 1) := by
  apply StochasticallyDominated.remove_constant_scale (C:=2) (by norm_num)
  convert hA.add hB using 1 <;> norm_num

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  StochasticallyDominated.add_one_scale
  StochasticallyDominated.const_mul
  StochasticallyDominated.remove_constant_scale)
end BourgadeHuang
