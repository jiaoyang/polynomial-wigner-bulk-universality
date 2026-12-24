import PolynomialWigner.StochasticClosure
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Dyadic spectral decompositions cost only a stochastic unit factor. -/
noncomputable section
open scoped Topology
open MeasureTheory Filter
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A deterministic sequence smaller than every positive power has unit
stochastic scale, under an arbitrary law. -/
theorem stochasticallyDominated_deterministic_subpolynomial (f : ℕ → ℝ)
    (hf : ∀ ε : ℝ, 0<ε → ∀ᶠ N in atTop, |f N|≤(N:ℝ)^ε) :
    StochasticallyDominated μ (fun N _ => f N) (fun _ => 1) := by
  refine ⟨Eventually.of_forall fun _ => zero_lt_one,?_⟩
  intro ε D hε hD
  filter_upwards [hf ε hε] with N hN
  have he : {ω : Ω | |f N| > (N:ℝ)^ε*1}=∅ := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,mul_one,iff_false]
    exact not_lt_of_ge hN
  rw [he,measure_empty]
  exact zero_le _

/-- A logarithmic cost is absorbed by the definition of stochastic domination. -/
theorem stochasticallyDominated_log_nat :
    StochasticallyDominated μ (fun N _ => Real.log (N:ℝ)) (fun _ => 1) := by
  apply stochasticallyDominated_deterministic_subpolynomial
  intro ε hε
  have h := (isLittleO_log_rpow_atTop hε).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h] with N hN
  simpa only [Real.norm_eq_abs,one_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ε)] using hN

/-- The integer dyadic depth has the same unit stochastic scale. -/
theorem stochasticallyDominated_clog_nat :
    StochasticallyDominated μ (fun N _ => (Nat.clog 2 N:ℝ)) (fun _ => 1) := by
  have h := (stochasticallyDominated_log_nat (μ:=μ)).const_mul ((Real.log 2)⁻¹)
  have hh := h.add_one_scale (stochasticallyDominated_const (μ:=μ) 1)
  apply hh.mono _ (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro ω
  have hn : 1≤(N:ℝ) := by exact_mod_cast hN
  have hlog : 0≤Real.logb 2 (N:ℝ) := Real.logb_nonneg (by norm_num) hn
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  apply le_trans _ (le_abs_self _)
  rw [← Real.natCeil_logb_natCast 2 N]
  have hc := (Nat.ceil_lt_add_one hlog).le
  simpa only [Real.logb,div_eq_mul_inv,mul_comm] using hc

end PolynomialWigner
