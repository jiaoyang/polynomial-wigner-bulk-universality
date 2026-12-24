import PolynomialWigner.StochasticClosure

/-! Stochastic allocation of the actual inner/outer contraction error.
The one-sixth exponent is inherited from the overlap maximum; all
normalized absolute denominator sums have unit stochastic scale. -/
noncomputable section
open scoped Topology
open MeasureTheory Filter
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

 theorem stochasticallyDominated_nat_rpow (a : ℝ) :
    StochasticallyDominated μ (fun N _=>(N:ℝ)^a) (fun N=>(N:ℝ)^a) := by
  apply stochasticallyDominated_of_bound
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact Real.rpow_pos_of_pos (by exact_mod_cast hN) a
  · exact Eventually.of_forall fun N _=>by rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) a)]

 theorem StochasticallyDominated.rpow_scale_mono
    {A : ℕ → Ω → ℝ} {a b : ℝ} (hA : StochasticallyDominated μ A (fun N=>(N:ℝ)^a))
    (hab : a≤b) : StochasticallyDominated μ A (fun N=>(N:ℝ)^b) := by
  apply hA.mono (Eventually.of_forall fun _ _=>le_rfl)
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hab

 theorem StochasticallyDominated.mul_unit_rpow
    {A B : ℕ → Ω → ℝ} {a : ℝ}
    (hA : StochasticallyDominated μ A (fun N=>(N:ℝ)^a))
    (hB : StochasticallyDominated μ B (fun _=>1)) :
    StochasticallyDominated μ (fun N ω=>A N ω*B N ω) (fun N=>(N:ℝ)^a) := by
  simpa only [mul_one] using hA.mul hB

/-- The genuine polynomial error allocation used by both scalar channels.
No moments of the contraction being proved are assumed. -/
theorem contraction_error_stochasticallyDominated
    (Err : ℕ → Ω → ℂ) (δ Af Ag : ℕ → Ω → ℝ) (C : ℝ) (hC : 0≤C)
    (hδnonneg : ∀N ω,0≤δ N ω) (hAfnonneg : ∀N ω,0≤Af N ω) (hAgnonneg : ∀N ω,0≤Ag N ω)
    (hδ : StochasticallyDominated μ δ (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (hAf : StochasticallyDominated μ Af (fun _=>1))
    (hAg : StochasticallyDominated μ Ag (fun _=>1))
    (G : ℕ → Set Ω)
    (hG : ∀D : ℝ,0<D → ∀ᶠ N in atTop,μ (G N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hbound : ∀ᶠ N in atTop,∀ω∈G N,
      ‖Err N ω‖≤C*(δ N ω*(1+δ N ω)+(N:ℝ)^(-(1:ℝ)/3)+(N:ℝ)^(-1:ℝ))*
        (1+Af N ω)*(1+Ag N ω)) :
    StochasticallyDominated μ (fun N ω=>‖Err N ω‖) (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  have hδunit : StochasticallyDominated μ δ (fun _=>1) := by
    simpa only [Real.rpow_zero] using StochasticallyDominated.rpow_scale_mono (b:=0) hδ (by norm_num)
  have hδpoly := StochasticallyDominated.mul_unit_rpow hδ ((stochasticallyDominated_const (μ:=μ) 1).add_one_scale hδunit)
  have ht := StochasticallyDominated.rpow_scale_mono (b:= -(1:ℝ)/6)
    (stochasticallyDominated_nat_rpow (μ:=μ) (-(1:ℝ)/3)) (by norm_num)
  have hb := StochasticallyDominated.rpow_scale_mono (b:= -(1:ℝ)/6)
    (stochasticallyDominated_nat_rpow (μ:=μ) (-1:ℝ)) (by norm_num)
  have hcore := (hδpoly.add_same_scale ht).add_same_scale hb
  have hfa := (stochasticallyDominated_const (μ:=μ) 1).add_one_scale hAf
  have hga := (stochasticallyDominated_const (μ:=μ) 1).add_one_scale hAg
  have hbudget := (StochasticallyDominated.mul_unit_rpow
    (StochasticallyDominated.mul_unit_rpow hcore hfa) hga).const_mul C
  apply hbudget.mono_on_good_event G hG _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [hbound] with N hN
  intro ω hω
  have hd := hδnonneg N ω
  have hf := hAfnonneg N ω
  have hg := hAgnonneg N ω
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (by positivity)]
  exact (hN ω hω).trans_eq (by ring)

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  StochasticallyDominated.mul_unit_rpow
  StochasticallyDominated.rpow_scale_mono)
end BourgadeHuang
