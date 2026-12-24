import PolynomialWigner.StochasticMoments
import PolynomialWigner.StochasticClosure

/-! Uniform expectation rates obtained from arbitrary deterministic parameter
sequences. This avoids assuming a uniform microscopic moment bound. -/
noncomputable section
open scoped Topology
open Filter MeasureTheory
namespace PolynomialWigner

/-- A deterministic parameter may be selected separately at every N. Thus
an eventual statement for every selection is eventually uniform. -/
theorem eventually_forall_of_all_sequences {α : Type*} [Nonempty α]
    (P : ℕ → α → Prop) (h : ∀ f : ℕ → α, ∀ᶠ N in atTop, P N (f N)) :
    ∀ᶠ N in atTop, ∀ x, P N x := by
  classical
  let f (N : ℕ) : α := if hx : ∃ x, ¬P N x then hx.choose else Classical.choice inferInstance
  filter_upwards [h f] with N hN
  intro x
  by_contra hx
  have hh : ∃ x, ¬P N x := ⟨x,hx⟩
  have hf : ¬P N (f N) := by
    dsimp only [f]
    rw [dif_pos hh]
    exact hh.choose_spec
  exact hf hN

/-- Absorb the fixed second-moment constant into any strict loss of decay
exponent. The resulting coefficient is one, independent of the parameters. -/
theorem StochasticallyDominated.norm_integral_rate_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : ℕ → Ω → ℂ} {c c' b C : ℝ}
    (hF : StochasticallyDominated μ (fun N ω => ‖F N ω‖) (fun N => (N:ℝ)^(-c)))
    (hC : 0≤C)
    (hm : ∀ᶠ N in atTop, Measurable (F N) ∧ Integrable (fun ω => ‖F N ω‖^2) μ ∧
      (∫ ω, ‖F N ω‖^2 ∂μ)≤C*(N:ℝ)^b) (hc : c'<c) :
    ∀ᶠ N in atTop, Integrable (F N) μ ∧ ‖∫ ω, F N ω ∂μ‖≤(N:ℝ)^(-c') := by
  let c₀ := (c+c')/2
  have hc₀ : c₀<c := by dsimp [c₀]; linarith
  have hgap : 0<c₀-c' := by dsimp [c₀]; linarith
  have hi := hF.norm_integral_rate_of_second_moment hC hm hc₀
  filter_upwards [hi,eventually_constant_le_nat_rpow (1+Real.sqrt C) (c₀-c') hgap,
    eventually_ge_atTop 1] with N hN hCN hN1
  refine ⟨hN.1, hN.2.trans ?_⟩
  calc
    _ ≤ (N:ℝ)^(c₀-c')*(N:ℝ)^(-c₀) :=
      mul_le_mul_of_nonneg_right hCN (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by
      rw [←Real.rpow_add (show (0:ℝ)<N by exact_mod_cast (Nat.zero_lt_of_lt hN1))]
      congr 1
      ring

/-- Uniformity on any parameter space, including compact tuples with mixed
half-planes and repeated coordinates. All moment estimates are rough
polynomial bounds; their exponents and constants may depend on the sequence. -/
theorem uniform_norm_integral_rate_of_stochastic_sequences
    {α Ω : Type*} [Nonempty α] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : ℕ → α → Ω → ℂ) {c c' : ℝ} (hc : c'<c)
    (hF : ∀ p : ℕ → α, StochasticallyDominated μ
      (fun N ω => ‖F N (p N) ω‖) (fun N => (N:ℝ)^(-c)))
    (hm : ∀ p : ℕ → α, ∃ b C : ℝ, 0≤C ∧ ∀ᶠ N in atTop,
      Measurable (F N (p N)) ∧ Integrable (fun ω => ‖F N (p N) ω‖^2) μ ∧
        (∫ ω, ‖F N (p N) ω‖^2 ∂μ)≤C*(N:ℝ)^b) :
    ∀ᶠ N in atTop, ∀ p, Integrable (F N p) μ ∧ ‖∫ ω, F N p ω ∂μ‖≤(N:ℝ)^(-c') := by
  apply eventually_forall_of_all_sequences
  intro p
  obtain ⟨b,C,hC,hm⟩ := hm p
  exact StochasticallyDominated.norm_integral_rate_one (hF p) hC hm hc

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  StochasticallyDominated.norm_integral_rate_one)
end BourgadeHuang
