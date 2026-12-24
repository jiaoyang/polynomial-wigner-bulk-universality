import PolynomialWigner.StochasticArithmetic

/-! Fixed constants, finite coordinate families and square-root comparison
preserve stochastic domination. These event inclusions do not require
measurable choices of eigenvectors or unions over random labels. -/
noncomputable section
open scoped Topology BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem eventually_constant_le_nat_rpow (C ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, C≤(N:ℝ)^ε :=
  ((tendsto_rpow_atTop hε).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop C)

/-- Finite sums over a fixed deterministic coordinate family preserve the
unit stochastic scale. -/
theorem stochasticallyDominated_finite_sum_unit {ι : Type*} [Fintype ι]
    (F : ι → ℕ → Ω → ℝ)
    (hF : ∀ i, StochasticallyDominated μ (F i) (fun _ => 1)) :
    StochasticallyDominated μ (fun N ω => ∑ i, F i N ω) (fun _ => 1) := by
  classical
  have hs (s : Finset ι) : StochasticallyDominated μ
      (fun N ω => ∑ i ∈ s, F i N ω) (fun _ => 1) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using stochasticallyDominated_of_bound (μ:=μ) (fun _ _ => (0:ℝ)) (fun _ => 1)
        (Eventually.of_forall fun _ => zero_lt_one) (Eventually.of_forall fun _ _ => by norm_num)
    | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using (hF i).add_one_scale ih
  exact hs Finset.univ

theorem StochasticallyDominated.abs {A : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    (hA : StochasticallyDominated μ A a) :
    StochasticallyDominated μ (fun N ω => |A N ω|) a := by
  simpa only [StochasticallyDominated,abs_abs] using hA

/-- A simultaneous squared bound controlled by one stochastic budget yields
the desired unsquared scale, with no union over the quantities being bounded. -/
theorem stochasticallyDominated_of_sq_le_budget
    (A B : ℕ → Ω → ℝ) (a : ℕ → ℝ) (C : ℝ)
    (ha : ∀ᶠ N in atTop, 0<a N) (hB : StochasticallyDominated μ B (fun _ => 1))
    (hbound : ∀ᶠ N in atTop, ∀ ω, (A N ω)^2≤C*(a N)^2*|B N ω|) :
    StochasticallyDominated μ A a := by
  refine ⟨ha,?_⟩
  intro ε D hε hD
  filter_upwards [hB.2 ε D hε hD,ha,hbound,
    eventually_constant_le_nat_rpow C ε hε,eventually_ge_atTop 1]
    with N hprob haN hAN hCN hN
  apply (measure_mono ?_).trans hprob
  intro ω hω
  by_contra hn
  have hBN : |B N ω|≤(N:ℝ)^ε := by
    simpa only [Set.mem_setOf_eq,mul_one,not_lt] using hn
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  have hsq : (A N ω)^2≤((N:ℝ)^ε*a N)^2 := by
    calc
      _ ≤ C*(a N)^2*|B N ω| := hAN ω
      _ ≤ (N:ℝ)^ε*(a N)^2*|B N ω| := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCN (sq_nonneg _)) (abs_nonneg _)
      _ ≤ (N:ℝ)^ε*(a N)^2*(N:ℝ)^ε := mul_le_mul_of_nonneg_left hBN (by positivity)
      _ = _ := by ring
  have hnonneg : 0≤(N:ℝ)^ε*a N := by positivity
  have hh : |A N ω|≤(N:ℝ)^ε*a N := (sq_le_sq₀ (abs_nonneg _) hnonneg).mp (by simpa using hsq)
  exact (not_lt_of_ge hh) hω

/-- Addition at one common scale absorbs the harmless fixed factor two. -/
theorem StochasticallyDominated.add_same_scale {A B : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    (hA : StochasticallyDominated μ A a) (hB : StochasticallyDominated μ B a) :
    StochasticallyDominated μ (fun N ω => A N ω+B N ω) a := by
  apply StochasticallyDominated.remove_constant_scale (C:=2) (by norm_num)
  simpa only [two_mul] using hA.add hB

/-- A deterministic comparison valid on an overwhelming-probability event
is sufficient; no measurable choice of a spectral label is needed. -/
theorem StochasticallyDominated.mono_on_good_event
    {A B : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (hB : StochasticallyDominated μ B b) (G : ℕ → Set Ω)
    (hG : ∀ D : ℝ, 0<D → ∀ᶠ N in atTop, μ (G N)ᶜ ≤ ENNReal.ofReal ((N:ℝ)^(-D)))
    (hAB : ∀ᶠ N in atTop, ∀ ω∈G N, |A N ω|≤|B N ω|)
    (hba : ∀ᶠ N in atTop, b N≤a N) :
    StochasticallyDominated μ A a := by
  refine ⟨?_,?_⟩
  · filter_upwards [hB.1,hba] with N hb hba using hb.trans_le hba
  · intro ε D hε hD
    have hD1 : 0<D+1 := by linarith
    filter_upwards [hB.2 ε (D+1) hε hD1,hG (D+1) hD1,hAB,hba,eventually_ge_atTop 2]
      with N hBN hGN hABN hbaN hN
    have hset : {ω | |A N ω| > (N:ℝ)^ε*a N} ⊆
        {ω | |B N ω| > (N:ℝ)^ε*b N} ∪ (G N)ᶜ := by
      intro ω hω
      by_cases hg : ω∈G N
      · exact Or.inl ((mul_le_mul_of_nonneg_left hbaN (Real.rpow_nonneg (Nat.cast_nonneg N) ε)).trans_lt
          (hω.trans_le (hABN ω hg)))
      · exact Or.inr hg
    exact (measure_mono hset).trans ((measure_union_le _ _).trans
      ((add_le_add hBN hGN).trans (two_polynomial_tails_le hN D)))

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  StochasticallyDominated.abs
  StochasticallyDominated.add_same_scale
  StochasticallyDominated.mono_on_good_event)
end BourgadeHuang
