import PolynomialWigner.Stochastic

/-! Uniform overwhelming-probability events for polynomially many observables
from genuine uniform high moments. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Finite union bound at an arbitrary moment order, retaining the exact
number of observables and the moment constant. -/
theorem finite_family_high_moment_tail {ι : Type*} [Fintype ι]
    (F : ι → Ω → ℝ) (p : ℕ)
    (hInt : ∀ i, Integrable (fun ω => |F i ω| ^ p) μ)
    (C : ℝ) (hC : 0 ≤ C) (hM : ∀ i, (∫ ω, |F i ω| ^ p ∂μ) ≤ C)
    {t : ℝ} (ht : 0 < t) :
    μ {ω | ∃ i, t < |F i ω|} ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * C / t ^ p) := by
  have hs : {ω | ∃ i, t < |F i ω|} = ⋃ i, {ω | t < |F i ω|} := by ext ω; simp
  rw [hs]
  calc
    _ ≤ ∑' i, μ {ω | t < |F i ω|} := measure_iUnion_le _
    _ = ∑ i, μ {ω | t < |F i ω|} := tsum_fintype _
    _ ≤ ∑ _i : ι, ENNReal.ofReal (C / t ^ p) := by
      apply Finset.sum_le_sum
      intro i _
      exact (measure_abs_gt_le_moment (F i) p ht (hInt i)).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hM i) (pow_nonneg ht.le _)))
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * C / t ^ p) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring

/-- Uniform moments give a single overwhelming-probability event for every
observable in a polynomial-size family. The family and its members may depend
on N. -/
theorem uniform_high_moment_event (ι : ℕ → Type*) [∀ N, Fintype (ι N)]
    (F : (N : ℕ) → ι N → Ω → ℝ) (b : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hcard : ∀ᶠ N in atTop, (Fintype.card (ι N) : ℝ) ≤ K * (N : ℝ) ^ b)
    (hm : ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ i,
      Integrable (fun ω => |F N i ω| ^ (2*q)) μ ∧
        (∫ ω, |F N i ω| ^ (2*q) ∂μ) ≤ C)
    (ε D : ℝ) (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, μ {ω | ∃ i, (N : ℝ) ^ ε < |F N i ω|} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((D + b + 1) / (2*ε))
  obtain ⟨C,hC,hmoment⟩ := hm q
  have hexp : D + b + 1 ≤ ε * ((2*q : ℕ) : ℝ) := by
    have hh := (div_lt_iff₀ (show 0 < 2*ε by linarith)).mp hq
    push_cast
    nlinarith
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge (K*C)
  filter_upwards [hcard,hmoment,eventually_ge_atTop (max n₀ 1)] with N hcardN hmN hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right n₀ 1).trans hN
  have hNp : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  have hKC : K*C ≤ (N : ℝ) := hn₀.trans (by exact_mod_cast (le_max_left n₀ 1).trans hN)
  have ht : 0 < (N : ℝ) ^ ε := Real.rpow_pos_of_pos hNp ε
  calc
    _ ≤ ENNReal.ofReal ((Fintype.card (ι N) : ℝ) * C / ((N : ℝ) ^ ε) ^ (2*q)) :=
      finite_family_high_moment_tail (F N) (2*q) (fun i => (hmN i).1) C hC (fun i => (hmN i).2) ht
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ (b+1) / ((N : ℝ) ^ ε) ^ (2*q)) := by
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (pow_nonneg ht.le _)
      calc
        _ ≤ (K*(N : ℝ)^b)*C := mul_le_mul_of_nonneg_right hcardN hC
        _ = (K*C)*(N : ℝ)^b := by ring
        _ ≤ (N : ℝ)*(N : ℝ)^b := mul_le_mul_of_nonneg_right hKC (pow_nonneg hNp.le _)
        _ = _ := by rw [pow_succ]; ring
    _ = ENNReal.ofReal ((N : ℝ) ^ ((b : ℝ)+1 - ε*((2*q : ℕ) : ℝ))) := by
      rw [Real.rpow_sub hNp,Real.rpow_mul_natCast hNp.le]
      congr 2
      rw [← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))

end PolynomialWigner
