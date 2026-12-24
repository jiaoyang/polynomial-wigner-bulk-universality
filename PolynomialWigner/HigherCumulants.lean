import PolynomialWigner.TraceCuts
import PolynomialWigner.HighMoment

/-!
# Derivative allocations in the higher-cumulant estimate

The square-root dimension `n` is used below, so an entry cumulant of
order `ℓ+1` has size `n⁻(ℓ+1)`. The bounds are proved from finite sums
and the individual maximum and square-sum estimates, rather than from
the final high-moment inequality.
-/

noncomputable section

namespace PolynomialWigner

open scoped BigOperators

section FiniteSums

variable {ι : Type*} [Fintype ι]

/-- Cauchy--Schwarz with prescribed square-sum bounds. -/
theorem sum_norm_mul_le_of_square_sums (f g : ι → ℂ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : (∑ i, ‖f i‖ ^ 2) ≤ A ^ 2) (hg : (∑ i, ‖g i‖ ^ 2) ≤ B ^ 2) :
    (∑ i, ‖f i‖ * ‖g i‖) ≤ A * B := by
  apply (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖f i‖) (fun i => ‖g i‖)).trans
  apply mul_le_mul (Real.sqrt_le_iff.mpr ⟨hA, hf⟩)
    (Real.sqrt_le_iff.mpr ⟨hB, hg⟩) (Real.sqrt_nonneg _) hA

/-- A cumulant factor and two differentiated factors are summed using
their separate square-sum bounds. -/
theorem weighted_pair_sum_norm_le (κ f g : ι → ℂ) (K A B : ℝ)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hκ : ∀ i, ‖κ i‖ ≤ K)
    (hf : (∑ i, ‖f i‖ ^ 2) ≤ A ^ 2) (hg : (∑ i, ‖g i‖ ^ 2) ≤ B ^ 2) :
    ‖∑ i, κ i * f i * g i‖ ≤ K * A * B := by
  calc
    _ ≤ ∑ i, ‖κ i * f i * g i‖ := norm_sum_le _ _
    _ ≤ ∑ i, K * (‖f i‖ * ‖g i‖) := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hκ i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = K * (∑ i, ‖f i‖ * ‖g i‖) := by rw [Finset.mul_sum]
    _ ≤ K * (A * B) :=
      mul_le_mul_of_nonneg_left (sum_norm_mul_le_of_square_sums f g A B hA hB hf hg) hK
    _ = _ := by ring

/-- The case with at least two differentiated factors: the first two
are summed in square norm, all others in maximum norm. -/
theorem weighted_product_sum_norm_le {τ : Type*} [Fintype τ]
    (κ Φ f g : ι → ℂ) (t : τ → ι → ℂ) (K P A B : ℝ) (T : τ → ℝ)
    (hK : 0 ≤ K) (hP : 0 ≤ P) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hT : ∀ j, 0 ≤ T j) (hκ : ∀ i, ‖κ i‖ ≤ K) (hΦ : ∀ i, ‖Φ i‖ ≤ P)
    (hf : (∑ i, ‖f i‖ ^ 2) ≤ A ^ 2) (hg : (∑ i, ‖g i‖ ^ 2) ≤ B ^ 2)
    (ht : ∀ j i, ‖t j i‖ ≤ T j) :
    ‖∑ i, κ i * Φ i * f i * g i * ∏ j, t j i‖ ≤
      K * P * A * B * ∏ j, T j := by
  have hcoeff : ∀ i, ‖κ i * Φ i * ∏ j, t j i‖ ≤ K * P * ∏ j, T j := by
    intro i
    simp only [norm_mul, norm_prod]
    exact mul_le_mul
      (mul_le_mul (hκ i) (hΦ i) (norm_nonneg _) hK)
      (Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => ht j i))
      (Finset.prod_nonneg (fun j _ => norm_nonneg _)) (mul_nonneg hK hP)
  have hh := weighted_pair_sum_norm_le (fun i => κ i * Φ i * ∏ j, t j i) f g
    (K * P * ∏ j, T j) A B
    (mul_nonneg (mul_nonneg hK hP) (Finset.prod_nonneg (fun j _ => hT j))) hA hB hcoeff hf hg
  convert hh using 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · ring

end FiniteSums

section DimensionPowers

/-- The improvement in (3.44) for the initial derivative order. -/
def initialSquareGain (n : ℝ) (initial : Prop) [Decidable initial] : ℝ :=
  if initial then n⁻¹ else 1

theorem initialSquareGain_nonneg {n : ℝ} (hn : 0 ≤ n) (p : Prop) [Decidable p] :
    0 ≤ initialSquareGain n p := by unfold initialSquareGain; split_ifs <;> positivity

/-- Exact cancellation behind (3.52). Derivatives remove the two initial
square-sum improvements only after paying the corresponding entry
cumulant power. -/
theorem one_differentiated_factor_dimension_gain (n : ℝ) (hn : 1 ≤ n)
    (a m ℓ : ℕ) (hm : 1 ≤ m) (hℓ : 2 ≤ ℓ) (halloc : a + m = ℓ) :
    (n ^ (ℓ + 1))⁻¹ * initialSquareGain n (a = 0) * initialSquareGain n (m = 1) ≤
      (n ^ 4)⁻¹ := by
  have hnpos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  unfold initialSquareGain
  split_ifs with ha hm1
  · omega
  · have he : 3 ≤ ℓ + 1 := by omega
    calc
      (n ^ (ℓ + 1))⁻¹ * n⁻¹ * 1 = (n ^ (ℓ + 2))⁻¹ := by
        simp [pow_succ, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ (n ^ 4)⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_right₀ hn (by omega)
  · calc
      (n ^ (ℓ + 1))⁻¹ * 1 * n⁻¹ = (n ^ (ℓ + 2))⁻¹ := by
        simp [pow_succ, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ (n ^ 4)⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_right₀ hn (by omega)
  · simp only [mul_one]
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ hn (by omega)

/-- With at least two differentiated factors, only derivatives beyond
the first on either of the two square-summed factors can remove the
initial gains. Their orders already occur in the cumulant scaling. -/
theorem many_differentiated_factors_dimension_gain (n : ℝ) (hn : 1 ≤ n)
    (m₁ m₂ r ℓ : ℕ) (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂)
    (halloc : m₁ + m₂ + r ≤ ℓ) :
    (n ^ (ℓ + 1))⁻¹ * initialSquareGain n (m₁ = 1) * initialSquareGain n (m₂ = 1) ≤
      (n ^ (r + 5))⁻¹ := by
  have hnpos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  unfold initialSquareGain
  split_ifs with hm₁ hm₂
  · calc
      (n ^ (ℓ + 1))⁻¹ * n⁻¹ * n⁻¹ = (n ^ (ℓ + 3))⁻¹ := by
        simp [pow_succ, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hn (by omega))
  · calc
      (n ^ (ℓ + 1))⁻¹ * n⁻¹ * 1 = (n ^ (ℓ + 2))⁻¹ := by
        simp [pow_succ, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hn (by omega))
  · calc
      (n ^ (ℓ + 1))⁻¹ * 1 * n⁻¹ = (n ^ (ℓ + 2))⁻¹ := by
        simp [pow_succ, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hn (by omega))
  · simp only [mul_one]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hn (by omega))

/-- The ratio in (3.55), in square-root dimension variables, is a power
of `1/(n³η²)`. At the weak scale every such power is at most one. -/
theorem many_factor_weak_scale_gain (n η : ℝ) (hn : 0 < n) (hη : 0 < η)
    (hweak : 1 ≤ n ^ 3 * η ^ 2) (r : ℕ) :
    (n ^ (3 * r + 7) * η ^ (2 * r + 5))⁻¹ ≤ (n ^ 4 * η ^ 3)⁻¹ := by
  apply inv_anti₀ (by positivity)
  have hpow : 1 ≤ (n ^ 3 * η ^ 2) ^ (r + 1) := one_le_pow₀ hweak
  calc
    n ^ 4 * η ^ 3 ≤ (n ^ 4 * η ^ 3) * (n ^ 3 * η ^ 2) ^ (r + 1) := by
      nlinarith [mul_nonneg (show 0 ≤ n ^ 4 * η ^ 3 by positivity) (sub_nonneg.mpr hpow)]
    _ = n ^ (3 * r + 7) * η ^ (2 * r + 5) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      calc
        _ = (n ^ 4 * n ^ (3 * (r + 1))) * (η ^ 3 * η ^ (2 * (r + 1))) := by ring
        _ = _ := by rw [← pow_add, ← pow_add]; congr 2 <;> omega

theorem many_factor_scale_identity (n η : ℝ) (r : ℕ) :
    (n ^ (r + 5))⁻¹ * (n ^ 2 * η ^ 5)⁻¹ * ((n ^ 2 * η ^ 2)⁻¹) ^ r =
      (n ^ (3 * r + 7) * η ^ (2 * r + 5))⁻¹ := by
  rw [show 3 * r + 7 = (r + 5) + 2 + 2 * r by omega,
    show 2 * r + 5 = 5 + 2 * r by omega]
  simp only [pow_add, pow_mul, mul_inv_rev, mul_pow]
  ring

end DimensionPowers

section OneDifferentiatedFactor

variable {ι : Type*} [Fintype ι]

/-- Case 2 of Lemma 3.12, including the exact `N⁻²η⁻³` scale, follows
from the two separate square-sum estimates and the cumulant power. -/
theorem one_factor_cumulant_cut_bound (κ Φ T : ι → ℂ)
    (n η Z Cκ CΦ CT : ℝ) (hn : 1 ≤ n) (hη : 0 < η) (hZ : 0 ≤ Z)
    (hCκ : 0 ≤ Cκ) (hCΦ : 0 ≤ CΦ) (hCT : 0 ≤ CT)
    (a m ℓ : ℕ) (hm : 1 ≤ m) (hℓ : 2 ≤ ℓ) (halloc : a + m = ℓ)
    (hκ : ∀ i, ‖κ i‖ ≤ Cκ / n ^ (ℓ + 1))
    (hΦ : (∑ i, ‖Φ i‖ ^ 2) ≤
      (CΦ * Real.sqrt Z / η * initialSquareGain n (a = 0)) ^ 2)
    (hT : (∑ i, ‖T i‖ ^ 2) ≤
      (CT * Real.sqrt Z / η ^ 2 * initialSquareGain n (m = 1)) ^ 2) :
    ‖∑ i, κ i * Φ i * T i‖ ≤ Cκ * CΦ * CT * Z / (n ^ 4 * η ^ 3) := by
  have hnpos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hg₁ := initialSquareGain_nonneg hnpos.le (a = 0)
  have hg₂ := initialSquareGain_nonneg hnpos.le (m = 1)
  have hsum := weighted_pair_sum_norm_le κ Φ T (Cκ / n ^ (ℓ + 1))
    (CΦ * Real.sqrt Z / η * initialSquareGain n (a = 0))
    (CT * Real.sqrt Z / η ^ 2 * initialSquareGain n (m = 1))
    (by positivity) (by positivity) (by positivity) hκ hΦ hT
  have hd := one_differentiated_factor_dimension_gain n hn a m ℓ hm hℓ halloc
  calc
    _ ≤ (Cκ / n ^ (ℓ + 1)) *
      (CΦ * Real.sqrt Z / η * initialSquareGain n (a = 0)) *
      (CT * Real.sqrt Z / η ^ 2 * initialSquareGain n (m = 1)) := hsum
    _ = (Cκ * CΦ * CT * Z / η ^ 3) *
      ((n ^ (ℓ + 1))⁻¹ * initialSquareGain n (a = 0) * initialSquareGain n (m = 1)) := by
      simp only [div_eq_mul_inv]
      ring_nf
      rw [Real.sq_sqrt hZ]
      ring
    _ ≤ (Cκ * CΦ * CT * Z / η ^ 3) * (n ^ 4)⁻¹ :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

end OneDifferentiatedFactor

section ManyDifferentiatedFactors

variable {ι : Type*} [Fintype ι]

/-- Case 3 of Lemma 3.12. The remaining `r` differentiated factors use
maximum bounds, while the first two use square sums. The weak scale
absorbs every additional factor, giving the same `N⁻²η⁻³` denominator. -/
theorem many_factor_cumulant_cut_bound (r : ℕ) (κ Φ T₁ T₂ : ι → ℂ)
    (T : Fin r → ι → ℂ) (n η Z Cκ CΦ CT : ℝ)
    (hn : 1 ≤ n) (hη : 0 < η) (hZ : 0 ≤ Z)
    (hCκ : 0 ≤ Cκ) (hCΦ : 0 ≤ CΦ) (hCT : 0 ≤ CT)
    (hweak : 1 ≤ n ^ 3 * η ^ 2)
    (m₁ m₂ ℓ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (halloc : m₁ + m₂ + r ≤ ℓ)
    (hκ : ∀ i, ‖κ i‖ ≤ Cκ / n ^ (ℓ + 1))
    (hΦ : ∀ i, ‖Φ i‖ ≤ CΦ / (n ^ 2 * η))
    (hT₁ : (∑ i, ‖T₁ i‖ ^ 2) ≤
      (CT * Real.sqrt Z / η ^ 2 * initialSquareGain n (m₁ = 1)) ^ 2)
    (hT₂ : (∑ i, ‖T₂ i‖ ^ 2) ≤
      (CT * Real.sqrt Z / η ^ 2 * initialSquareGain n (m₂ = 1)) ^ 2)
    (hT : ∀ j i, ‖T j i‖ ≤ CT / (n ^ 2 * η ^ 2)) :
    ‖∑ i, κ i * Φ i * T₁ i * T₂ i * ∏ j, T j i‖ ≤
      Cκ * CΦ * CT ^ (r + 2) * Z / (n ^ 4 * η ^ 3) := by
  have hnpos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hg₁ := initialSquareGain_nonneg hnpos.le (m₁ = 1)
  have hg₂ := initialSquareGain_nonneg hnpos.le (m₂ = 1)
  have hsum := weighted_product_sum_norm_le κ Φ T₁ T₂ T
    (Cκ / n ^ (ℓ + 1)) (CΦ / (n ^ 2 * η))
    (CT * Real.sqrt Z / η ^ 2 * initialSquareGain n (m₁ = 1))
    (CT * Real.sqrt Z / η ^ 2 * initialSquareGain n (m₂ = 1))
    (fun _ => CT / (n ^ 2 * η ^ 2))
    (by positivity) (by positivity) (by positivity) (by positivity)
    (fun _ => by positivity) hκ hΦ hT₁ hT₂ hT
  have hd := many_differentiated_factors_dimension_gain n hn m₁ m₂ r ℓ hm₁ hm₂ halloc
  have heq :
      (Cκ / n ^ (ℓ + 1)) * (CΦ / (n ^ 2 * η)) *
      (CT * Real.sqrt Z / η ^ 2 * initialSquareGain n (m₁ = 1)) *
      (CT * Real.sqrt Z / η ^ 2 * initialSquareGain n (m₂ = 1)) *
      (CT / (n ^ 2 * η ^ 2)) ^ r =
      (Cκ * CΦ * CT ^ (r + 2) * Z) *
      ((n ^ (ℓ + 1))⁻¹ * initialSquareGain n (m₁ = 1) * initialSquareGain n (m₂ = 1)) *
      (n ^ 2 * η ^ 5)⁻¹ * ((n ^ 2 * η ^ 2)⁻¹) ^ r := by
    simp only [div_eq_mul_inv, mul_pow, mul_inv_rev]
    ring_nf
    rw [Real.sq_sqrt hZ]
    ring
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsum
  rw [heq] at hsum
  calc
    _ ≤ (Cκ * CΦ * CT ^ (r + 2) * Z) *
      ((n ^ (ℓ + 1))⁻¹ * initialSquareGain n (m₁ = 1) * initialSquareGain n (m₂ = 1)) *
      (n ^ 2 * η ^ 5)⁻¹ * ((n ^ 2 * η ^ 2)⁻¹) ^ r := hsum
    _ ≤ (Cκ * CΦ * CT ^ (r + 2) * Z) *
      (n ^ (r + 5))⁻¹ * (n ^ 2 * η ^ 5)⁻¹ * ((n ^ 2 * η ^ 2)⁻¹) ^ r := by
      gcongr
    _ = (Cκ * CΦ * CT ^ (r + 2) * Z) *
      (n ^ (3 * r + 7) * η ^ (2 * r + 5))⁻¹ := by
      simpa only [mul_assoc] using
        congrArg (fun x => (Cκ * CΦ * CT ^ (r + 2) * Z) * x)
          (many_factor_scale_identity n η r)
    _ ≤ (Cκ * CΦ * CT ^ (r + 2) * Z) * (n ^ 4 * η ^ 3)⁻¹ :=
      mul_le_mul_of_nonneg_left (many_factor_weak_scale_gain n η hnpos hη hweak r) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]

end ManyDifferentiatedFactors

section NoDifferentiatedFactor

variable {ι : Type*} [Fintype ι]

/-- Case 1 for cumulants of order at least four. The physical pair count
and the square sum give the extra `N` before the cumulant power is used. -/
theorem higher_order_no_factor_cut_bound (κ Φ : ι → ℂ)
    (n η Z Cκ CΦ : ℝ) (hn : 1 ≤ n) (hη : 0 < η) (hηone : η ≤ 1)
    (hCκ : 0 ≤ Cκ) (hCΦ : 0 ≤ CΦ)
    (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (hcard : (Fintype.card ι : ℝ) ≤ n ^ 4)
    (hκ : ∀ i, ‖κ i‖ ≤ Cκ / n ^ (ℓ + 1))
    (hΦ : (∑ i, ‖Φ i‖ ^ 2) ≤ (CΦ * Real.sqrt Z / η) ^ 2) :
    ‖∑ i, κ i * Φ i‖ ≤ Cκ * CΦ * Real.sqrt Z / (n ^ 2 * η * Real.sqrt η) := by
  have hnpos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hsqrt : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hsqrtone : Real.sqrt η ≤ 1 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hηone⟩
  have hones : (∑ _i : ι, ‖(1 : ℂ)‖ ^ 2) ≤ (n ^ 2) ^ 2 := by
    simpa [← pow_mul] using hcard
  have hsum := weighted_pair_sum_norm_le κ Φ (fun _ => 1)
    (Cκ / n ^ (ℓ + 1)) (CΦ * Real.sqrt Z / η) (n ^ 2)
    (by positivity) (by positivity) (by positivity) hκ hΦ hones
  simp only [mul_one] at hsum
  have hp : n ^ 4 ≤ n ^ (ℓ + 1) := pow_le_pow_right₀ hn (by omega)
  have hdim : n ^ 2 / n ^ (ℓ + 1) ≤ (n ^ 2)⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    simpa [← pow_add] using hp
  calc
    _ ≤ Cκ / n ^ (ℓ + 1) * (CΦ * Real.sqrt Z / η) * n ^ 2 := hsum
    _ = (Cκ * CΦ * Real.sqrt Z / η) * (n ^ 2 / n ^ (ℓ + 1)) := by ring
    _ ≤ (Cκ * CΦ * Real.sqrt Z / η) * (n ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hdim (by positivity)
    _ = Cκ * CΦ * Real.sqrt Z / (n ^ 2 * η) := by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [mul_nonneg (show 0 ≤ n ^ 2 * η by positivity) (sub_nonneg.mpr hsqrtone)])

end NoDifferentiatedFactor

section ThirdCumulantSums

variable {d E : Type*} [Fintype d] [NormedAddCommGroup E]

/-- Summing all block norms costs `N` times the Hilbert--Schmidt norm. -/
theorem sum_block_norm_le_dimension (Y : Matrix d d E) :
    (∑ i, ∑ j, ‖Y i j‖) ≤
      (Fintype.card d : ℝ) * Real.sqrt (physicalBlockEnergy Y) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (d × d))
    (fun _ => (1 : ℝ)) (fun p => ‖Y p.1 p.2‖)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    one_mul, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type] at hcs
  rw [← pow_two, Real.sqrt_sq (Nat.cast_nonneg _)] at hcs
  exact hcs

/-- Summing diagonal block norms costs only `√N` times the full
Hilbert--Schmidt norm. -/
theorem sum_diagonal_block_norm_le (Y : Matrix d d E) :
    (∑ i, ‖Y i i‖) ≤
      Real.sqrt (Fintype.card d : ℝ) * Real.sqrt (physicalBlockEnergy Y) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset d)
    (fun _ => (1 : ℝ)) (fun i => ‖Y i i‖)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (diagonal_block_square_sum_le Y)) (Real.sqrt_nonneg _))

/-- The two alternatives forced by the odd-switch parity argument.
Off-diagonal regular blocks are summed in full Hilbert--Schmidt norm;
repeated diagonal regular blocks cost one extra square-root dimension. -/
theorem third_cumulant_parity_sum_bound (Y : Matrix d d E) (n M δ : ℝ)
    (hn : 0 ≤ n) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hcard : (Fintype.card d : ℝ) ≤ n ^ 2) :
    (∑ i, ∑ j,
      (M ^ 2 * (‖Y i j‖ + ‖Y j i‖) + M * δ * (‖Y i i‖ + ‖Y j j‖))) ≤
      (2 * M ^ 2 * n ^ 2 + 2 * M * δ * n ^ 3) * Real.sqrt (physicalBlockEnergy Y) := by
  have hoff : (∑ i, ∑ j, ‖Y i j‖) ≤ n ^ 2 * Real.sqrt (physicalBlockEnergy Y) :=
    (sum_block_norm_le_dimension Y).trans
      (mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _))
  have hdiag : (∑ i, ‖Y i i‖) ≤ n * Real.sqrt (physicalBlockEnergy Y) :=
    (sum_diagonal_block_norm_le Y).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hn, hcard⟩) (Real.sqrt_nonneg _))
  have hrepeat : (Fintype.card d : ℝ) * (∑ i, ‖Y i i‖) ≤
      n ^ 3 * Real.sqrt (physicalBlockEnergy Y) := by
    calc
      _ ≤ n ^ 2 * (n * Real.sqrt (physicalBlockEnergy Y)) :=
        mul_le_mul hcard hdiag (Finset.sum_nonneg (fun i _ => norm_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  have htranspose : (∑ i, ∑ j, ‖Y j i‖) = ∑ i, ∑ j, ‖Y i j‖ := Finset.sum_comm
  have hexp : (∑ i, ∑ j,
      (M ^ 2 * (‖Y i j‖ + ‖Y j i‖) + M * δ * (‖Y i i‖ + ‖Y j j‖))) =
      2 * M ^ 2 * (∑ i, ∑ j, ‖Y i j‖) +
      2 * M * δ * ((Fintype.card d : ℝ) * ∑ i, ‖Y i i‖) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [htranspose]
    ring
  rw [hexp]
  have h₁ := mul_le_mul_of_nonneg_left hoff (show 0 ≤ 2 * M ^ 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hrepeat (show 0 ≤ 2 * M * δ by positivity)
  nlinarith

end ThirdCumulantSums

section ThirdCumulantScale

/-- Substitution of the off-diagonal gain and the regular
Hilbert--Schmidt estimate in the two parity alternatives, proving the
third-cumulant scale in (3.49)--(3.50). -/
theorem third_cumulant_scale_le (n η Z C M CY CG : ℝ)
    (hn : 0 < n) (hη : 0 < η) (hηone : η ≤ 1)
    (hC : 0 ≤ C) (hCY : 0 ≤ CY) :
    C / n ^ 5 *
      (2 * M ^ 2 * n ^ 2 + 2 * M * (CG / (n * Real.sqrt η)) * n ^ 3) *
      (CY * n / η * Real.sqrt Z) ≤
      (2 * C * CY * (M ^ 2 + M * CG)) * Real.sqrt Z /
        (n ^ 2 * η * Real.sqrt η) := by
  have hs : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hsone : Real.sqrt η ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hηone⟩
  have heq : C / n ^ 5 *
      (2 * M ^ 2 * n ^ 2 + 2 * M * (CG / (n * Real.sqrt η)) * n ^ 3) *
      (CY * n / η * Real.sqrt Z) =
      (2 * C * CY * (M ^ 2 * Real.sqrt η + M * CG)) * Real.sqrt Z /
        (n ^ 2 * η * Real.sqrt η) := by
    field_simp [ne_of_gt hn, ne_of_gt hη, ne_of_gt hs]
    ring
  rw [heq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := mul_le_mul_of_nonneg_left hsone (sq_nonneg M)
  nlinarith

end ThirdCumulantScale

section MomentWeights

variable {ι : Type*} [Fintype ι]

/-- The high-moment variable in (3.12). -/
def regularTraceSize (t : ι → ℂ) : ℝ := Real.sqrt (1 + ∑ i, ‖t i‖ ^ 2)

theorem one_le_regularTraceSize (t : ι → ℂ) : 1 ≤ regularTraceSize t := by
  apply Real.le_sqrt_of_sq_le
  have hh : 0 ≤ ∑ i, ‖t i‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  nlinarith

theorem norm_le_regularTraceSize (t : ι → ℂ) (i : ι) : ‖t i‖ ≤ regularTraceSize t := by
  apply Real.le_sqrt_of_sq_le
  have hh : ‖t i‖ ^ 2 ≤ ∑ j, ‖t j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖t j‖) (Finset.mem_univ i)
  linarith

/-- Equation (3.58), with `q+1` as the article's moment index. -/
theorem high_moment_energy_identity (t : ι → ℂ) (q : ℕ) :
    (∑ i, ‖t i‖ ^ 2 * regularTraceSize t ^ (2 * q)) =
      regularTraceSize t ^ (2 * q + 2) - regularTraceSize t ^ (2 * q) := by
  have hZ : regularTraceSize t ^ 2 = 1 + ∑ i, ‖t i‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [← Finset.sum_mul, pow_add, hZ]
  ring

/-- The undifferentiated high-moment test contributes at most one fewer
power than the target moment. -/
theorem norm_high_moment_test_le (t : ι → ℂ) (q : ℕ) (i : ι) :
    ‖star (t i) * (regularTraceSize t ^ (2 * q) : ℂ)‖ ≤
      regularTraceSize t ^ (2 * q + 1) := by
  have hZ := (zero_le_one.trans (one_le_regularTraceSize t))
  rw [norm_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hZ, pow_succ]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_right (norm_le_regularTraceSize t i) (pow_nonneg hZ _)

end MomentWeights

section ExpectationBounds

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Multiplying a proved cumulant-cut estimate by the remaining
undifferentiated factors and taking expectations adds their moment
orders exactly. This is the passage from the three pointwise cases of
Lemma 3.12 to (3.48). -/
theorem norm_integral_weighted_rpow_le (A F : Ω → ℂ) (Z : Ω → ℝ)
    (C a b : ℝ) (hC : 0 ≤ C) (hZ : ∀ ω, 0 < Z ω)
    (hA : ∀ ω, ‖A ω‖ ≤ C * Z ω ^ a) (hF : ∀ ω, ‖F ω‖ ≤ Z ω ^ b)
    (hAF : Integrable (fun ω => A ω * F ω) μ)
    (hI : Integrable (fun ω => Z ω ^ (a + b)) μ) :
    ‖∫ ω, A ω * F ω ∂μ‖ ≤ C * ∫ ω, Z ω ^ (a + b) ∂μ := by
  calc
    _ ≤ ∫ ω, ‖A ω * F ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, C * Z ω ^ (a + b) ∂μ := by
      apply integral_mono hAF.norm (hI.const_mul C)
      intro ω
      change ‖A ω * F ω‖ ≤ C * Z ω ^ (a + b)
      rw [norm_mul, Real.rpow_add (hZ ω)]
      simpa only [mul_assoc] using
        mul_le_mul (hA ω) (hF ω) (norm_nonneg _) (mul_nonneg hC (Real.rpow_nonneg (hZ ω).le _))
    _ = _ := integral_const_mul _ _

end ExpectationBounds

section ClosingChannels

/-- Equation (3.59), with the arbitrary small domination loss written as
`δ≥1`. The nonregular coordinate contributes no additional leading
moment once its exact coefficient is multiplied out. -/
theorem nonregular_source_product_le (N η δ : ℝ)
    (hN : 0 < N) (hη : 0 < η) (hδ : 1 ≤ δ) (hNη : 1 ≤ N * η) :
    (η + δ / (N * η)) * (δ / (N * η ^ 2)) ≤
      δ ^ 2 * (1 + 1 / (N ^ 2 * η ^ 3)) := by
  have hexp : (η + δ / (N * η)) * (δ / (N * η ^ 2)) =
      δ / (N * η) + δ ^ 2 / (N ^ 2 * η ^ 3) := by
    field_simp
    ring
  have hfirst : δ / (N * η) ≤ δ ^ 2 := by
    calc
      _ ≤ δ / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one hNη
      _ ≤ δ ^ 2 := by simp; nlinarith
  rw [hexp]
  calc
    _ ≤ δ ^ 2 + δ ^ 2 / (N ^ 2 * η ^ 3) := add_le_add_right hfirst _
    _ = _ := by ring

/-- The exact assembly of (3.60) from its three cumulant channels and
the energy identity. `E` is the projected scalar source, `D` the second
cumulant derivative term, and `H` the higher-cumulant contribution. The
input is their separate estimates, not the final high-moment inequality. -/
theorem high_moment_inequality_from_cumulant_channels
    (N η δ C M L₂ L₁ Lhalf E D H R : ℝ)
    (hN : 0 < N) (hη : 0 < η) (hδ : 1 ≤ δ) (hC : 1 ≤ C)
    (hNη : 1 ≤ N * η) (hL₁ : 0 ≤ L₁) (hL₂ : L₂ ≤ L₁)
    (hidentity : M - L₂ = E + D + H + R)
    (hE : E ≤ C * (η + δ / (N * η)) * M +
      C * (1 + (η + δ / (N * η)) * (δ / (N * η ^ 2))) * L₁)
    (hD : D ≤ C * δ * (1 / (N ^ 2 * η ^ 3)) * L₁)
    (hH : H ≤ C * δ * (1 / (N * η * Real.sqrt η)) * Lhalf +
      C * δ * (1 / (N ^ 2 * η ^ 3)) * L₁) :
    M ≤ C * (η + δ / (N * η)) * M +
      (5 * C * δ ^ 3 * (1 + 1 / (N ^ 2 * η ^ 3))) * L₁ +
      C * δ * (1 / (N * η * Real.sqrt η)) * Lhalf + R := by
  let b := 1 / (N ^ 2 * η ^ 3)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hδ0 : 0 ≤ δ := zero_le_one.trans hδ
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hp := nonregular_source_product_le N η δ hN hη hδ hNη
  have hδ2 : δ ≤ δ ^ 2 := by nlinarith
  have hδ3 : δ ^ 2 ≤ δ ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hδ)]
  have hbig : 1 ≤ δ ^ 2 * (1 + b) := by nlinarith [mul_nonneg (sq_nonneg δ) hb]
  have hbd : δ * b ≤ δ ^ 2 * (1 + b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ2) hb]
  have hbase : 1 + C ≤ 2 * C * (δ ^ 2 * (1 + b)) := by
    have hh := mul_le_mul_of_nonneg_left hbig hC0
    nlinarith
  have hcoeff : 1 + C * (1 + (η + δ / (N * η)) * (δ / (N * η ^ 2))) + 2 * C * δ * b ≤
      5 * C * δ ^ 3 * (1 + b) := by
    have hp' := mul_le_mul_of_nonneg_left hp hC0
    have hbd' := mul_le_mul_of_nonneg_left hbd hC0
    have hδ' := mul_le_mul_of_nonneg_left hδ3 (show 0 ≤ 5 * C * (1 + b) by positivity)
    dsimp [b] at hbase hbd' hδ' ⊢
    nlinarith
  have hcoeff' := mul_le_mul_of_nonneg_right hcoeff hL₁
  dsimp [b] at hcoeff'
  nlinarith

end ClosingChannels

end PolynomialWigner
