import PolynomialWigner.LoopEquations
import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Counting and denominator estimates from scalar resolvent control

These are deterministic estimates on the scalar-local-law event in Lemma 3.3.
Particle counts are over labels, so repeated eigenvalues are retained.
-/
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace PolynomialWigner

/-- Positive Cauchy kernels in the imaginary part of the unnormalized resolvent. -/
def cauchyKernelSum {N : ℕ} (x : Fin N → ℝ) (E t : ℝ) : ℝ :=
  ∑ i, t / ((x i - E) ^ 2 + t ^ 2)

theorem microscopicResolvent_im_eq_cauchyKernelSum {N : ℕ}
    (x : Fin N → ℝ) (center E t : ℝ) :
    (microscopicResolvent x center ((E : ℂ) + (t : ℂ) * Complex.I)).im =
      cauchyKernelSum x E t := by
  rw [microscopicResolvent_im_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.normSq_apply, div_eq_mul_inv, pow_two]

theorem physicalStieltjes_im_eq_cauchyKernelSum {N : ℕ}
    (x : Fin N → ℝ) (E t : ℝ) :
    (physicalStieltjes x ((E : ℂ) + (t : ℂ) * Complex.I)).im =
      (N : ℝ)⁻¹ * cauchyKernelSum x E t := by
  have h := microscopicResolvent_im_eq_cauchyKernelSum x 0 E t
  simp only [microscopicResolvent, Complex.ofReal_zero, sub_zero] at h
  simp only [physicalStieltjes, Complex.mul_im, Complex.inv_im, Complex.natCast_im,
    neg_zero, zero_div, zero_mul, add_zero, Complex.inv_re, Complex.natCast_re,
    Complex.normSq_natCast]
  rw [h]
  congr 1
  by_cases hN : N = 0
  · simp [hN]
  · have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    field_simp

theorem particleCount_le_cauchyKernelSum {N : ℕ} (x : Fin N → ℝ)
    (E t : ℝ) (ht : 0 < t) :
    particleCount x (E - t) (E + t) ≤ 2 * t * cauchyKernelSum x E t := by
  unfold particleCount cauchyKernelSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hd : 0 < (x i - E) ^ 2 + t ^ 2 := by positivity
  by_cases hx : x i ∈ Set.Icc (E - t) (E + t)
  · rw [if_pos hx]
    have ha : |x i - E| ≤ t := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hs : (x i - E) ^ 2 ≤ t ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [← mul_div_assoc, le_div_iff₀ hd]
    nlinarith
  · rw [if_neg hx]
    positivity

/-- The local-law bound on the averaged imaginary part implies the local count
bound, with its exact deterministic factor `2 N t`. -/
theorem particleCount_le_of_physicalStieltjes_im_le {N : ℕ} (hN : N ≠ 0)
    (x : Fin N → ℝ) (E t C : ℝ) (ht : 0 < t)
    (hm : (physicalStieltjes x ((E : ℂ) + (t : ℂ) * Complex.I)).im ≤ C) :
    particleCount x (E - t) (E + t) ≤ 2 * (N : ℝ) * t * C := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [physicalStieltjes_im_eq_cauchyKernelSum] at hm
  have hs : cauchyKernelSum x E t ≤ (N : ℝ) * C := by
    have h := mul_le_mul_of_nonneg_left hm hn.le
    simpa only [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hn), one_mul] using h
  apply (particleCount_le_cauchyKernelSum x E t ht).trans
  nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * t by positivity)]

/-- Number of nonnegative radii below a cutoff. -/
def radiusCount {N : ℕ} (r : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if r i ≤ t then 1 else 0

theorem radiusCount_abs_sub {N : ℕ} (x : Fin N → ℝ) (E t : ℝ) :
    radiusCount (fun i => |x i - E|) t = particleCount x (E - t) (E + t) := by
  unfold radiusCount particleCount
  apply Finset.sum_congr rfl
  intro i _
  have heq : |x i - E| ≤ t ↔ x i ∈ Set.Icc (E - t) (E + t) := by
    rw [abs_le, Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simp only [heq]

theorem radiusCount_nonneg {N : ℕ} (r : Fin N → ℝ) (t : ℝ) : 0 ≤ radiusCount r t := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> norm_num

theorem radiusCount_le_card {N : ℕ} (r : Fin N → ℝ) (t : ℝ) : radiusCount r t ≤ N := by
  calc
    radiusCount r t ≤ ∑ _i : Fin N, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> norm_num
    _ = N := by simp

/-- A finite dyadic covering controls the inverse-square tail by cumulative counts. -/
theorem inverseSquareTail_le_dyadic_counts {N J : ℕ}
    (r : Fin N → ℝ) (t : ℝ) (ht : 0 < t)
    (hJ : ∀ i, r i < (2 : ℝ) ^ J * t) :
    (∑ i, if t < r i then 1 / r i ^ 2 else 0) ≤
      ∑ j ∈ Finset.range J,
        radiusCount r ((2 : ℝ) ^ (j + 1) * t) / ((2 : ℝ) ^ j * t) ^ 2 := by
  classical
  have hp (i : Fin N) :
      (if t < r i then 1 / r i ^ 2 else 0) ≤
        ∑ j ∈ Finset.range J,
          (if r i ≤ (2 : ℝ) ^ (j + 1) * t then 1 else 0) /
            ((2 : ℝ) ^ j * t) ^ 2 := by
    have hn (j : ℕ) : 0 ≤
        (if r i ≤ (2 : ℝ) ^ (j + 1) * t then 1 else 0) /
          ((2 : ℝ) ^ j * t) ^ 2 := by split_ifs <;> positivity
    by_cases hi : t < r i
    · rw [if_pos hi]
      obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near
        (show (1 : ℝ) ≤ r i / t by rw [le_div_iff₀ ht]; linarith) (by norm_num : (1 : ℝ) < 2)
      have hlo : (2 : ℝ) ^ k * t ≤ r i := (le_div_iff₀ ht).mp hk
      have hhi : r i < (2 : ℝ) ^ (k + 1) * t := (div_lt_iff₀ ht).mp hk'
      have hkJ : k < J := by
        by_contra! h
        have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h) ht.le
        linarith [hJ i]
      have hsq : ((2 : ℝ) ^ k * t) ^ 2 ≤ r i ^ 2 := by
        gcongr
      calc
        1 / r i ^ 2 ≤ 1 / ((2 : ℝ) ^ k * t) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) hsq
        _ = (if r i ≤ (2 : ℝ) ^ (k + 1) * t then 1 else 0) /
            ((2 : ℝ) ^ k * t) ^ 2 := by rw [if_pos hhi.le]
        _ ≤ ∑ j ∈ Finset.range J,
            (if r i ≤ (2 : ℝ) ^ (j + 1) * t then 1 else 0) /
              ((2 : ℝ) ^ j * t) ^ 2 :=
          Finset.single_le_sum (fun j _ => hn j) (Finset.mem_range.mpr hkJ)
    · rw [if_neg hi]
      exact Finset.sum_nonneg (fun j _ => hn j)
  apply (Finset.sum_le_sum (fun i _ => hp i)).trans_eq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_div]
  rfl

/-- A finite dyadic covering controls any natural inverse-power tail by cumulative counts. -/
theorem inversePowerTail_le_dyadic_counts {N J : ℕ}
    (r : Fin N → ℝ) (t : ℝ) (ht : 0 < t)
    (hJ : ∀ i, r i < (2 : ℝ) ^ J * t) (q : ℕ) :
    (∑ i, if t < r i then 1 / r i ^ q else 0) ≤
      ∑ j ∈ Finset.range J,
        radiusCount r ((2 : ℝ) ^ (j + 1) * t) / ((2 : ℝ) ^ j * t) ^ q := by
  classical
  have hp (i : Fin N) :
      (if t < r i then 1 / r i ^ q else 0) ≤
        ∑ j ∈ Finset.range J,
          (if r i ≤ (2 : ℝ) ^ (j + 1) * t then 1 else 0) /
            ((2 : ℝ) ^ j * t) ^ q := by
    have hn (j : ℕ) : 0 ≤
        (if r i ≤ (2 : ℝ) ^ (j + 1) * t then 1 else 0) /
          ((2 : ℝ) ^ j * t) ^ q := by split_ifs <;> positivity
    by_cases hi : t < r i
    · rw [if_pos hi]
      obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near
        (show (1 : ℝ) ≤ r i / t by rw [le_div_iff₀ ht]; linarith) (by norm_num : (1 : ℝ) < 2)
      have hlo : (2 : ℝ) ^ k * t ≤ r i := (le_div_iff₀ ht).mp hk
      have hhi : r i < (2 : ℝ) ^ (k + 1) * t := (div_lt_iff₀ ht).mp hk'
      have hkJ : k < J := by
        by_contra! h
        have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h) ht.le
        linarith [hJ i]
      have hsq : ((2 : ℝ) ^ k * t) ^ q ≤ r i ^ q := by
        gcongr
      calc
        1 / r i ^ q ≤ 1 / ((2 : ℝ) ^ k * t) ^ q :=
          one_div_le_one_div_of_le (by positivity) hsq
        _ = (if r i ≤ (2 : ℝ) ^ (k + 1) * t then 1 else 0) /
            ((2 : ℝ) ^ k * t) ^ q := by rw [if_pos hhi.le]
        _ ≤ ∑ j ∈ Finset.range J,
            (if r i ≤ (2 : ℝ) ^ (j + 1) * t then 1 else 0) /
              ((2 : ℝ) ^ j * t) ^ q :=
          Finset.single_le_sum (fun j _ => hn j) (Finset.mem_range.mpr hkJ)
    · rw [if_neg hi]
      exact Finset.sum_nonneg (fun j _ => hn j)
  apply (Finset.sum_le_sum (fun i _ => hp i)).trans_eq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_div]
  rfl

/-- Linear cumulative-count control gives the inverse-square tail with an
explicit universal constant. No tail estimate is assumed. -/
theorem inverseSquareTail_le_of_count_bound {N : ℕ}
    (r : Fin N → ℝ) (t A : ℝ) (ht : 0 < t) (hA : 0 ≤ A)
    (hcount : ∀ u : ℝ, t ≤ u → radiusCount r u ≤ A * u) :
    (∑ i, if t < r i then 1 / r i ^ 2 else 0) ≤ 4 * A / t := by
  classical
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt
    ((∑ i, |r i|) / t + 1) (by norm_num : (1 : ℝ) < 2)
  have hJ' (i) : r i < (2 : ℝ) ^ J * t := by
    have hi := Finset.single_le_sum (fun i _ => abs_nonneg (r i)) (Finset.mem_univ i)
    have hdiv := div_le_div_of_nonneg_right ((le_abs_self (r i)).trans hi) ht.le
    have hh := (lt_of_le_of_lt (by linarith :
      r i / t ≤ (∑ i, |r i|) / t + 1) hJ)
    exact (div_lt_iff₀ ht).mp hh
  apply (inverseSquareTail_le_dyadic_counts r t ht hJ').trans
  have hterm (j : ℕ) :
      radiusCount r ((2 : ℝ) ^ (j + 1) * t) / ((2 : ℝ) ^ j * t) ^ 2 ≤
        (2 * A / t) * (1 / 2 : ℝ) ^ j := by
    have htu : t ≤ (2 : ℝ) ^ (j + 1) * t := by
      exact le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
    apply (div_le_div_of_nonneg_right (hcount _ htu) (by positivity)).trans_eq
    rw [pow_succ, div_pow, one_pow]
    field_simp
    ring
  calc
    (∑ j ∈ Finset.range J,
        radiusCount r ((2 : ℝ) ^ (j + 1) * t) / ((2 : ℝ) ^ j * t) ^ 2) ≤
        ∑ j ∈ Finset.range J, (2 * A / t) * (1 / 2 : ℝ) ^ j :=
      Finset.sum_le_sum (fun j _ => hterm j)
    _ = (2 * A / t) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := (Finset.mul_sum ..).symm
    _ ≤ (2 * A / t) * 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hg := geom_sum_Ico_le_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (m := 0) (n := J)
      norm_num at hg ⊢
      exact hg
    _ = 4 * A / t := by ring

/-- The trivial total count extends local cumulative-count control to every larger
radius, with only the deterministic loss `N / t₀`. -/
theorem radiusCount_le_all_radii_of_local_bound {N : ℕ}
    (r : Fin N → ℝ) (t t₀ A : ℝ) (ht : 0 < t) (ht₀ : 0 < t₀) (hA : 0 ≤ A)
    (hcount : ∀ u : ℝ, t ≤ u → u ≤ t₀ → radiusCount r u ≤ A * u) :
    ∀ u : ℝ, t ≤ u → radiusCount r u ≤ (A + (N : ℝ) / t₀) * u := by
  intro u hu
  have hu0 : 0 ≤ u := ht.le.trans hu
  by_cases hut : u ≤ t₀
  · apply (hcount u hu hut).trans
    have hn : 0 ≤ (N : ℝ) / t₀ := by positivity
    nlinarith
  · apply (radiusCount_le_card r u).trans
    have hNu : (N : ℝ) ≤ ((N : ℝ) / t₀) * u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht₀]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hut) (Nat.cast_nonneg N)
    nlinarith [mul_nonneg hA hu0]

/-- Exact deterministic version of the `q = 2` tail bound in Lemma 3.3. -/
theorem inverseSquareTail_le_of_local_count_bound {N : ℕ}
    (x : Fin N → ℝ) (E t t₀ C : ℝ) (ht : 0 < t) (ht₀ : 0 < t₀) (hC : 0 ≤ C)
    (hcount : ∀ u : ℝ, t ≤ u → u ≤ t₀ →
      particleCount x (E - u) (E + u) ≤ C * (N : ℝ) * u) :
    (∑ i, if t < |x i - E| then 1 / |x i - E| ^ 2 else 0) ≤
      4 * (C * (N : ℝ) + (N : ℝ) / t₀) / t := by
  apply inverseSquareTail_le_of_count_bound (fun i => |x i - E|) t _ ht (by positivity)
  apply radiusCount_le_all_radii_of_local_bound _ t t₀ _ ht ht₀ (by positivity)
  intro u hu hut
  rw [radiusCount_abs_sub]
  exact hcount u hu hut

/-- The inverse-square tail is derived directly from scalar averaged-resolvent
control on the local-law interval. -/
theorem inverseSquareTail_le_of_physicalStieltjes_im_le {N : ℕ} (hN : N ≠ 0)
    (x : Fin N → ℝ) (E t t₀ C : ℝ) (ht : 0 < t) (ht₀ : 0 < t₀) (hC : 0 ≤ C)
    (hm : ∀ u : ℝ, t ≤ u → u ≤ t₀ →
      (physicalStieltjes x ((E : ℂ) + (u : ℂ) * Complex.I)).im ≤ C) :
    (∑ i, if t < |x i - E| then 1 / |x i - E| ^ 2 else 0) ≤
      4 * (2 * C * (N : ℝ) + (N : ℝ) / t₀) / t := by
  apply inverseSquareTail_le_of_local_count_bound x E t t₀ (2 * C) ht ht₀ (by positivity)
  intro u hu hut
  have h := particleCount_le_of_physicalStieltjes_im_le hN x E u C (lt_of_lt_of_le ht hu)
    (hm u hu hut)
  nlinarith

/-- Higher natural inverse powers follow from the inverse-square bound, without
any additional probabilistic input. -/
theorem inversePowerTail_le_of_count_bound {N : ℕ}
    (r : Fin N → ℝ) (t A : ℝ) (ht : 0 < t) (hA : 0 ≤ A)
    (hcount : ∀ u : ℝ, t ≤ u → radiusCount r u ≤ A * u) (q : ℕ) :
    (∑ i, if t < r i then 1 / r i ^ (q + 2) else 0) ≤
      4 * A / t ^ (q + 1) := by
  have hp (i) : (if t < r i then 1 / r i ^ (q + 2) else 0) ≤
      (1 / t ^ q) * (if t < r i then 1 / r i ^ 2 else 0) := by
    by_cases hi : t < r i
    · have hri : 0 < r i := ht.trans hi
      simp only [if_pos hi, pow_add, one_div_mul_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hi.le q) (sq_nonneg _)
    · simp [hi]
  calc
    (∑ i, if t < r i then 1 / r i ^ (q + 2) else 0) ≤
        ∑ i, (1 / t ^ q) * (if t < r i then 1 / r i ^ 2 else 0) :=
      Finset.sum_le_sum (fun i _ => hp i)
    _ = (1 / t ^ q) * ∑ i, if t < r i then 1 / r i ^ 2 else 0 := (Finset.mul_sum ..).symm
    _ ≤ (1 / t ^ q) * (4 * A / t) :=
      mul_le_mul_of_nonneg_left (inverseSquareTail_le_of_count_bound r t A ht hA hcount)
        (by positivity)
    _ = 4 * A / t ^ (q + 1) := by rw [pow_succ]; field_simp

/-- Moving a spectral parameter by at most half the distance to the reference
energy preserves half of every exterior denominator. -/
theorem half_distance_le_spectral_denominator (a E : ℝ) (z : ℂ)
    (hz : ‖z - (E : ℂ)‖ ≤ |a - E| / 2) :
    |a - E| / 2 ≤ ‖(a : ℂ) - z‖ := by
  have h := norm_sub_norm_le ((a : ℂ) - (E : ℂ)) (z - (E : ℂ))
  have heq : ((a : ℂ) - (E : ℂ)) - (z - (E : ℂ)) = (a : ℂ) - z := by ring
  rw [heq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  linarith

/-- The pointwise exterior resolvent-difference estimate (4.13), valid in either
half-plane and for mixed half-plane parameters. -/
theorem reciprocal_difference_tail_bound (a E : ℝ) (z w : ℂ)
    (hr : 0 < |a - E|)
    (hz : ‖z - (E : ℂ)‖ ≤ |a - E| / 2)
    (hw : ‖w - (E : ℂ)‖ ≤ |a - E| / 2) :
    ‖((a : ℂ) - z)⁻¹ - ((a : ℂ) - w)⁻¹‖ ≤
      4 * ‖z - w‖ / |a - E| ^ 2 := by
  have hza := half_distance_le_spectral_denominator a E z hz
  have hwa := half_distance_le_spectral_denominator a E w hw
  have hzn : (a : ℂ) - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hza)
  have hwn : (a : ℂ) - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hwa)
  have hd : |a - E| ^ 2 / 4 ≤ ‖(a : ℂ) - z‖ * ‖(a : ℂ) - w‖ := by
    have h := mul_le_mul hza hwa (by positivity) (norm_nonneg _)
    nlinarith
  rw [inv_sub_inv hzn hwn]
  have heq : ((a : ℂ) - w) - ((a : ℂ) - z) = z - w := by ring
  rw [heq, norm_div, norm_mul]
  calc
    ‖z - w‖ / (‖(a : ℂ) - z‖ * ‖(a : ℂ) - w‖) ≤
        ‖z - w‖ / (|a - E| ^ 2 / 4) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hd
    _ = 4 * ‖z - w‖ / |a - E| ^ 2 := by ring

/-- Summing the exterior comparison denominators uses only the proved dyadic
tail bound. This is the deterministic tail step in Proposition 4.2. -/
theorem sum_reciprocal_difference_tail_le {N : ℕ}
    (x : Fin N → ℝ) (E t A : ℝ) (z w : ℂ) (ht : 0 < t) (hA : 0 ≤ A)
    (hz : ‖z - (E : ℂ)‖ ≤ t / 2) (hw : ‖w - (E : ℂ)‖ ≤ t / 2)
    (hcount : ∀ u : ℝ, t ≤ u →
      particleCount x (E - u) (E + u) ≤ A * u) :
    (∑ i, if t < |x i - E| then
      ‖((x i : ℂ) - z)⁻¹ - ((x i : ℂ) - w)⁻¹‖ else 0) ≤
      16 * A * ‖z - w‖ / t := by
  have hc : ∀ u : ℝ, t ≤ u → radiusCount (fun i => |x i - E|) u ≤ A * u := by
    intro u hu
    rw [radiusCount_abs_sub]
    exact hcount u hu
  have hp (i) :
      (if t < |x i - E| then ‖((x i : ℂ) - z)⁻¹ - ((x i : ℂ) - w)⁻¹‖ else 0) ≤
        4 * ‖z - w‖ * (if t < |x i - E| then 1 / |x i - E| ^ 2 else 0) := by
    by_cases hi : t < |x i - E|
    · simp only [if_pos hi]
      have h := reciprocal_difference_tail_bound (x i) E z w (ht.trans hi)
        (by linarith) (by linarith)
      simpa only [mul_one_div] using h
    · simp [hi]
  calc
    (∑ i, if t < |x i - E| then
        ‖((x i : ℂ) - z)⁻¹ - ((x i : ℂ) - w)⁻¹‖ else 0) ≤
        ∑ i, 4 * ‖z - w‖ * (if t < |x i - E| then 1 / |x i - E| ^ 2 else 0) :=
      Finset.sum_le_sum (fun i _ => hp i)
    _ = 4 * ‖z - w‖ * (∑ i, if t < |x i - E| then 1 / |x i - E| ^ 2 else 0) :=
      (Finset.mul_sum ..).symm
    _ ≤ 4 * ‖z - w‖ * (4 * A / t) :=
      mul_le_mul_of_nonneg_left
        (inverseSquareTail_le_of_count_bound (fun i => |x i - E|) t A ht hA hc) (by positivity)
    _ = 16 * A * ‖z - w‖ / t := by ring

/-- The reciprocal-square denominator sum at a microscopic parameter is bounded
by the inner-window count and the proved inverse-square tail. -/
theorem sum_norm_reciprocal_sq_le_of_count_bound {N : ℕ}
    (x : Fin N → ℝ) (E t A : ℝ) (z : ℂ) (ht : 0 < t) (hA : 0 ≤ A)
    (hzi : z.im ≠ 0) (hz : ‖z - (E : ℂ)‖ ≤ t / 2)
    (hcount : ∀ u : ℝ, t ≤ u →
      particleCount x (E - u) (E + u) ≤ A * u) :
    (∑ i, ‖((x i : ℂ) - z)⁻¹‖ ^ 2) ≤
      A * t / |z.im| ^ 2 + 16 * A / t := by
  classical
  have hc : ∀ u : ℝ, t ≤ u → radiusCount (fun i => |x i - E|) u ≤ A * u := by
    intro u hu
    rw [radiusCount_abs_sub]
    exact hcount u hu
  have hp (i) : ‖((x i : ℂ) - z)⁻¹‖ ^ 2 ≤
      (if |x i - E| ≤ t then 1 else 0) / |z.im| ^ 2 +
        4 * (if t < |x i - E| then 1 / |x i - E| ^ 2 else 0) := by
    by_cases hi : |x i - E| ≤ t
    · simp only [if_pos hi, if_neg (not_lt_of_ge hi), mul_zero, add_zero]
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_reciprocal_le_im (x i) hzi) 2
      simpa only [div_pow, one_pow] using h
    · have hi' : t < |x i - E| := lt_of_not_ge hi
      simp only [if_neg hi, if_pos hi', zero_div, zero_add, mul_one_div]
      have hd := half_distance_le_spectral_denominator (x i) E z (by linarith)
      have hr : 0 < |x i - E| := ht.trans hi'
      have hsq : |x i - E| ^ 2 / 4 ≤ ‖(x i : ℂ) - z‖ ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity : 0 ≤ |x i - E| / 2) hd 2
        nlinarith
      calc
        ‖((x i : ℂ) - z)⁻¹‖ ^ 2 = 1 / ‖(x i : ℂ) - z‖ ^ 2 := by
          rw [norm_inv, inv_pow, one_div]
        _ ≤ 1 / (|x i - E| ^ 2 / 4) := one_div_le_one_div_of_le (by positivity) hsq
        _ = 4 / |x i - E| ^ 2 := by ring
  calc
    (∑ i, ‖((x i : ℂ) - z)⁻¹‖ ^ 2) ≤
        ∑ i, ((if |x i - E| ≤ t then 1 else 0) / |z.im| ^ 2 +
          4 * (if t < |x i - E| then 1 / |x i - E| ^ 2 else 0)) :=
      Finset.sum_le_sum (fun i _ => hp i)
    _ = radiusCount (fun i => |x i - E|) t / |z.im| ^ 2 +
        4 * ∑ i, if t < |x i - E| then 1 / |x i - E| ^ 2 else 0 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      rfl
    _ ≤ A * t / |z.im| ^ 2 + 4 * (4 * A / t) :=
      add_le_add (div_le_div_of_nonneg_right (hc t le_rfl) (by positivity))
        (mul_le_mul_of_nonneg_left
          (inverseSquareTail_le_of_count_bound (fun i => |x i - E|) t A ht hA hc) (by norm_num))
    _ = A * t / |z.im| ^ 2 + 16 * A / t := by ring

/-- Every fixed natural denominator power at least two is controlled on the same
event, including parameters below the local-law scale and in either half-plane. -/
theorem sum_norm_reciprocal_pow_le_of_count_bound {N : ℕ}
    (x : Fin N → ℝ) (E t A : ℝ) (z : ℂ) (ht : 0 < t) (hA : 0 ≤ A)
    (hzi : z.im ≠ 0) (hz : ‖z - (E : ℂ)‖ ≤ t / 2)
    (hcount : ∀ u : ℝ, t ≤ u →
      particleCount x (E - u) (E + u) ≤ A * u) (q : ℕ) :
    (∑ i, ‖((x i : ℂ) - z)⁻¹‖ ^ (q + 2)) ≤
      A * t / |z.im| ^ (q + 2) + 16 * A / (t * |z.im| ^ q) := by
  have hp (i) : ‖((x i : ℂ) - z)⁻¹‖ ^ (q + 2) ≤
      (1 / |z.im| ^ q) * ‖((x i : ℂ) - z)⁻¹‖ ^ 2 := by
    rw [pow_add]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_reciprocal_le_im (x i) hzi) q
    simpa only [div_pow, one_pow] using mul_le_mul_of_nonneg_right h (sq_nonneg _)
  calc
    (∑ i, ‖((x i : ℂ) - z)⁻¹‖ ^ (q + 2)) ≤
        ∑ i, (1 / |z.im| ^ q) * ‖((x i : ℂ) - z)⁻¹‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => hp i)
    _ = (1 / |z.im| ^ q) * ∑ i, ‖((x i : ℂ) - z)⁻¹‖ ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ (1 / |z.im| ^ q) * (A * t / |z.im| ^ 2 + 16 * A / t) :=
      mul_le_mul_of_nonneg_left
        (sum_norm_reciprocal_sq_le_of_count_bound x E t A z ht hA hzi hz hcount) (by positivity)
    _ = A * t / |z.im| ^ (q + 2) + 16 * A / (t * |z.im| ^ q) := by
      rw [pow_add]
      ring

/-- For the first denominator power the dyadic annuli each contribute a bounded
amount, yielding the logarithmic number of annuli rather than a geometric sum. -/
theorem inverseFirstPowerTail_le_of_count_bound {N J : ℕ}
    (r : Fin N → ℝ) (t A : ℝ) (ht : 0 < t) (_hA : 0 ≤ A)
    (hJ : ∀ i, r i < (2 : ℝ) ^ J * t)
    (hcount : ∀ u : ℝ, t ≤ u → radiusCount r u ≤ A * u) :
    (∑ i, if t < r i then 1 / r i else 0) ≤ 2 * A * (J : ℝ) := by
  have hdy := inversePowerTail_le_dyadic_counts r t ht hJ 1
  simp only [pow_one] at hdy
  apply hdy.trans
  have hp (j : ℕ) :
      radiusCount r ((2 : ℝ) ^ (j + 1) * t) / ((2 : ℝ) ^ j * t) ≤ 2 * A := by
    have htu : t ≤ (2 : ℝ) ^ (j + 1) * t :=
      le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
    apply (div_le_div_of_nonneg_right (hcount _ htu) (by positivity)).trans_eq
    rw [pow_succ]
    field_simp
    ring
  calc
    (∑ j ∈ Finset.range J,
      radiusCount r ((2 : ℝ) ^ (j + 1) * t) / ((2 : ℝ) ^ j * t)) ≤
        ∑ _j ∈ Finset.range J, 2 * A := Finset.sum_le_sum (fun j _ => hp j)
    _ = 2 * A * (J : ℝ) := by simp; ring

/-- The first-power microscopic denominator sum, with the explicit dyadic
annulus count. Taking `J` logarithmic in the spectral diameter is the first case
of (3.7); no microscopic local-law hypothesis is used. -/
theorem sum_norm_reciprocal_le_of_count_bound {N J : ℕ}
    (x : Fin N → ℝ) (E t A : ℝ) (z : ℂ) (ht : 0 < t) (hA : 0 ≤ A)
    (hzi : z.im ≠ 0) (hz : ‖z - (E : ℂ)‖ ≤ t / 2)
    (hJ : ∀ i, |x i - E| < (2 : ℝ) ^ J * t)
    (hcount : ∀ u : ℝ, t ≤ u →
      particleCount x (E - u) (E + u) ≤ A * u) :
    (∑ i, ‖((x i : ℂ) - z)⁻¹‖) ≤
      A * t / |z.im| + 4 * A * (J : ℝ) := by
  classical
  have hc : ∀ u : ℝ, t ≤ u → radiusCount (fun i => |x i - E|) u ≤ A * u := by
    intro u hu
    rw [radiusCount_abs_sub]
    exact hcount u hu
  have hp (i) : ‖((x i : ℂ) - z)⁻¹‖ ≤
      (if |x i - E| ≤ t then 1 else 0) / |z.im| +
        2 * (if t < |x i - E| then 1 / |x i - E| else 0) := by
    by_cases hi : |x i - E| ≤ t
    · simp only [if_pos hi, if_neg (not_lt_of_ge hi), mul_zero, add_zero]
      exact norm_reciprocal_le_im (x i) hzi
    · have hi' : t < |x i - E| := lt_of_not_ge hi
      simp only [if_neg hi, if_pos hi', zero_div, zero_add, mul_one_div]
      have hd := half_distance_le_spectral_denominator (x i) E z (by linarith)
      have hr : 0 < |x i - E| := ht.trans hi'
      calc
        ‖((x i : ℂ) - z)⁻¹‖ = 1 / ‖(x i : ℂ) - z‖ := by rw [norm_inv, one_div]
        _ ≤ 1 / (|x i - E| / 2) := one_div_le_one_div_of_le (by positivity) hd
        _ = 2 / |x i - E| := by ring
  calc
    (∑ i, ‖((x i : ℂ) - z)⁻¹‖) ≤
        ∑ i, ((if |x i - E| ≤ t then 1 else 0) / |z.im| +
          2 * (if t < |x i - E| then 1 / |x i - E| else 0)) :=
      Finset.sum_le_sum (fun i _ => hp i)
    _ = radiusCount (fun i => |x i - E|) t / |z.im| +
        2 * ∑ i, if t < |x i - E| then 1 / |x i - E| else 0 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      rfl
    _ ≤ A * t / |z.im| + 2 * (2 * A * (J : ℝ)) :=
      add_le_add (div_le_div_of_nonneg_right (hc t le_rfl) (by positivity))
        (mul_le_mul_of_nonneg_left
          (inverseFirstPowerTail_le_of_count_bound (fun i => |x i - E|) t A ht hA hJ hc)
          (by norm_num))
    _ = A * t / |z.im| + 4 * A * (J : ℝ) := by ring

end PolynomialWigner
