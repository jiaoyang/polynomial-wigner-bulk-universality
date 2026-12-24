import PolynomialWigner.WordPatterns
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Dimension comparison of the exact label counts of a walk pattern.
It replaces growing-order enumeration by a Gaussian comparison dimension. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

theorem descFactorial_lower_vertex_bound (d m v : ℕ) (hd : m<d) (hv : v≤m) :
    d*(d-m)^v≤d.descFactorial (v+1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  rw [Nat.succ_descFactorial_succ]
  apply Nat.mul_le_mul_left
  apply (Nat.pow_le_pow_left (show a+1-m≤a+1-v by omega) v).trans
  exact Nat.pow_sub_le_descFactorial a v

/-- A variance factor per new vertex compensates exactly for changing the
matrix dimension. No constant depending on the trace order is introduced. -/
theorem descFactorial_compare_vertex_weights (N d m v : ℕ) (hd : m<d)
    (hv0 : 1≤v) (hv : v≤m+1) {a : ℝ} (ha : 0≤a)
    (hscale : (N:ℝ)*a≤(d-m:ℕ)) :
    (N.descFactorial v:ℝ)*a^(v-1)≤(N:ℝ)/(d:ℝ)*(d.descFactorial v:ℝ) := by
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have he : v=(v-1)+1 := by omega
  have hN : (N.descFactorial v:ℝ)≤(N:ℝ)^v := by exact_mod_cast Nat.descFactorial_le_pow N v
  have hlo : (d:ℝ)*(d-m:ℕ)^(v-1)≤(d.descFactorial v:ℝ) := by
    have hh := descFactorial_lower_vertex_bound d m (v-1) hd (by omega)
    rw [←he] at hh
    exact_mod_cast hh
  calc
    _ ≤ (N:ℝ)^v*a^(v-1) := mul_le_mul_of_nonneg_right hN (pow_nonneg ha _)
    _ = (N:ℝ)*((N:ℝ)*a)^(v-1) := by
      rw [show (N:ℝ)^v=(N:ℝ)^(v-1)*N from by
        simpa only [pow_succ] using congrArg (fun t=>(N:ℝ)^t) he,mul_pow]
      ring
    _ ≤ (N:ℝ)*(d-m:ℕ)^(v-1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ha) hscale _) (Nat.cast_nonneg _)
    _ ≤ (N:ℝ)/(d:ℝ)*(d.descFactorial v:ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hlo (div_nonneg (Nat.cast_nonneg N) hd0.le)
      convert hh using 1 <;> field_simp <;> ring

theorem sum_pattern_dimension_comparison {ι : Type*} (s : Finset ι)
    (v : ι → ℕ) (N d m : ℕ) (hd : m<d)
    (hv : ∀i∈s,1≤v i ∧ v i≤m+1) {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hscale : (N:ℝ)*a≤(d-m:ℕ)) (p : ℕ) :
    (∑i∈s,(N.descFactorial (v i):ℝ)*(a^(v i-1)*b^p))≤
      ((N:ℝ)/(d:ℝ)*b^p)*∑i∈s,(d.descFactorial (v i):ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hh := mul_le_mul_of_nonneg_right
    (descFactorial_compare_vertex_weights N d m (v i) hd (hv i hi).1 (hv i hi).2 ha hscale)
    (pow_nonneg hb p)
  convert hh using 1 <;> ring

end PolynomialWigner
