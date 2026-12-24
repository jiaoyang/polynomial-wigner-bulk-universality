import PolynomialWigner.SharpEntrywisePowerBudget
import PolynomialWigner.StochasticClosure

noncomputable section
open Filter
open scoped Topology
namespace PolynomialWigner

theorem squareRootScale_le_lowerHeight {n γ e η : ℝ} (hn : 0 < n)
    (hη : n^(γ-1) ≤ η) :
    n^e/(Real.sqrt n*Real.sqrt η) ≤ n^(e-γ/2) := by
  have ht : 0 < n^(γ-1) := Real.rpow_pos_of_pos hn _
  have hηp := ht.trans_le hη
  calc
    _ ≤ n^e/(Real.sqrt n*Real.sqrt (n^(γ-1))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hη) (Real.sqrt_nonneg n))
    _ = _ := by
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hn.le,
        ← Real.rpow_add hn,← Real.rpow_sub hn]
      congr 1
      ring

theorem eventually_nat_rpow_mul_constant_le {e ε : ℝ} (heε : e < ε)
    (C : ℝ) : ∀ᶠ N : ℕ in atTop,C*(N:ℝ)^e ≤ (N:ℝ)^ε := by
  filter_upwards [eventually_constant_le_nat_rpow C (ε-e) (sub_pos.mpr heε),
    eventually_ge_atTop 1] with N hC hN
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    _ ≤ (N:ℝ)^(ε-e)*(N:ℝ)^e := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hn.le _)
    _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring

theorem eventually_nat_rpow_negative_small {a : ℝ} (ha : a < 0)
    (C : ℝ) {r : ℝ} (hr : 0 < r) : ∀ᶠ N : ℕ in atTop,C*(N:ℝ)^a ≤ r := by
  have ht : Tendsto (fun N : ℕ=>C*(N:ℝ)^a) atTop (𝓝 0) := by
    simpa only [neg_neg,mul_zero] using (tendsto_const_nhds (x:=C)).mul
      ((tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  exact (ht.eventually (gt_mem_nhds hr)).mono (fun _ hh=>hh.le)

end PolynomialWigner
