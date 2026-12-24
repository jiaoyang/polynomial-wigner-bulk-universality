import PolynomialWigner.StochasticLogScale
import Mathlib.Data.Nat.Sqrt

/-! A logarithmic moment order fits below the square-root dimension, while
its geometric tail beats every prescribed inverse polynomial. -/
noncomputable section
open Filter
open scoped Topology
namespace PolynomialWigner

def operatorTailOrder (q N : ℕ) : ℕ := (q+2)*Nat.clog 2 N

 theorem operatorTailOrder_pos (q : ℕ) {N : ℕ} (hN : 2≤N) :
    0<operatorTailOrder q N := Nat.mul_pos (by omega) (Nat.clog_pos (by norm_num) hN)

 theorem eventually_operatorTailOrder_le_sqrt (q : ℕ) :
    ∀ᶠN in atTop,operatorTailOrder q N≤Nat.sqrt N := by
  let A : ℝ := q+2
  have hA : 0<A := by dsimp [A]; positivity
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0<Real.log 2/(2*A) := by positivity
  have hlog := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).bound ha
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlog,
    eventually_constant_le_nat_rpow (2*A) (1/2) (by norm_num),eventually_ge_atTop 1]
    with N hlogN hAN hN
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hnp : (0:ℝ)<N := zero_lt_one.trans_le hn
  have hl : 0≤Real.log (N:ℝ) := Real.log_nonneg hn
  have hlogN' : Real.log (N:ℝ)≤Real.log 2/(2*A)*Real.sqrt N := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hl,
      abs_of_nonneg (Real.rpow_nonneg hnp.le (1/2)),←Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg (N:ℝ))] using hlogN
  have hAN' : 2*A≤Real.sqrt N := by simpa only [←Real.sqrt_eq_rpow] using hAN
  have hc : (Nat.clog 2 N:ℝ)≤Real.log (N:ℝ)/Real.log 2+1 := by
    rw [←Real.natCeil_logb_natCast 2 N]
    simpa only [Real.logb] using (Nat.ceil_lt_add_one
      (Real.logb_nonneg (by norm_num : (1:ℝ)<2) hn)).le
  have hc' : A*(Nat.clog 2 N:ℝ)≤Real.sqrt N := by
    have h1 := mul_le_mul_of_nonneg_left hc hA.le
    have h2 : A*(Real.log (N:ℝ)/Real.log 2)≤Real.sqrt N/2 := by
      have hh := mul_le_mul_of_nonneg_left hlogN' (le_of_lt (div_pos hA hl2))
      convert hh using 1 <;> field_simp <;> ring
    rw [mul_add,mul_one] at h1
    exact h1.trans ((add_le_add h2 ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by simpa only [mul_comm] using hAN'))).trans_eq (by ring))
  have hm : (operatorTailOrder q N:ℝ)≤Real.sqrt N := by
    simpa only [operatorTailOrder,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,A] using hc'
  apply Nat.le_sqrt'.mpr
  have hsq := (sq_le_sq₀ (Nat.cast_nonneg (operatorTailOrder q N)) (Real.sqrt_nonneg (N:ℝ))).mpr hm
  rw [Real.sq_sqrt hnp.le] at hsq
  exact_mod_cast hsq

 theorem operatorTailOrder_geometric_bound (q : ℕ) {N : ℕ} (hN : 0<N) :
    (N:ℝ)/(2:ℝ)^(operatorTailOrder q N)≤((N:ℝ)^(q+1))⁻¹ := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hp : (N:ℝ)≤(2:ℝ)^Nat.clog 2 N := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1<2) N
  have hpow : (N:ℝ)^(q+2)≤(2:ℝ)^(operatorTailOrder q N) := by
    rw [operatorTailOrder,mul_comm,pow_mul]
    exact pow_le_pow_left₀ hn.le hp _
  calc
    _ ≤ (N:ℝ)/(N:ℝ)^(q+2) := div_le_div_of_nonneg_left hn.le (pow_pos hn _) hpow
    _ = _ := by
      rw [show q+2=(q+1)+1 by omega,pow_succ]
      field_simp
      ring

end PolynomialWigner
