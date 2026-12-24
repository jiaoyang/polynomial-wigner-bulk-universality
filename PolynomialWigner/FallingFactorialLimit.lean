import PolynomialWigner.LeadingWalkContributions
import Mathlib.Data.Nat.Factorial.BigOperators

/-! The exact injection count has leading term N^r, with the rank r fixed. -/
noncomputable section
open Filter Topology
namespace PolynomialWigner

theorem tendsto_normalized_descFactorial (r : ℕ) :
    Tendsto (fun N : ℕ=>(N.descFactorial r:ℝ)/(N:ℝ)^r) atTop (nhds 1) := by
  have hi : Tendsto (fun N : ℕ=>(N:ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  induction r with
  | zero => simpa only [Nat.descFactorial_zero,Nat.cast_one,pow_zero,div_one] using tendsto_const_nhds
  | succ r ih =>
    have hf : Tendsto (fun N : ℕ=>1-(r:ℝ)*(N:ℝ)⁻¹) atTop (nhds 1) := by
      simpa only [mul_zero,sub_zero] using tendsto_const_nhds.sub (hi.const_mul (r:ℝ))
    have hh := hf.mul ih
    simp only [one_mul] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop r,eventually_gt_atTop 0] with N hNr hN
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hNr,pow_succ]
    have hn : (N:ℝ)≠0 := by positivity
    field_simp [hn]
    ring <;> simp

 theorem tendsto_normalized_descFactorial_complex (r : ℕ) :
    Tendsto (fun N : ℕ=>(N.descFactorial r:ℂ)/(N:ℂ)^r) atTop (nhds 1) := by
  convert Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_normalized_descFactorial r) using 1 <;>
    simp only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_one]

end PolynomialWigner
