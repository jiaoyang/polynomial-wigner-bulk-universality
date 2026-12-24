import PolynomialWigner.SchurGridConcentration

/-! Passing the polynomial-grid tail from the N convention to physical size N+1. -/
noncomputable section
namespace PolynomialWigner

 theorem three_polynomial_tail_le_shifted {N : ℕ} (hN : 2≤N) {D : ℝ} (hD : 0≤D) :
    3*(N:ℝ)^(-(2*D+2))≤((N+1:ℕ):ℝ)^(-D) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hbase : ((N+1:ℕ):ℝ)≤(N:ℝ)^2 := by push_cast; nlinarith
  have h₁ : 3*(N:ℝ)^(-(2*D+2))≤(N:ℝ)^(-2*D) := by
    rw [show -(2*D+2)=(-2*D)-2 by ring,Real.rpow_sub hn,Real.rpow_two,←mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
    have hp : 0≤(N:ℝ)^(-2*D) := Real.rpow_nonneg hn.le _
    nlinarith [mul_le_mul_of_nonneg_left (show (3:ℝ)≤(N:ℝ)^2 by nlinarith) hp]
  apply h₁.trans
  have he : (N:ℝ)^(-2*D)=((N:ℝ)^2)^(-D) := by
    rw [←Real.rpow_two,←Real.rpow_mul hn.le]
    congr 1
    ring
  rw [he]
  exact Real.rpow_le_rpow_of_exponent_nonpos (by positivity) hbase (by linarith)

 theorem three_ennreal_tail_le_shifted {N : ℕ} (hN : 2≤N) {D : ℝ} (hD : 0≤D) :
    ENNReal.ofReal ((N:ℝ)^(-(2*D+2)))+ENNReal.ofReal ((N:ℝ)^(-(2*D+2)))+
      ENNReal.ofReal ((N:ℝ)^(-(2*D+2)))≤ENNReal.ofReal (((N+1:ℕ):ℝ)^(-D)) := by
  have hp : 0≤(N:ℝ)^(-(2*D+2)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [←ENNReal.ofReal_add hp hp,←ENNReal.ofReal_add (add_nonneg hp hp) hp]
  apply ENNReal.ofReal_le_ofReal
  simpa only [show (N:ℝ)^(-(2*D+2))+(N:ℝ)^(-(2*D+2))+(N:ℝ)^(-(2*D+2))=
    3*(N:ℝ)^(-(2*D+2)) by ring] using three_polynomial_tail_le_shifted hN hD

end PolynomialWigner
