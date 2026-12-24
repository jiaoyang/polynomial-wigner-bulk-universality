import PolynomialWigner.BranchPowerBudget

/-! Scalar square-root simplifications for the actual Schur-source envelopes. -/
noncomputable section
namespace PolynomialWigner

theorem schur_row_scale_le {t A m : ℝ} (ht : 0<t) (ht1 : t≤1) (hm : 0≤m) :
    2*A^2+2*A^2*m/t≤2*(m+1)*A^2/t := by
  apply (le_div_iff₀ ht).mpr
  have he : (2*A^2+2*A^2*m/t)*t=2*A^2*t+2*A^2*m := by field_simp <;> ring
  rw [he]
  nlinarith [sq_nonneg A,mul_le_mul_of_nonneg_left ht1 (by positivity : 0≤2*A^2)]

theorem quadratic_sqrt_scale_le {K D n t A m : ℝ}
    (hK : 0≤K) (hD : 0≤D) (hn : 0<n) (ht : 0<t) (ht1 : t≤1)
    (hA : 0≤A) (hm : 0≤m) :
    A*Real.sqrt (K*(n*D*(2*A^2+2*A^2*m/t)))/n≤
      Real.sqrt (2*K*D*(m+1))*A^2/(Real.sqrt n*Real.sqrt t) := by
  have hrow := schur_row_scale_le (A:=A) ht ht1 hm
  have hC : 0≤2*K*D*(m+1) := by positivity
  calc
    _≤A*Real.sqrt (K*(n*D*(2*(m+1)*A^2/t)))/n := by gcongr
    _=A*Real.sqrt ((2*K*D*(m+1))*(n*A^2/t))/n := by congr 3; ring
    _=A*(Real.sqrt (2*K*D*(m+1))*(Real.sqrt n*A/Real.sqrt t))/n := by
      rw [Real.sqrt_mul hC,Real.sqrt_div (mul_nonneg hn.le (sq_nonneg A)),
        Real.sqrt_mul hn.le,Real.sqrt_sq hA]
    _=(Real.sqrt (2*K*D*(m+1))*A^2/Real.sqrt t)*(Real.sqrt n/n) := by ring
    _=_ := by rw [Real.sqrt_div_self]; ring

theorem linear_sqrt_scale_le {K D n t A m : ℝ}
    (hK : 0≤K) (hD : 0≤D) (hn : 0<n) (ht : 0<t) (ht1 : t≤1)
    (hA : 0≤A) (hm : 0≤m) :
    A*Real.sqrt (K*(D*(2*A^2+2*A^2*m/t)))/Real.sqrt n≤
      Real.sqrt (2*K*D*(m+1))*A^2/(Real.sqrt n*Real.sqrt t) := by
  have hrow := schur_row_scale_le (A:=A) ht ht1 hm
  have hC : 0≤2*K*D*(m+1) := by positivity
  calc
    _≤A*Real.sqrt (K*(D*(2*(m+1)*A^2/t)))/Real.sqrt n := by gcongr
    _=A*Real.sqrt ((2*K*D*(m+1))*(A^2/t))/Real.sqrt n := by congr 3; ring
    _=A*(Real.sqrt (2*K*D*(m+1))*(A/Real.sqrt t))/Real.sqrt n := by
      rw [Real.sqrt_mul hC,Real.sqrt_div (sq_nonneg A),Real.sqrt_sq hA]
    _=_ := by ring

theorem rpow_square_div_sqrt (n e γ : ℝ) (hn : 0<n) :
    (n^e)^2/(Real.sqrt n*Real.sqrt (n^(γ-1)))=n^(2*e-γ/2) := by
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hn.le,
    ←Real.rpow_add hn,←Real.rpow_mul_natCast hn.le,←Real.rpow_sub hn]
  congr 1
  norm_num
  ring

theorem rpow_div_sqrt (n e : ℝ) (hn : 0<n) :
    n^e/Real.sqrt n=n^(e-1/2) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_sub hn]

theorem rpow_top_row_identity (n h e γ : ℝ) (hn : 0<n) :
    n⁻¹*n^h*(n^e)^2/n^(γ-1)=n^(h+2*e-γ) := by
  have hi : n⁻¹=n^(-1:ℝ) := by rw [Real.rpow_neg_one]
  rw [hi,←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_sub hn]
  congr 1
  norm_num
  ring

end PolynomialWigner
