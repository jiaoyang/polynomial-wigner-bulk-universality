import PolynomialWigner.SchurL2Bounds

/-! Even trace moments dominate the actual Euclidean operator action of a
Hermitian matrix, with no dimension factor in the pointwise comparison. -/
set_option maxHeartbeats 600000
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section OperatorNorm
open scoped Matrix.L2OpNorm
/-- Conversely, the concrete vector inequality bounds the Euclidean operator
norm. This names the norm instance explicitly through the scoped matrix norm. -/
theorem opNorm_le_of_l2ActionBound (A : Matrix ι ι ℂ) {C : ℝ}
    (hC : 0≤C) (hA : L2ActionBound A C) : ‖A‖≤C := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have h := hA (fun i => x i)
  have hs : ‖((Matrix.toEuclideanLin (𝕜:=ℂ) (m:=ι) (n:=ι)).trans LinearMap.toContinuousLinearMap A) x‖^2≤
      (C*‖x‖)^2 := by
    simpa only [LinearEquiv.trans_apply,LinearMap.coe_toContinuousLinearMap,
      Matrix.toEuclideanLin_apply,PiLp.norm_sq_eq_of_L2,mul_pow,
      WithLp.equiv_symm_pi_apply] using h
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hs
end OperatorNorm

theorem unitary_conjugate_pow (U D : Matrix ι ι ℂ)
    (hU : U.conjTranspose*U=1) (hU' : U*U.conjTranspose=1) (n : ℕ) :
    (U*D*U.conjTranspose)^n=U*D^n*U.conjTranspose := by
  induction n with
  | zero => simp [hU']
  | succ n ih =>
    rw [pow_succ,ih]
    calc
      _=U*(D^n*(U.conjTranspose*U)*D)*U.conjTranspose := by noncomm_ring
      _=_ := by simp only [hU,mul_one,←pow_succ,Matrix.mul_assoc]

theorem hermitian_trace_pow (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (n : ℕ) :
    Matrix.trace (A^n)=∑i, ((hA.eigenvalues i:ℂ)^n) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hU : U.conjTranspose*U=1 := unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU' : U*U.conjTranspose=1 := unitary.coe_mul_star_self hA.eigenvectorUnitary
  calc
    _=Matrix.trace (U*(Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ)))^n*U.conjTranspose) := by
      congr 1
      conv_lhs => rw [hA.spectral_theorem]
      exact unitary_conjugate_pow U _ hU hU' n
    _=Matrix.trace ((U.conjTranspose*U)*(Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ)))^n) := by
      rw [Matrix.trace_mul_comm]
      congr 1
      exact (Matrix.mul_assoc _ _ _).symm
    _=_ := by simp [hU,Matrix.diagonal_pow,Matrix.trace,Matrix.diag]

theorem hermitian_trace_even_pow_re (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (m : ℕ) :
    (Matrix.trace (A^(2*m))).re=∑i, |hA.eigenvalues i|^(2*m) := by
  rw [hermitian_trace_pow A hA]
  simp only [Complex.re_sum,←Complex.ofReal_pow,Complex.ofReal_re,(even_two_mul m).pow_abs]

theorem hermitian_trace_even_pow_nonneg (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (m : ℕ) :
    0≤(Matrix.trace (A^(2*m))).re := by
  rw [hermitian_trace_even_pow_re A hA]
  exact Finset.sum_nonneg (fun i _ => pow_nonneg (abs_nonneg _) _)

/-- A real even trace bound controls every eigenvalue and hence every vector. -/
theorem l2ActionBound_of_trace_even_pow_le (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    {m : ℕ} (hm : 0<m) {R : ℝ} (hR : 0≤R)
    (ht : (Matrix.trace (A^(2*m))).re≤R^(2*m)) : L2ActionBound A R := by
  have he (i : ι) : |hA.eigenvalues i|≤R := by
    have hi : |hA.eigenvalues i|^(2*m)≤(Matrix.trace (A^(2*m))).re := by
      rw [hermitian_trace_even_pow_re A hA]
      exact Finset.single_le_sum (f:=fun i => |hA.eigenvalues i|^(2*m))
        (fun j _ => pow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
    by_contra h
    have hp : R^(2*m) < |hA.eigenvalues i|^(2*m) := pow_lt_pow_left₀ (lt_of_not_ge h) hR (show 2*m≠0 by omega)
    exact (not_lt_of_ge (hi.trans ht)) hp
  have hd : L2ActionBound (Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))) R := by
    intro x
    simp only [Matrix.mulVec_diagonal,Pi.mul_apply,norm_mul,mul_pow,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Complex.norm_real,Real.norm_eq_abs] using he i) 2)
      (sq_nonneg _)
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hU : U.conjTranspose*U=1 := unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU' : U*U.conjTranspose=1 := unitary.coe_mul_star_self hA.eigenvectorUnitary
  have h := ((l2ActionBound_unitary U hU).mul hd).mul
    (l2ActionBound_unitary U.conjTranspose (by simpa using hU'))
  conv_lhs => rw [hA.spectral_theorem]
  simpa only [one_mul,mul_one] using h

end PolynomialWigner
