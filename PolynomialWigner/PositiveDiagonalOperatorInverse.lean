import PolynomialWigner.HilbertOperatorMatrix

/-! Strict positive diagonal damping makes every Hermitian matrix of bounded
operators invertible. The inverse is constructed by conjugating to an actual
selfadjoint resolvent on the finite Hilbert direct sum. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
namespace HilbertOperatorMatrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

 theorem isUnit_sub_I {A : Matrix n n (H →L[ℂ] H)} (hA : A.conjTranspose=A) :
    IsUnit (A-Complex.I • 1) := by
  let e := ringEquiv (n:=n) (H:=H)
  have h := selfAdjoint_isUnit_sub_smul_one (toOperator A) (isSelfAdjoint_toOperator hA)
    Complex.I (by simp)
  have he : e (A-Complex.I • 1)=toOperator A-Complex.I • 1 := by
    rw [map_sub]
    change toOperator A-toOperator (Complex.I • 1)=_
    rw [toOperator_smul,toOperator_one]
  rw [←he] at h
  simpa only [RingEquiv.symm_apply_apply] using h.map e.symm

/-- The diagonal scalar square root, acting on each Hilbert summand. -/
def diagonalSqrt (w : n → ℝ) : Matrix n n (H →L[ℂ] H) :=
  Matrix.diagonal (fun i => (Real.sqrt (w i):ℂ) • 1)

def diagonalInvSqrt (w : n → ℝ) : Matrix n n (H →L[ℂ] H) :=
  Matrix.diagonal (fun i => ((Real.sqrt (w i):ℂ)⁻¹) • 1)

 theorem diagonalSqrt_inverse {w : n → ℝ} (hw : ∀i,0 < w i) :
    diagonalSqrt (H:=H) w*diagonalInvSqrt w=1 ∧
      diagonalInvSqrt (H:=H) w*diagonalSqrt w=1 := by
  have hn (i) : (Real.sqrt (w i):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (hw i)).ne'
  constructor <;> rw [diagonalSqrt,diagonalInvSqrt,Matrix.diagonal_mul_diagonal]
  · simp only [smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,mul_inv_cancel₀ (hn _),
      inv_mul_cancel₀ (hn _),one_smul,Matrix.diagonal_one]
  · simp only [smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,mul_inv_cancel₀ (hn _),
      inv_mul_cancel₀ (hn _),one_smul,Matrix.diagonal_one]

 theorem diagonalInvSqrt_hermitian (w : n → ℝ) :
    (diagonalInvSqrt (H:=H) w).conjTranspose=diagonalInvSqrt w := by
  ext i j
  by_cases hij : i=j <;> simp [diagonalInvSqrt,Matrix.conjTranspose_apply,Matrix.diagonal_apply,hij,eq_comm]

 theorem diagonalSqrt_square (w : n → ℝ) (hw : ∀i,0 ≤ w i) :
    diagonalSqrt (H:=H) w*diagonalSqrt w=Matrix.diagonal (fun i => (w i:ℂ) • 1) := by
  rw [diagonalSqrt,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  rw [smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,←pow_two]
  congr 1
  exact_mod_cast Real.sq_sqrt (hw i)

 theorem isUnit_sub_positive_diagonal (A : Matrix n n (H →L[ℂ] H))
    (hA : A.conjTranspose=A) (w : n → ℝ) (hw : ∀i,0 < w i) :
    IsUnit (A-Complex.I • Matrix.diagonal (fun i => (w i:ℂ) • 1)) := by
  let D := diagonalSqrt (H:=H) w
  let C := diagonalInvSqrt (H:=H) w
  obtain ⟨hDC,hCD⟩ := diagonalSqrt_inverse (H:=H) hw
  have hD : IsUnit D := ⟨⟨D,C,hDC,hCD⟩,rfl⟩
  have hB : (C*A*C).conjTranspose=C*A*C := by
    simp only [Matrix.conjTranspose_mul,C,diagonalInvSqrt_hermitian,hA,Matrix.mul_assoc]
  have hunit := (hD.mul (isUnit_sub_I hB)).mul hD
  have he : D*(C*A*C-Complex.I • 1)*D=A-Complex.I • Matrix.diagonal (fun i => (w i:ℂ) • 1) := by
    calc
      _ = (D*C)*A*(C*D)-Complex.I • (D*D) := by
        simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,Matrix.mul_assoc]
      _ = _ := by
        rw [hDC,hCD,one_mul,mul_one,diagonalSqrt_square w (fun i => (hw i).le)]
  rwa [he] at hunit

 theorem positive_diagonal_inverse_two_sided (A : Matrix n n (H →L[ℂ] H))
    (hA : A.conjTranspose=A) (w : n → ℝ) (hw : ∀i,0 < w i) :
    let T := A-Complex.I • Matrix.diagonal (fun i => (w i:ℂ) • 1)
    T*Ring.inverse T=1 ∧ Ring.inverse T*T=1 := by
  have h := isUnit_sub_positive_diagonal A hA w hw
  exact ⟨Ring.mul_inverse_cancel _ h,Ring.inverse_mul_cancel _ h⟩

end HilbertOperatorMatrix
end PolynomialWigner
