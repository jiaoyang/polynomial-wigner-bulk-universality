import PolynomialWigner.Schur

/-! Rectangular Woodbury identities, including the physical compression. -/
noncomputable section
namespace PolynomialWigner

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A finite-dimensional Woodbury inverse with an arbitrary rectangular update. -/
theorem matrix_woodbury_right_inverse
    (S G : Matrix m m ℂ) (W : Matrix m n ℂ) (C : Matrix n m ℂ)
    (Q : Matrix n n ℂ) (hG : S * G = 1) (hQ : (1 - C * G * W) * Q = 1) :
    (S - W * C) * (G + G * W * Q * C * G) = 1 := by
  let L := S - W * C
  let q := 1 - C * G * W
  have hbase : L * G = 1 - W * C * G := by
    dsimp [L]
    rw [Matrix.sub_mul, hG]
  have hword : L * G * W = W * q := by
    rw [hbase]
    dsimp [q]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  calc
    L * (G + G * W * Q * C * G) = L * G + (L * G * W) * Q * C * G := by
      simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = (1 - W * C * G) + (W * q) * Q * C * G := by rw [hword, hbase]
    _ = 1 := by
      rw [Matrix.mul_assoc W q Q, hQ, Matrix.mul_one]
      abel

/-- The normalized physical compression of the Woodbury inverse is exactly
the scalar/matrix transfer inverse. -/
theorem matrix_woodbury_compression
    (G : Matrix m m ℂ) (W b : Matrix m n ℂ) (C : Matrix n m ℂ)
    (Q : Matrix n n ℂ) (hGb : G * b = b) (hCb : C * b = 1)
    (hQ : (1 - C * G * W) * Q = 1) :
    C * (G + G * W * Q * C * G) * b = Q := by
  have hq : Q - C * G * W * Q = 1 := by
    simpa only [Matrix.sub_mul, Matrix.one_mul] using hQ
  calc
    C * (G + G * W * Q * C * G) * b =
        C * (G * b) + C * G * W * Q * (C * (G * b)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 + C * G * W * Q := by rw [hGb, hCb, Matrix.mul_one]
    _ = Q := by rw [← hq]; abel

/-- Factoring the constant metric gives an inverse for the Hermitian pencil
and identifies its physical block. -/
theorem metric_woodbury_inverse
    (K Kinv S G : Matrix m m ℂ) (W b : Matrix m n ℂ) (C : Matrix n m ℂ)
    (Q : Matrix n n ℂ)
    (hK : K * Kinv = 1) (hKb : Kinv * C.conjTranspose = b)
    (hG : S * G = 1) (hGb : G * b = b) (hCb : C * b = 1)
    (hQ : (1 - C * G * W) * Q = 1) :
    (K * (S - W * C)).det ≠ 0 ∧
      C * (K * (S - W * C))⁻¹ * C.conjTranspose = Q := by
  let R := (G + G * W * Q * C * G) * Kinv
  have hR : (K * (S - W * C)) * R = 1 := by
    dsimp [R]
    calc
      (K * (S - W * C)) * ((G + G * W * Q * C * G) * Kinv) =
          K * ((S - W * C) * (G + G * W * Q * C * G)) * Kinv := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [matrix_woodbury_right_inverse S G W C Q hG hQ, Matrix.mul_one, hK]
  refine ⟨Matrix.det_ne_zero_of_right_inverse hR, ?_⟩
  rw [Matrix.inv_eq_right_inv hR]
  dsimp [R]
  rw [Matrix.mul_assoc C, Matrix.mul_assoc _ Kinv, hKb, ← Matrix.mul_assoc]
  exact matrix_woodbury_compression G W b C Q hGb hCb hQ

/-- Resolvent compression for a metric-weighted feedback pencil, including
an arbitrary complex shift in its distinguished direction. -/
theorem metric_feedback_resolvent
    (K Kinv N G : Matrix m m ℂ) (B b : Matrix m n ℂ) (C : Matrix n m ℂ)
    (f Q : Matrix n n ℂ) (t : ℂ)
    (hK : K * Kinv = 1) (hK' : Kinv * K = 1) (hKb : K * b = C.conjTranspose)
    (hG : (1 - N) * G = 1) (hGb : G * b = b) (hCb : C * b = 1)
    (hf : f = 1 - C * G * B) (hQ : (f - t • 1) * Q = 1) :
    (K * (1 - (N + B * C)) - t • (C.conjTranspose * C)).det ≠ 0 ∧
      C * (K * (1 - (N + B * C)) - t • (C.conjTranspose * C))⁻¹ * C.conjTranspose = Q := by
  let W := B + t • b
  have hq : 1 - C * G * W = f - t • 1 := by
    dsimp [W]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc C G b, hGb, hCb, hf]
    abel
  have hL : K * ((1 - N) - W * C) =
      K * (1 - (N + B * C)) - t • (C.conjTranspose * C) := by
    dsimp [W]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one]
    rw [← Matrix.mul_assoc K b C, hKb]
    abel
  have hi : Kinv * C.conjTranspose = b := by
    rw [← hKb, ← Matrix.mul_assoc, hK', Matrix.one_mul]
  have hh := metric_woodbury_inverse K Kinv (1 - N) G W b C Q hK hi hG hGb hCb
    (by rw [hq]; exact hQ)
  rwa [hL] at hh

end PolynomialWigner
