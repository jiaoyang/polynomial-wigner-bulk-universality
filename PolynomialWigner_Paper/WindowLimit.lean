import PolynomialWigner_Paper.Cutoff

noncomputable section
open Matrix Filter
open scoped Topology
namespace PolynomialWigner.Paper45
variable {N : ℕ} {α : Type*} [Fintype α]
set_option maxHeartbeats 1200000

def traceWindow (H : Matrix (Fin N) (Fin N) ℂ) (V : Matrix (α × Fin N) (Fin N) ℂ)
    (B : Matrix α α ℂ) (E η : ℝ) (n : ℕ) :=
  let Z := V * cutoff H E η n * Vᴴ
  let A := kronecker B (1 : Matrix (Fin N) (Fin N) ℂ)
  (trace (Z*A*Z*Aᴴ)).re

theorem windowLimit (x : Fin N → ℝ) (U : Matrix (Fin N) (Fin N) ℂ)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (V : Matrix (α × Fin N) (Fin N) ℂ) (B : Matrix α α ℂ) (E η : ℝ) (hη : 0 < η) :
    Tendsto (traceWindow (diagU U x) V B E η) atTop
      (𝓝 (testMass (fun i => x i - E) η (V*U) B)) := by
  let t := fun i => ((x i-E)/η)^2
  have ht (i) : t i ≤ 1 ↔ |x i-E| ≤ η := by
    unfold t
    rw [sq_le_one_iff_abs_le_one,abs_div,abs_of_pos hη,div_le_iff₀ hη,one_mul]
  let A := kronecker B (1 : Matrix (Fin N) (Fin N) ℂ)
  have he (n : ℕ) : traceWindow (diagU U x) V B E η n =
      ∑ i, ∑ j, weight n (t i) * weight n (t j) * ‖((V*U)ᴴ*A*(V*U)) i j‖^2 := by
    rw [traceWindow,cutoffSpectral U hu hu',← lifted_spectral_trace]
    simp only [A,diagU,t,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp only [funext he,testMass,Fintype.sum_prod_type]
  apply tendsto_finset_sum
  intro i _
  apply tendsto_finset_sum
  intro j _
  have ha := ((weight_limit (t i) (sq_nonneg _)).mul (weight_limit (t j) (sq_nonneg _))).mul
    (tendsto_const_nhds (x:=‖((V*U)ᴴ*A*(V*U)) i j‖^2))
  by_cases hi : |x i-E| ≤ η <;> by_cases hj : |x j-E| ≤ η <;>
    simpa only [ht,hi,hj,if_true,if_false,true_and,false_and,one_mul,zero_mul,mul_zero,
      not_false_eq_true, and_false] using ha

theorem basisIndependent (H : Matrix (Fin N) (Fin N) ℂ)
    (V : Matrix (α × Fin N) (Fin N) ℂ) (B : Matrix α α ℂ) (E η : ℝ) (hη : 0 < η)
    (x y : Fin N → ℝ) (U W : Matrix (Fin N) (Fin N) ℂ)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (hw : Wᴴ*W=1) (hw' : W*Wᴴ=1)
    (hx : H = diagU U x) (hy : H = diagU W y) :
    testMass (fun i => x i - E) η (V*U) B = testMass (fun i => y i - E) η (V*W) B := by
  have h := windowLimit x U hu hu' V B E η hη
  rw [← hx, hy] at h
  exact tendsto_nhds_unique h (windowLimit y W hw hw' V B E η hη)

end PolynomialWigner.Paper45
