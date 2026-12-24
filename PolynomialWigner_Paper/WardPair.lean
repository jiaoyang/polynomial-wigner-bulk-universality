import PolynomialWigner_Paper.TwoLaw
import PolynomialWigner.SchurCentralEnergy

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {m : Type*} [Fintype m] [DecidableEq m] {η θ : ℝ}

omit [DecidableEq m] in
theorem WardOrder.sum {G B : Matrix m m ℂ} (hw : WardOrder G B θ C) (A : Matrix m m ℂ) :
    entryEnergy (G*A) ≤ C*entryEnergy A + C/θ*(trace (Aᴴ*B*A)).re := by
  have ht (j : m) : (Aᴴ*B*A) j j = star (fun i => A i j) ⬝ᵥ B *ᵥ (fun i => A i j) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply,dotProduct,mulVec,Pi.star_apply,conjTranspose_apply]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (hw (fun i => A i j)).2)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  unfold entryEnergy
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun i j => ‖A i j‖^2)]
  simpa only [energy,trace,diag_apply,ht,Complex.re_sum,mulVec,dotProduct,mul_apply] using h

theorem JGram :
    let J := fullPhysicalLift (n:=Fin N) (distinguished d)
    Jᴴ*J = J := by
  dsimp only
  rw [fullPhysicalLift_conjTranspose,distinguished_hermitian.eq]
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [Matrix.mul_apply,Fintype.sum_prod_type,fullPhysicalLift_apply,distinguished,
    ite_mul,mul_ite,ite_and,eq_comm]
  split_ifs <;> rfl

omit [DecidableEq m] in
theorem wardFirst {G J : Matrix m m ℂ}
    (hw : WardOrder G (hermitianImag G) θ C) (hne : θ ≠ 0)
    (ha : hermitianImag G = (θ:ℂ) • (Gᴴ*J*G)) (hj : Jᴴ*J=J)
    (A : Matrix m m ℂ) :
    entryEnergy (G*A) ≤ C*entryEnergy A + C*entryEnergy (J*G*A) := by
  have h := hw.sum A
  have he : trace (Aᴴ*(Gᴴ*J*G)*A) = trace ((J*G*A)*(J*G*A)ᴴ) := by
    rw [trace_mul_comm (J*G*A),conjTranspose_mul,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᴴ J,hj]
  rw [ha,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
    he,← entryEnergy_eq_trace_gram,← mul_assoc,div_mul_cancel₀ _ hne] at h
  exact h

omit [DecidableEq m] in
theorem wardSecond {G H J : Matrix m m ℂ}
    (hw : WardOrder Hᴴ (hermitianImag H) θ C) (hc : 0 ≤ C)
    (ha : hermitianImag G = (η:ℂ) • (Gᴴ*J*G)) (hj : Jᴴ*J=J) (he : η ≠ 0)
    (A : Matrix m m ℂ) :
    entryEnergy (J*G*A*H) ≤ C*entryEnergy (J*G*A) +
      C/(|η| * |θ|)*‖trace (hermitianImag G*A*hermitianImag H*Aᴴ)‖ := by
  have h := hw.sum (J*G*A)ᴴ
  rw [← conjTranspose_mul,entryEnergy_conjTranspose,entryEnergy_conjTranspose,
    conjTranspose_conjTranspose] at h
  have hi : trace (hermitianImag G*A*hermitianImag H*Aᴴ) =
      (η:ℂ)*trace (J*G*A*hermitianImag H*(J*G*A)ᴴ) := by
    rw [ha,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,trace_smul,smul_eq_mul,
      trace_mul_comm (J*G*A*_),conjTranspose_mul,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᴴ J,hj,trace_mul_comm Aᴴ]
    simp only [Matrix.mul_assoc]
  apply h.trans
  apply add_le_add le_rfl
  rw [hi,norm_mul,Complex.norm_real,Real.norm_eq_abs,div_mul_eq_div_div,
    div_right_comm,← mul_assoc,div_mul_cancel₀ _ (abs_ne_zero.mpr he)]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_div,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)

#print axioms wardSecond
end PolynomialWigner.Paper45
