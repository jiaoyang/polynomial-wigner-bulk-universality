import PolynomialWigner.GaussianEntryLaw
import PolynomialWigner.ScalarLoopCorrection

/-! The Gaussian diagonal variance is exactly 2/β, so both exceptional
diagonal terms in the finite loop equation vanish. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

theorem gaussian_diagonalVarianceProfile (β : Beta) {N : ℕ} (hN : 0<N)
    (r : Fin 1) (i : Fin N) :
    ((gaussianBulkInput β).diagonalVarianceProfile N r i:ℂ)=2/β.value := by
  let a : EntryIndex 1 N := (r,⟨(i,i),le_rfl⟩)
  have hv := gaussianBulkEntry_coordinate_variance β a false
  have hc := ((gaussianBulkInput β).entryCumulantCoefficient_diagonal N hN r i false).1
  simp only [WignerInput.entryCoordinateVariance,Prod.fst,Prod.snd,Bool.false_eq_true,↓reduceIte] at hv hc
  rw [hc] at hv
  have hn : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hs : (Real.sqrt (N:ℝ):ℂ)^2=(N:ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
  have hs₂ : (Real.sqrt (2:ℝ):ℂ)^2=2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  apply (div_left_inj' hn).mp
  rw [hv]
  cases β with
  | one=>
    simp only [gaussianEntryScale,goeEntryScale,goeDiagonalFactor,a,↓reduceIte,Bool.false_eq_true,
      Complex.ofReal_div,div_pow,Beta.value,hs,hs₂]
    norm_num
  | two=>
    simp only [gaussianEntryScale,a,↓reduceIte,Bool.false_eq_true,Complex.ofReal_inv,
      inv_pow,hs,Beta.value]
    norm_num [div_eq_mul_inv]

theorem gaussian_scalarDiagonalCorrection_zero (β : Beta) {d N : ℕ} (hN : 0<N)
    (P : Pencil 1 d) (G : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
    (gaussianBulkInput β).scalarDiagonalCorrection P G=0 := by
  simp [WignerInput.scalarDiagonalCorrection,gaussian_diagonalVarianceProfile β hN]

theorem gaussian_scalarInteractionDiagonalCorrection_zero (β : Beta) {d N : ℕ} (hN : 0<N)
    (P : Pencil 1 d) (σ : ℂ) (G H : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
    (gaussianBulkInput β).scalarInteractionDiagonalCorrection P σ G H=0 := by
  simp [WignerInput.scalarInteractionDiagonalCorrection,gaussian_diagonalVarianceProfile β hN]

theorem gaussian_scalarLoopDiagonalExpression_zero (β : Beta) {d N n : ℕ} (hN : 0<N)
    (P : Pencil 1 d) (σ : ℂ) (G : Matrix (Fin N) (Fin N) (InternalMatrix d))
    (H : Fin n → Matrix (Fin N) (Fin N) (InternalMatrix d)) (s : Fin n → ℂ) :
    (gaussianBulkInput β).scalarLoopDiagonalExpression P σ G H s=0 := by
  simp [WignerInput.scalarLoopDiagonalExpression,gaussian_scalarDiagonalCorrection_zero β hN,
    gaussian_scalarInteractionDiagonalCorrection_zero β hN]

end PolynomialWigner
