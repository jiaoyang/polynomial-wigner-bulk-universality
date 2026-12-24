import PolynomialWigner.SecondCumulantIdentity
import PolynomialWigner.EntryCumulantCovariance

/-! The finite covariance sum computed with the actual entry cumulants. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

/-- Reindex upper triangular entries as strictly upper entries plus the diagonal. -/
theorem sum_upper_triangular {n A : Type*} [Fintype n] [LinearOrder n] [DecidableEq n] [AddCommMonoid A]
    (O : n → n → A) (D : n → A) :
    (∑ p : {ij : n × n // ij.1 ≤ ij.2},
      if p.1.1 = p.1.2 then D p.1.1 else O p.1.1 p.1.2) =
      (∑ i, ∑ j, if i < j then O i j else 0) + ∑ i, D i := by
  let f : n × n → A := fun p => if p.1 = p.2 then D p.1 else O p.1 p.2
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : n × n => p.1 ≤ p.2))
    (by simp) f,Finset.sum_filter,Fintype.sum_prod_type]
  have hp (i j : n) : (if i ≤ j then f (i,j) else 0) =
      (if i < j then O i j else 0) + (if i = j then D i else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f,h.le,ne_of_lt h,h]
    · simp [f,h]
    · simp [f,not_le.mpr h,not_lt.mpr h.le,ne_of_gt h]
  simp only [hp,Finset.sum_add_distrib]
  simp

/-- Real and imaginary physical directions of one independent entry block.
Diagonal entries have only one real direction. -/
def physicalEntryDirection {k N : ℕ} {R : Type*} [Ring R] [Algebra ℂ R]
    (K : Fin k → R) (a : EntryIndex k N) (b : Bool) : Matrix (Fin N) (Fin N) R :=
  if a.2.1.1 = a.2.1.2 then
    if b then 0 else Matrix.stdBasisMatrix a.2.1.1 a.2.1.1 (K a.1)
  else if b then imaginaryCoordinate (K a.1) a.2.1.1 a.2.1.2
    else realCoordinate (K a.1) a.2.1.1 a.2.1.2

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The matching coordinate covariance, obtained from the actual cumulants. -/
def entryCoordinateVariance (N : ℕ) (v : EntryIndex k N × Bool) : ℂ :=
  W.entryCumulantCoefficient N v.1 v.2 (if v.2 then (0,1) else (1,0))

theorem entry_coordinate_pair_real {R : Type*} [Ring R] [Algebra ℂ R]
    (hβ : β = .one) (N : ℕ) (hN : 0 < N) (K : Fin k → R)
    (T : Matrix (Fin N) (Fin N) R) (a : EntryIndex k N) :
    (∑ b : Bool, W.entryCoordinateVariance N (a,b) •
      (physicalEntryDirection K a b * T * physicalEntryDirection K a b)) =
      if a.2.1.1 = a.2.1.2 then
        ((W.diagonalVarianceProfile N a.1 a.2.1.1 : ℂ) / (N : ℂ)) •
          (Matrix.stdBasisMatrix a.2.1.1 a.2.1.1 (K a.1) * T *
            Matrix.stdBasisMatrix a.2.1.1 a.2.1.1 (K a.1))
      else (N : ℂ)⁻¹ • (realCoordinate (K a.1) a.2.1.1 a.2.1.2 * T *
        realCoordinate (K a.1) a.2.1.1 a.2.1.2) := by
  rcases a with ⟨r,⟨⟨i,j⟩,hij⟩⟩
  simp only [Fintype.sum_bool,entryCoordinateVariance,Bool.false_eq_true,↓reduceIte]
  by_cases he : i=j
  · subst j
    rw [(W.entryCumulantCoefficient_diagonal N hN r i true).2,
      (W.entryCumulantCoefficient_diagonal N hN r i false).1]
    simp [physicalEntryDirection]
  · have hlt : i < j := lt_of_le_of_ne hij he
    rw [(W.entryCumulantCoefficient_real hβ N hN (r,⟨(i,j),hij⟩) hlt true).2,
      (W.entryCumulantCoefficient_real hβ N hN (r,⟨(i,j),hij⟩) hlt false).1]
    simp [physicalEntryDirection,he]

theorem entry_coordinate_pair_complex {R : Type*} [Ring R] [Algebra ℂ R]
    (hβ : β = .two) (N : ℕ) (hN : 0 < N) (K : Fin k → R)
    (T : Matrix (Fin N) (Fin N) R) (a : EntryIndex k N) :
    (∑ b : Bool, W.entryCoordinateVariance N (a,b) •
      (physicalEntryDirection K a b * T * physicalEntryDirection K a b)) =
      if a.2.1.1 = a.2.1.2 then
        ((W.diagonalVarianceProfile N a.1 a.2.1.1 : ℂ) / (N : ℂ)) •
          (Matrix.stdBasisMatrix a.2.1.1 a.2.1.1 (K a.1) * T *
            Matrix.stdBasisMatrix a.2.1.1 a.2.1.1 (K a.1))
      else ((N : ℂ)⁻¹/2) •
        (realCoordinate (K a.1) a.2.1.1 a.2.1.2 * T * realCoordinate (K a.1) a.2.1.1 a.2.1.2 +
          imaginaryCoordinate (K a.1) a.2.1.1 a.2.1.2 * T * imaginaryCoordinate (K a.1) a.2.1.1 a.2.1.2) := by
  rcases a with ⟨r,⟨⟨i,j⟩,hij⟩⟩
  simp only [Fintype.sum_bool,entryCoordinateVariance,Bool.false_eq_true,↓reduceIte]
  by_cases he : i=j
  · subst j
    rw [(W.entryCumulantCoefficient_diagonal N hN r i true).2,
      (W.entryCumulantCoefficient_diagonal N hN r i false).1]
    simp [physicalEntryDirection]
  · have hlt : i < j := lt_of_le_of_ne hij he
    rw [(W.entryCumulantCoefficient_complex hβ N hN (r,⟨(i,j),hij⟩) hlt true).2,
      (W.entryCumulantCoefficient_complex hβ N hN (r,⟨(i,j),hij⟩) hlt false).1]
    simp [physicalEntryDirection,he,smul_add,add_comm]

/-- The covariance of all actual real Wigner coordinates is exactly the
operator whose contraction has already been evaluated in physical blocks. -/
theorem actual_coordinate_covariance_real {R : Type*} [Ring R] [Algebra ℂ R]
    (hβ : β = .one) (N : ℕ) (hN : 0 < N) (K : Fin k → R)
    (T : Matrix (Fin N) (Fin N) R) :
    coordinateCovariance (W.entryCoordinateVariance N)
      (fun v => physicalEntryDirection K v.1 v.2) T =
        (N : ℂ)⁻¹ • ∑ r, realCovarianceSum (K r)
          (fun i => (W.diagonalVarianceProfile N r i : ℂ)) T := by
  simp only [coordinateCovariance,Fintype.sum_prod_type]
  simp_rw [W.entry_coordinate_pair_real hβ N hN K T]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply (sum_upper_triangular
    (fun i j => (N : ℂ)⁻¹ • (realCoordinate (K r) i j * T * realCoordinate (K r) i j))
    (fun i => ((W.diagonalVarianceProfile N r i : ℂ)/(N : ℂ)) •
      (Matrix.stdBasisMatrix i i (K r)*T*Matrix.stdBasisMatrix i i (K r)))).trans
  unfold realCovarianceSum
  simp [smul_add,Finset.smul_sum,smul_ite,smul_smul,div_eq_mul_inv,mul_comm,
    realCoordinate,Matrix.stdBasisMatrix]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul]
  congr!

/-- In the complex class the two physical directions produce exactly the
complex covariance operator, with the `1/2` coordinate variance retained. -/
theorem actual_coordinate_covariance_complex {R : Type*} [Ring R] [Algebra ℂ R]
    (hβ : β = .two) (N : ℕ) (hN : 0 < N) (K : Fin k → R)
    (T : Matrix (Fin N) (Fin N) R) :
    coordinateCovariance (W.entryCoordinateVariance N)
      (fun v => physicalEntryDirection K v.1 v.2) T =
        (N : ℂ)⁻¹ • ∑ r, complexCovarianceSum (K r)
          (fun i => (W.diagonalVarianceProfile N r i : ℂ)) T := by
  simp only [coordinateCovariance,Fintype.sum_prod_type]
  simp_rw [W.entry_coordinate_pair_complex hβ N hN K T]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply (sum_upper_triangular
    (fun i j => ((N : ℂ)⁻¹/2) • (realCoordinate (K r) i j * T * realCoordinate (K r) i j +
      imaginaryCoordinate (K r) i j * T * imaginaryCoordinate (K r) i j))
    (fun i => ((W.diagonalVarianceProfile N r i : ℂ)/(N : ℂ)) •
      (Matrix.stdBasisMatrix i i (K r)*T*Matrix.stdBasisMatrix i i (K r)))).trans
  unfold complexCovarianceSum
  simp [smul_add,Finset.smul_sum,smul_ite,smul_smul,div_eq_mul_inv,mul_comm,
    realCoordinate,imaginaryCoordinate,Matrix.stdBasisMatrix]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul]
  congr!

/-- The real diagonal variance profile equals `N E[Xii²]` in the complex
scalar notation used by the covariance operator. -/
theorem diagonalVarianceProfile_eq_complex_square (N : ℕ) (r : Fin k) (i : Fin N) :
    (W.diagonalVarianceProfile N r i : ℂ) =
      (N : ℂ) * ∫ ω, (W.X N r ω i i)^2 ∂μ := by
  unfold diagonalVarianceProfile
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,←integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ω
  dsimp only
  rw [Complex.sq_norm]
  apply Complex.ext
  · simp [Complex.sq_norm,Complex.normSq_apply,pow_two,W.diagonal_im_eq_zero]
  · simp [pow_two,W.diagonal_im_eq_zero]

end WignerInput

end PolynomialWigner
