import PolynomialWigner.ScalarDysonIdentity

/-! Actual bilinear trace covariance, including diagonal variance corrections.
The scalar coordinate variances are computed from the original Wigner law. -/
set_option maxHeartbeats 400000
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

theorem entry_coordinate_function_real {R : Type*} [Ring R] [Algebra ℂ R]
    (hβ : β = .one) (N : ℕ) (hN : 0 < N) (K : Fin k → R)
    (f : Matrix (Fin N) (Fin N) R → ℂ) (hf : f 0=0) (a : EntryIndex k N) :
    (∑ b : Bool, W.entryCoordinateVariance N (a,b) *
      f (physicalEntryDirection K a b)) =
      if a.2.1.1 = a.2.1.2 then
        ((W.diagonalVarianceProfile N a.1 a.2.1.1 : ℂ) / (N : ℂ)) *
          f (Matrix.stdBasisMatrix a.2.1.1 a.2.1.1 (K a.1))
      else (N : ℂ)⁻¹ * f (realCoordinate (K a.1) a.2.1.1 a.2.1.2) := by
  rcases a with ⟨r,⟨⟨i,j⟩,hij⟩⟩
  simp only [Fintype.sum_bool,entryCoordinateVariance,Bool.false_eq_true,↓reduceIte]
  by_cases he : i=j
  · subst j
    rw [(W.entryCumulantCoefficient_diagonal N hN r i true).2,
      (W.entryCumulantCoefficient_diagonal N hN r i false).1]
    simp [physicalEntryDirection,hf]
  · have hlt : i < j := lt_of_le_of_ne hij he
    rw [(W.entryCumulantCoefficient_real hβ N hN (r,⟨(i,j),hij⟩) hlt true).2,
      (W.entryCumulantCoefficient_real hβ N hN (r,⟨(i,j),hij⟩) hlt false).1]
    simp [physicalEntryDirection,he,hf]

theorem entry_coordinate_function_complex {R : Type*} [Ring R] [Algebra ℂ R]
    (hβ : β = .two) (N : ℕ) (hN : 0 < N) (K : Fin k → R)
    (f : Matrix (Fin N) (Fin N) R → ℂ) (hf : f 0=0) (a : EntryIndex k N) :
    (∑ b : Bool, W.entryCoordinateVariance N (a,b) *
      f (physicalEntryDirection K a b)) =
      if a.2.1.1 = a.2.1.2 then
        ((W.diagonalVarianceProfile N a.1 a.2.1.1 : ℂ) / (N : ℂ)) *
          f (Matrix.stdBasisMatrix a.2.1.1 a.2.1.1 (K a.1))
      else ((N : ℂ)⁻¹/2) *
        (f (realCoordinate (K a.1) a.2.1.1 a.2.1.2) +
          f (imaginaryCoordinate (K a.1) a.2.1.1 a.2.1.2)) := by
  rcases a with ⟨r,⟨⟨i,j⟩,hij⟩⟩
  simp only [Fintype.sum_bool,entryCoordinateVariance,Bool.false_eq_true,↓reduceIte]
  by_cases he : i=j
  · subst j
    rw [(W.entryCumulantCoefficient_diagonal N hN r i true).2,
      (W.entryCumulantCoefficient_diagonal N hN r i false).1]
    simp [physicalEntryDirection,hf]
  · have hlt : i < j := lt_of_le_of_ne hij he
    rw [(W.entryCumulantCoefficient_complex hβ N hN (r,⟨(i,j),hij⟩) hlt true).2,
      (W.entryCumulantCoefficient_complex hβ N hN (r,⟨(i,j),hij⟩) hlt false).1]
    simp [physicalEntryDirection,he,hf,mul_add,add_comm]

/-- Reindex and normalize all actual real coordinate variances. -/
theorem actual_coordinate_function_real {R : Type*} [Ring R] [Algebra ℂ R]
    (hβ : β=.one) (N : ℕ) (hN : 0<N) (K : Fin k → R)
    (f : Matrix (Fin N) (Fin N) R → ℂ) (hf : f 0=0) :
    (∑ v : EntryIndex k N × Bool, W.entryCoordinateVariance N v *
      f (physicalEntryDirection K v.1 v.2)) =
    (N:ℂ)⁻¹ * ∑ r,
      ((∑ i,∑ j, if i<j then f (realCoordinate (K r) i j) else 0) +
        ∑ i, (W.diagonalVarianceProfile N r i:ℂ)*f (Matrix.stdBasisMatrix i i (K r))) := by
  simp only [Fintype.sum_prod_type]
  simp_rw [W.entry_coordinate_function_real hβ N hN K f hf]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply (sum_upper_triangular
    (fun i j => (N:ℂ)⁻¹ * f (realCoordinate (K r) i j))
    (fun i => ((W.diagonalVarianceProfile N r i:ℂ)/(N:ℂ)) *
      f (Matrix.stdBasisMatrix i i (K r)))).trans
  simp only [mul_add,Finset.mul_sum,mul_ite,mul_zero,div_eq_mul_inv]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The complex entries retain the exact factor one half for each real direction. -/
theorem actual_coordinate_function_complex {R : Type*} [Ring R] [Algebra ℂ R]
    (hβ : β=.two) (N : ℕ) (hN : 0<N) (K : Fin k → R)
    (f : Matrix (Fin N) (Fin N) R → ℂ) (hf : f 0=0) :
    (∑ v : EntryIndex k N × Bool, W.entryCoordinateVariance N v *
      f (physicalEntryDirection K v.1 v.2)) =
    (N:ℂ)⁻¹ * ∑ r,
      ((1/2:ℂ)*(∑ i,∑ j, if i<j then
        f (realCoordinate (K r) i j)+f (imaginaryCoordinate (K r) i j) else 0) +
        ∑ i, (W.diagonalVarianceProfile N r i:ℂ)*f (Matrix.stdBasisMatrix i i (K r))) := by
  simp only [Fintype.sum_prod_type]
  simp_rw [W.entry_coordinate_function_complex hβ N hN K f hf]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply (sum_upper_triangular
    (fun i j => ((N:ℂ)⁻¹/2) *
      (f (realCoordinate (K r) i j)+f (imaginaryCoordinate (K r) i j)))
    (fun i => ((W.diagonalVarianceProfile N r i:ℂ)/(N:ℂ)) *
      f (Matrix.stdBasisMatrix i i (K r)))).trans
  simp only [mul_add,Finset.mul_sum,mul_ite,mul_zero,div_eq_mul_inv,one_mul,mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Unnormalized trace pairing of the actual real coordinate covariances. -/
theorem actual_trace_pairing_real {R : Type*} [Ring R] [Algebra ℂ R]
    (hβ : β=.one) (N : ℕ) (hN : 0<N) (K : Fin k → R)
    (φ : R →ₗ[ℂ] ℂ) (A B : Matrix (Fin N) (Fin N) R) :
    (∑ v : EntryIndex k N × Bool, W.entryCoordinateVariance N v *
      (φ (Matrix.trace (physicalEntryDirection K v.1 v.2*A))*
       φ (Matrix.trace (physicalEntryDirection K v.1 v.2*B)))) =
    (N:ℂ)⁻¹ * ∑ r,
      (Matrix.trace (physicalTraceMatrix φ (K r) A * physicalTraceMatrix φ (K r) B) +
      Matrix.trace (physicalTraceMatrix φ (K r) A * (physicalTraceMatrix φ (K r) B).transpose) +
      ∑ i, ((W.diagonalVarianceProfile N r i:ℂ)-2)*
        (physicalTraceMatrix φ (K r) A i i * physicalTraceMatrix φ (K r) B i i)) := by
  rw [W.actual_coordinate_function_real hβ N hN K
    (fun U => φ (Matrix.trace (U*A))*φ (Matrix.trace (U*B))) (by simp)]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have hd : (fun a b : Fin N => LinearOrder.toDecidableEq a b) =
      (inferInstance : DecidableEq (Fin N)) := Subsingleton.elim _ _
  simpa only [hd] using
    real_trace_covariance φ (K r) A B (fun i => (W.diagonalVarianceProfile N r i:ℂ))

/-- Unnormalized trace pairing of the actual complex coordinate covariances. -/
theorem actual_trace_pairing_complex {R : Type*} [Ring R] [Algebra ℂ R]
    (hβ : β=.two) (N : ℕ) (hN : 0<N) (K : Fin k → R)
    (φ : R →ₗ[ℂ] ℂ) (A B : Matrix (Fin N) (Fin N) R) :
    (∑ v : EntryIndex k N × Bool, W.entryCoordinateVariance N v *
      (φ (Matrix.trace (physicalEntryDirection K v.1 v.2*A))*
       φ (Matrix.trace (physicalEntryDirection K v.1 v.2*B)))) =
    (N:ℂ)⁻¹ * ∑ r,
      (Matrix.trace (physicalTraceMatrix φ (K r) A * physicalTraceMatrix φ (K r) B) +
      ∑ i, ((W.diagonalVarianceProfile N r i:ℂ)-1)*
        (physicalTraceMatrix φ (K r) A i i * physicalTraceMatrix φ (K r) B i i)) := by
  rw [W.actual_coordinate_function_complex hβ N hN K
    (fun U => φ (Matrix.trace (U*A))*φ (Matrix.trace (U*B))) (by simp)]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have hd : (fun a b : Fin N => LinearOrder.toDecidableEq a b) =
      (inferInstance : DecidableEq (Fin N)) := Subsingleton.elim _ _
  simpa only [hd] using
    complex_trace_covariance φ (K r) A B (fun i => (W.diagonalVarianceProfile N r i:ℂ))

/-- Equation (4.30), with the actual diagonal profile, in the real class. -/
theorem actual_bilinear_trace_covariance_real {d : ℕ} (hβ : β=.one)
    (P : Pencil k d) (N : ℕ) (hN : 0<N)
    (A B : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
    let tr := Matrix.traceLinearMap (Fin (d+1)) ℂ ℂ
    (∑ v : EntryIndex k N × Bool, W.entryCoordinateVariance N v *
      (physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*A) *
       physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*B))) =
    (N:ℂ)⁻¹ ^ 3 * ∑ r,
      (Matrix.trace (physicalTraceMatrix tr (P.K r) A * physicalTraceMatrix tr (P.K r) B) +
       Matrix.trace (physicalTraceMatrix tr (P.K r) A * (physicalTraceMatrix tr (P.K r) B).transpose) +
       ∑ i, ((W.diagonalVarianceProfile N r i:ℂ)-2)*
         (physicalTraceMatrix tr (P.K r) A i i * physicalTraceMatrix tr (P.K r) B i i)) := by
  dsimp only
  let tr := Matrix.traceLinearMap (Fin (d+1)) ℂ ℂ
  have h := W.actual_trace_pairing_real hβ N hN P.K tr A B
  have hs (U : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
      physicalScalarTrace (N:ℂ)⁻¹ U = (N:ℂ)⁻¹ * tr (Matrix.trace U) := by
    simp [physicalScalarTrace_apply,physicalBlockMean,tr]
  simp_rw [hs]
  calc
    _ = (N:ℂ)⁻¹ ^ 2 * ∑ v : EntryIndex k N × Bool,
        W.entryCoordinateVariance N v *
          (tr (Matrix.trace (physicalEntryDirection P.K v.1 v.2*A))*
           tr (Matrix.trace (physicalEntryDirection P.K v.1 v.2*B))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring
    _ = _ := by rw [h]; ring

/-- Equation (4.30), with the actual diagonal profile, in the complex class. -/
theorem actual_bilinear_trace_covariance_complex {d : ℕ} (hβ : β=.two)
    (P : Pencil k d) (N : ℕ) (hN : 0<N)
    (A B : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
    let tr := Matrix.traceLinearMap (Fin (d+1)) ℂ ℂ
    (∑ v : EntryIndex k N × Bool, W.entryCoordinateVariance N v *
      (physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*A) *
       physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*B))) =
    (N:ℂ)⁻¹ ^ 3 * ∑ r,
      (Matrix.trace (physicalTraceMatrix tr (P.K r) A * physicalTraceMatrix tr (P.K r) B) +
       ∑ i, ((W.diagonalVarianceProfile N r i:ℂ)-1)*
         (physicalTraceMatrix tr (P.K r) A i i * physicalTraceMatrix tr (P.K r) B i i)) := by
  dsimp only
  let tr := Matrix.traceLinearMap (Fin (d+1)) ℂ ℂ
  have h := W.actual_trace_pairing_complex hβ N hN P.K tr A B
  have hs (U : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
      physicalScalarTrace (N:ℂ)⁻¹ U = (N:ℂ)⁻¹ * tr (Matrix.trace U) := by
    simp [physicalScalarTrace_apply,physicalBlockMean,tr]
  simp_rw [hs]
  calc
    _ = (N:ℂ)⁻¹ ^ 2 * ∑ v : EntryIndex k N × Bool,
        W.entryCoordinateVariance N v *
          (tr (Matrix.trace (physicalEntryDirection P.K v.1 v.2*A))*
           tr (Matrix.trace (physicalEntryDirection P.K v.1 v.2*B))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring
    _ = _ := by rw [h]; ring

end WignerInput
end PolynomialWigner
