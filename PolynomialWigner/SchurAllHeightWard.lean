import PolynomialWigner.SchurBootstrapWard

/-! Ward bounds at every positive height. The fixed Schur background remains
bounded rather than being artificially divided by η, which allows the same
ordinary bootstrap to start above height one. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section Scalar
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The actual scalar row estimate retains its bounded background at all heights. -/
theorem hermitian_schur_row_scale_allHeight (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η ηs : ℝ) (hη : 0<η) (hs : ηs=η ∨ ηs= -η)
    (D : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D)
    (d v M : ℝ) (hDb : L2ActionBound D.conjTranspose d) (hV : L2ActionBound V v)
    (hdiag : ∀i,‖schurHermitianResolvent D V H E η i i‖≤M) (i : m) :
    rowEnergy (schurHermitianResolvent D V H E ηs) i≤2*d^2+2*v^2*M/η := by
  have hh := hermitian_schur_row_bound H hH E η ηs hη hs D V hD d v hDb hV i
  rw [schur_hermitianImag_diagonal_re] at hh
  apply hh.trans
  have him := (Complex.im_le_norm _).trans (hdiag i)
  calc
    _ ≤ 2*d^2+(2*v^2/η)*M :=
      add_le_add_left (mul_le_mul_of_nonneg_left him (by positivity)) _
    _ = _ := by ring

/-- The actual adjoint identity supplies the same all-height column estimate. -/
theorem hermitian_schur_column_scale_allHeight (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η ηs : ℝ) (hη : 0<η) (hs : ηs=η ∨ ηs= -η)
    (D : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D)
    (d v M : ℝ) (hDb : L2ActionBound D.conjTranspose d) (hV : L2ActionBound V v)
    (hdiag : ∀i,‖schurHermitianResolvent D V H E η i i‖≤M) (i : m) :
    rowEnergy (schurHermitianResolvent D V H E ηs).conjTranspose i≤2*d^2+2*v^2*M/η := by
  rw [schurHermitianResolvent_adjoint D V H hH E ηs hD]
  apply hermitian_schur_row_scale_allHeight H hH E η (-ηs) hη _ D V hD d v M hDb hV hdiag i
  rcases hs with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg η)
end Scalar

variable {k d N : ℕ}
namespace Pencil.SchurRepresentation
variable {P : Pencil k d} {X : Fin k → Matrix (Fin N) (Fin N) ℂ}

/-- Actual block-column Frobenius energy has the Ward scale 1/η. -/
theorem column_energy_of_entrywise_diagonal_allHeight (S : P.SchurRepresentation X)
    (E η a v M : ℝ) (hη : 0<η)
    (hD : L2ActionBound S.D.conjTranspose a) (hV : L2ActionBound S.V v)
    (hdiag : ∀ i, ‖P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i i‖≤M)
    (j : Fin N) :
    (∑ i, entryEnergy (P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i j)) ≤
      (d+1 : ℝ)*(2*a^2+2*v^2*M/η) := by
  rw [Pencil.physicalResolvent,physicalBlocks_column_energy,S.inverse_eq_schur E η hη.ne']
  calc
    _ ≤ ∑ _β : Fin (d+1), (2*a^2+2*v^2*M/η) := by
      apply Finset.sum_le_sum
      intro β _
      exact hermitian_schur_column_scale_allHeight S.H S.hermitian_H E η η hη (Or.inl rfl)
        S.D S.V S.hermitian_D a v M hD hV
        (S.scalar_diagonal_bound_of_entrywise E η M hη.ne' hdiag) (β,j)
    _ = _ := by simp; ring

/-- Actual block-row Frobenius energy has the same Ward scale. -/
theorem row_energy_of_entrywise_diagonal_allHeight (S : P.SchurRepresentation X)
    (E η a v M : ℝ) (hη : 0<η)
    (hD : L2ActionBound S.D.conjTranspose a) (hV : L2ActionBound S.V v)
    (hdiag : ∀ i, ‖P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i i‖≤M)
    (i : Fin N) :
    (∑ j, entryEnergy (P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i j)) ≤
      (d+1 : ℝ)*(2*a^2+2*v^2*M/η) := by
  rw [Pencil.physicalResolvent,physicalBlocks_row_energy,S.inverse_eq_schur E η hη.ne']
  calc
    _ ≤ ∑ _α : Fin (d+1), (2*a^2+2*v^2*M/η) := by
      apply Finset.sum_le_sum
      intro α _
      exact hermitian_schur_row_scale_allHeight S.H S.hermitian_H E η η hη (Or.inl rfl)
        S.D S.V S.hermitian_D a v M hD hV
        (S.scalar_diagonal_bound_of_entrywise E η M hη.ne' hdiag) (α,i)
    _ = _ := by simp; ring

/-- The total minor energy needed for quadratic concentration is O(N/η). -/
theorem total_energy_of_entrywise_diagonal_allHeight (S : P.SchurRepresentation X)
    (E η a v M : ℝ) (hη : 0<η)
    (hD : L2ActionBound S.D.conjTranspose a) (hV : L2ActionBound S.V v)
    (hdiag : ∀ i, ‖P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i i‖≤M) :
    (∑ i, ∑ j, entryEnergy (P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i j)) ≤
      (N : ℝ)*(d+1 : ℝ)*(2*a^2+2*v^2*M/η) := by
  calc
    _ ≤ ∑ _i : Fin N, (d+1 : ℝ)*(2*a^2+2*v^2*M/η) :=
      Finset.sum_le_sum (fun i _ => S.row_energy_of_entrywise_diagonal_allHeight E η a v M hη hD hV hdiag i)
    _ = _ := by simp; ring

/-- The entrywise internal block norm obeys the same row square-sum bound. -/
theorem row_norm_square_sum_of_entrywise_diagonal_allHeight (S : P.SchurRepresentation X)
    (E η a v M : ℝ) (hη : 0<η)
    (hD : L2ActionBound S.D.conjTranspose a) (hV : L2ActionBound S.V v)
    (hdiag : ∀ i, ‖P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i i‖≤M)
    (i : Fin N) :
    (∑ j, ‖P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i j‖^2) ≤
      (d+1 : ℝ)*(2*a^2+2*v^2*M/η) :=
  (Finset.sum_le_sum (fun j _ => internalMatrix_norm_sq_le_energy _)).trans
    (S.row_energy_of_entrywise_diagonal_allHeight E η a v M hη hD hV hdiag i)

/-- The column square-sum estimate used in full/minor trace removal. -/
theorem column_norm_square_sum_of_entrywise_diagonal_allHeight (S : P.SchurRepresentation X)
    (E η a v M : ℝ) (hη : 0<η)
    (hD : L2ActionBound S.D.conjTranspose a) (hV : L2ActionBound S.V v)
    (hdiag : ∀ i, ‖P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i i‖≤M)
    (j : Fin N) :
    (∑ i, ‖P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i j‖^2) ≤
      (d+1 : ℝ)*(2*a^2+2*v^2*M/η) :=
  (Finset.sum_le_sum (fun i _ => internalMatrix_norm_sq_le_energy _)).trans
    (S.column_energy_of_entrywise_diagonal_allHeight E η a v M hη hD hV hdiag j)

/-- The proved quadratic coefficient norm takes the expected N/η Ward scale. -/
theorem quadratic_coefficient_energy_of_entrywise_diagonal_allHeight (S : P.SchurRepresentation X)
    (E η a v M : ℝ) (hη : 0<η)
    (hD : L2ActionBound S.D.conjTranspose a) (hV : L2ActionBound S.V v)
    (hdiag : ∀ i, ‖P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i i‖≤M)
    (α γ : Fin (d+1)) :
    coefficientSquareSum (P.minorQuadraticCoefficient
      (P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X) α γ) ≤
      P.schurCoefficientEnergyConstant*((N : ℝ)*(d+1 : ℝ)*(2*a^2+2*v^2*M/η)) := by
  exact (P.minorQuadraticCoefficient_energy_le _ α γ).trans
    (mul_le_mul_of_nonneg_left
      (S.total_energy_of_entrywise_diagonal_allHeight E η a v M hη hD hV hdiag)
      P.schurCoefficientEnergyConstant_nonneg)

/-- The proved linear coefficient norm takes the expected 1/η Ward scale. -/
theorem linear_coefficient_energy_of_entrywise_diagonal_allHeight (S : P.SchurRepresentation X)
    (E η a v M : ℝ) (hη : 0<η)
    (hD : L2ActionBound S.D.conjTranspose a) (hV : L2ActionBound S.V v)
    (hdiag : ∀ i, ‖P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i i‖≤M)
    (j : Fin N) (α γ : Fin (d+1)) :
    linearCoefficientEnergy (P.minorLinearCoefficient
      (P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X) j α γ) ≤
      (∑ r, entryEnergy (P.K r))*((d+1 : ℝ)*(2*a^2+2*v^2*M/η)) := by
  exact (P.minorLinearCoefficient_energy_le _ j α γ).trans
    (mul_le_mul_of_nonneg_left
      (S.column_energy_of_entrywise_diagonal_allHeight E η a v M hη hD hV hdiag j)
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)))))

end Pencil.SchurRepresentation
/-- The full/minor trace-removal term has the quantitative 1/(Nη) scale
once the diagonal block and its Schur inverse are bounded. -/
theorem Pencil.trace_removal_bound_of_entrywise_diagonal_allHeight (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose=X r) (S : P.SchurRepresentation X)
    (E η a v M B : ℝ) (hη : 0<η) (hM : 0≤M) (hB : 0≤B)
    (hD : L2ActionBound S.D.conjTranspose a) (hV : L2ActionBound S.V v)
    (hdiag : ∀ i, ‖P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i i‖≤M)
    (i : Fin (N+1)) (hSchur : ‖P.actualSchurComplement ((E : ℂ)+(η : ℂ)*Complex.I) X i‖≤B) :
    ‖P.resolventMean ((E : ℂ)+(η : ℂ)*Complex.I) X-
      (((N+1 : ℕ) : ℂ)⁻¹) • ∑ j,
        P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) (inputMinor X i) j j‖ ≤
      (((N+1 : ℕ) : ℝ)⁻¹)*(M+(d+1 : ℝ)^3*B*(2*a^2+2*v^2*M/η)) := by
  let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
  let G := P.physicalResolvent z X
  let C : ℝ := (d+1 : ℝ)*(2*a^2+2*v^2*M/η)
  have hC : 0≤C := by dsimp [C]; positivity
  have hr : (∑ j, ‖G i (i.succAbove j)‖^2)≤C := by
    have h := S.row_norm_square_sum_of_entrywise_diagonal_allHeight E η a v M hη hD hV hdiag i
    change (∑ j, ‖G i j‖^2)≤C at h
    rw [Fin.sum_univ_succAbove _ i] at h
    linarith [sq_nonneg ‖G i i‖]
  have hc : (∑ j, ‖G (i.succAbove j) i‖^2)≤C := by
    have h := S.column_norm_square_sum_of_entrywise_diagonal_allHeight E η a v M hη hD hV hdiag i
    change (∑ j, ‖G j i‖^2)≤C at h
    rw [Fin.sum_univ_succAbove _ i] at h
    linarith [sq_nonneg ‖G i i‖]
  have hz : z.im≠0 := by simpa [z] using hη.ne'
  apply (P.resolventMean_sub_minor_mean_norm_le hP z hz X hX i).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add (hdiag i)
  have hroot : Real.sqrt (∑ j, ‖G (i.succAbove j) i‖^2)*Real.sqrt (∑ j, ‖G i (i.succAbove j)‖^2)≤C := by
    apply (mul_le_mul (Real.sqrt_le_sqrt hc) (Real.sqrt_le_sqrt hr)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    rw [← pow_two,Real.sq_sqrt hC]
  calc
    _ = (d+1 : ℝ)^2*‖P.actualSchurComplement z X i‖*
      (Real.sqrt (∑ j, ‖G (i.succAbove j) i‖^2)*Real.sqrt (∑ j, ‖G i (i.succAbove j)‖^2)) := by ring
    _ ≤ (d+1 : ℝ)^2*B*C :=
      mul_le_mul (mul_le_mul_of_nonneg_left hSchur (sq_nonneg _)) hroot (by positivity) (by positivity)
    _ = _ := by dsimp [C]; ring

end PolynomialWigner
