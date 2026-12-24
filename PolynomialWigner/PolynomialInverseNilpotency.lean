import PolynomialWigner.FreePolynomialSeriesProduct

/-! A polynomial inverse of an affine free pencil forces joint nilpotency of
its normalized coefficient tuple. This argument requires no minimality. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
set_option maxHeartbeats 1200000

def freeCoefficientLM (w : List (Fin k)) : NCPolynomial k →ₗ[ℂ] ℂ :=
  (Finsupp.lapply w).comp (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R:=ℂ) (X:=Fin k)).toLinearMap

@[simp] theorem freeCoefficientLM_apply (w : List (Fin k)) (p : NCPolynomial k) :
    freeCoefficientLM w p=freeCoefficients p w := rfl

@[simp] theorem freeCoefficients_generator (r : Fin k) :
    freeCoefficients (FreeAlgebra.ι ℂ r)=Finsupp.single [r] 1 := by
  simp [freeCoefficients,FreeAlgebra.equivMonoidAlgebraFreeMonoid,MonoidAlgebra.of_apply]
  rfl

@[simp] theorem freeCoefficient_generator_mul_nil (r : Fin k) (p : NCPolynomial k) :
    freeCoefficients (FreeAlgebra.ι ℂ r*p) []=0 := by
  rw [freeCoefficients_mul_wordConvolution,freeCoefficients_generator]
  simp [wordConvolution]

@[simp] theorem freeCoefficient_generator_mul_cons (r t : Fin k) (p : NCPolynomial k)
    (w : List (Fin k)) :
    freeCoefficients (FreeAlgebra.ι ℂ r*p) (t::w)=if t=r then freeCoefficients p w else 0 := by
  rw [freeCoefficients_mul_wordConvolution,freeCoefficients_generator,wordConvolution]
  have hz : Finsupp.single [r] (1:ℂ) []=0 := by simp
  rw [hz,zero_mul,zero_add]
  by_cases h : t=r
  · subst t
    have he : (fun v:List (Fin k)=>Finsupp.single [r] (1:ℂ) (r::v))=Finsupp.single [] 1 := by
      ext v
      simp [Finsupp.single_apply]
    rw [he]
    have hconv : wordConvolution (Finsupp.single ([]:List (Fin k)) (1:ℂ)) (freeCoefficients p) w=
        freeCoefficients p w := by
      cases w <;> simp [wordConvolution,Finsupp.single_apply,wordConvolution_zero_left]
    simpa using hconv
  · have he : (fun v:List (Fin k)=>Finsupp.single [r] (1:ℂ) (t::v))=fun _=>0 := by
      ext v
      simp [Finsupp.single_apply,h,Ne.symm h]
    simp [he,wordConvolution_zero_left,h]

def polynomialMatrixCoefficient (Q : Matrix κ κ (NCPolynomial k)) (w : List (Fin k)) :
    Matrix κ κ ℂ := (freeCoefficientLM w).mapMatrix Q

@[simp] theorem polynomialMatrixCoefficient_apply (Q : Matrix κ κ (NCPolynomial k))
    (w : List (Fin k)) (i j : κ) :
    polynomialMatrixCoefficient Q w i j=freeCoefficients (Q i j) w := rfl

def homogeneousFreePencil (A : Fin k → Matrix κ κ ℂ) : Matrix κ κ (NCPolynomial k) :=
  ∑r,matrixScalarTensor (A r) (FreeAlgebra.ι ℂ r)

theorem polynomialMatrixCoefficient_homogeneous_mul_nil (A : Fin k → Matrix κ κ ℂ)
    (Q : Matrix κ κ (NCPolynomial k)) :
    polynomialMatrixCoefficient (homogeneousFreePencil A*Q) []=0 := by
  ext i j
  change freeCoefficientLM [] ((homogeneousFreePencil A*Q) i j)=0
  simp only [homogeneousFreePencil,Matrix.sum_mul,Matrix.sum_apply,Matrix.mul_apply,
    matrixScalarTensor_apply,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,freeCoefficientLM_apply,
    freeCoefficient_generator_mul_nil,smul_zero,Finset.sum_const_zero,Matrix.zero_apply]

theorem polynomialMatrixCoefficient_homogeneous_mul_cons (A : Fin k → Matrix κ κ ℂ)
    (Q : Matrix κ κ (NCPolynomial k)) (r : Fin k) (w : List (Fin k)) :
    polynomialMatrixCoefficient (homogeneousFreePencil A*Q) (r::w)=
      A r*polynomialMatrixCoefficient Q w := by
  ext i j
  change freeCoefficientLM (r::w) ((homogeneousFreePencil A*Q) i j)=_
  simp only [homogeneousFreePencil,Matrix.sum_mul,Matrix.sum_apply,Matrix.mul_apply,
    matrixScalarTensor_apply,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,freeCoefficientLM_apply,
    freeCoefficient_generator_mul_cons,smul_eq_mul]
  simp [mul_ite,Finset.sum_ite_irrel,polynomialMatrixCoefficient_apply]

@[simp] theorem polynomialMatrixCoefficient_one_nil :
    polynomialMatrixCoefficient (1:Matrix κ κ (NCPolynomial k)) []=1 := by
  ext i j
  change freeCoefficients (if i=j then 1 else 0) []=if i=j then 1 else 0
  split_ifs <;> simp [freeCoefficients,MonoidAlgebra.one_def,Finsupp.single_apply]
  rfl

@[simp] theorem polynomialMatrixCoefficient_one_cons (r : Fin k) (w : List (Fin k)) :
    polynomialMatrixCoefficient (1:Matrix κ κ (NCPolynomial k)) (r::w)=0 := by
  ext i j
  change freeCoefficients (if i=j then 1 else 0) (r::w)=0
  split_ifs <;> simp [freeCoefficients,MonoidAlgebra.one_def,Finsupp.single_apply]
  change ([]:List (Fin k))≠r::w
  simp

theorem polynomialMatrixCoefficient_sub (P Q : Matrix κ κ (NCPolynomial k)) (w : List (Fin k)) :
    polynomialMatrixCoefficient (P-Q) w=polynomialMatrixCoefficient P w-polynomialMatrixCoefficient Q w := by
  ext i j
  exact (freeCoefficientLM w).map_sub (P i j) (Q i j)

/-- The polynomial inverse has precisely the free geometric-series
coefficients, including the constant coefficient. -/
theorem polynomial_inverse_word_coefficients (A : Fin k → Matrix κ κ ℂ)
    (Q : Matrix κ κ (NCPolynomial k)) (hQ : (1-homogeneousFreePencil A)*Q=1)
    (w : List (Fin k)) : polynomialMatrixCoefficient Q w=wordProduct A w := by
  have he : Q-homogeneousFreePencil A*Q=1 := by simpa [sub_mul] using hQ
  induction w with
  | nil =>
    have h := congrArg (fun P=>polynomialMatrixCoefficient P []) he
    simpa [polynomialMatrixCoefficient_sub,polynomialMatrixCoefficient_homogeneous_mul_nil,wordProduct] using h
  | cons r w ih =>
    have h := congrArg (fun P=>polynomialMatrixCoefficient P (r::w)) he
    dsimp only at h
    rw [polynomialMatrixCoefficient_sub,polynomialMatrixCoefficient_homogeneous_mul_cons,
      polynomialMatrixCoefficient_one_cons,sub_eq_zero,ih] at h
    simpa [wordProduct] using h

/-- A genuine polynomial inverse forces all sufficiently long coefficient
words to vanish. No controllability or observability is required. -/
theorem jointlyNilpotent_of_polynomial_inverse (A : Fin k → Matrix κ κ ℂ)
    (Q : Matrix κ κ (NCPolynomial k)) (hQ : (1-homogeneousFreePencil A)*Q=1) :
    ∃n:ℕ,JointlyNilpotentAt A n := by
  let n := (Finset.univ.sup fun ij:κ×κ=>freeDegree (Q ij.1 ij.2))+1
  refine ⟨n,?_⟩
  intro w hw
  rw [← polynomial_inverse_word_coefficients A Q hQ w]
  ext i j
  apply freeCoefficients_eq_zero_of_degree_lt
  have hle : freeDegree (Q i j)≤Finset.univ.sup (fun ij:κ×κ=>freeDegree (Q ij.1 ij.2)) :=
    Finset.le_sup (f:=fun ij:κ×κ=>freeDegree (Q ij.1 ij.2)) (Finset.mem_univ (i,j))
  change w.length=n at hw
  omega

end PolynomialWigner
