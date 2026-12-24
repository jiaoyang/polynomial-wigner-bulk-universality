import PolynomialWigner.PolynomialSchurData
import PolynomialWigner.MinimalSchurDecomposition

/-! Evaluation of literal polynomial Schur identities at arbitrary Hermitian
matrices, for the supplied pencil without a minimality assumption. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
namespace Pencil
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (L : Pencil k (Fintype.card κ))
variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The pencil evaluated over any complex algebra before flattening blocks. -/
def algebraEvaluation (X : Fin k→R) (z : ℂ) :
    Matrix (Fin (Fintype.card κ+1)) (Fin (Fintype.card κ+1)) R :=
  matrixScalarTensor (L.constant z) 1-∑r,matrixScalarTensor (L.K r) (X r)

theorem algebraEvaluation_eq_polynomialSchur (X : Fin k→R) (z : ℂ) :
    L.algebraEvaluation X z =
      (Matrix.fromBlocks (fun _ _:Unit=>evalStarAlgebra L.schurDiagonalPolynomial X-z • 1)
        (evalAlgebraMatrix L.schurRowPolynomial X)
        (evalAlgebraMatrix L.schurColumnPolynomial X)
        (evalAlgebraMatrix L.schurAuxiliaryPolynomial X)).submatrix
          (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm := by
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩ := (distinguishedIndexEquiv κ).surjective i
  obtain ⟨j,rfl⟩ := (distinguishedIndexEquiv κ).surjective j
  simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · cases i; cases j
    simp [algebraEvaluation,Pencil.constant,distinguished,evalStarAlgebra,
      evalAlgebraMatrix,schurDiagonalPolynomial,schurPolynomialMatrix,affinePolynomialMatrix_apply,
      schurIndexedConstant,schurIndexedCoefficient,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂,Matrix.sum_apply,sub_smul,distinguishedIndexEquiv]
    module
  · cases i
    simp [algebraEvaluation,Pencil.constant,distinguished,
      evalAlgebraMatrix,schurRowPolynomial,schurPolynomialMatrix,affinePolynomialMatrix_apply,
      schurIndexedConstant,schurIndexedCoefficient,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂,Matrix.sum_apply,distinguishedIndexEquiv]
  · cases j
    simp [algebraEvaluation,Pencil.constant,distinguished,
      evalAlgebraMatrix,schurColumnPolynomial,schurPolynomialMatrix,affinePolynomialMatrix_apply,
      schurIndexedConstant,schurIndexedCoefficient,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂,Matrix.sum_apply,distinguishedIndexEquiv]
  · simp [algebraEvaluation,Pencil.constant,distinguished,
      evalAlgebraMatrix,schurAuxiliaryPolynomial,schurAuxiliaryConstant,schurAuxiliaryCoefficient,
      affinePolynomialMatrix_apply,schurIndexedConstant,schurIndexedCoefficient,Matrix.toBlocks₂₂,
      Matrix.sum_apply,distinguishedIndexEquiv]

section Star
variable [StarRing R] [StarModule ℂ R]

theorem schurPolynomialMatrix_eval_hermitian (X : Fin k→R) (hX : ∀r,star (X r)=X r) :
    (evalAlgebraMatrix L.schurPolynomialMatrix X).conjTranspose=
      evalAlgebraMatrix L.schurPolynomialMatrix X := by
  have h₀ (i j) : star (L.schurIndexedConstant j i)=L.schurIndexedConstant i j := by
    have h := congrArg (fun M=>M (distinguishedIndexEquiv κ i) (distinguishedIndexEquiv κ j)) L.hermitian₀
    exact h
  have hK (r:Fin k) (i j) : star (L.schurIndexedCoefficient r j i)=L.schurIndexedCoefficient r i j := by
    have h := congrArg (fun M=>M (distinguishedIndexEquiv κ i) (distinguishedIndexEquiv κ j)) (L.hermitian r)
    exact h
  rw [schurPolynomialMatrix,evalAlgebraMatrix_affinePolynomialMatrix]
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply,Matrix.sub_apply,Matrix.sum_apply,matrixScalarTensor_apply,
    star_sub,star_sum,star_smul,star_one,hX,h₀,hK]

theorem schurAuxiliaryPolynomial_eval_hermitian (X : Fin k→R) (hX : ∀r,star (X r)=X r) :
    (evalAlgebraMatrix L.schurAuxiliaryPolynomial X).conjTranspose=
      evalAlgebraMatrix L.schurAuxiliaryPolynomial X := by
  apply Matrix.ext
  intro i j
  have h := congrArg (fun M=>M (Sum.inr i) (Sum.inr j)) (L.schurPolynomialMatrix_eval_hermitian X hX)
  simpa [schurAuxiliaryPolynomial,schurAuxiliaryConstant,schurAuxiliaryCoefficient,
    schurPolynomialMatrix,evalAlgebraMatrix,Matrix.conjTranspose_apply,
    affinePolynomialMatrix_apply,Matrix.toBlocks₂₂] using h

theorem schurRowPolynomial_eval_eq_adjoint_column (X : Fin k→R) (hX : ∀r,star (X r)=X r) :
    evalAlgebraMatrix L.schurRowPolynomial X=
      (evalAlgebraMatrix L.schurColumnPolynomial X).conjTranspose := by
  apply Matrix.ext
  intro i j
  exact (congrArg (fun M=>M (Sum.inl i) (Sum.inr j))
    (L.schurPolynomialMatrix_eval_hermitian X hX)).symm
end Star

namespace PolynomialSchurRealization
variable {L} {p : NCPolynomial k} (S : L.PolynomialSchurRealization p)
variable [StarRing R] [StarModule ℂ R]

theorem auxiliary_inverse_eval (X : Fin k→R) :
    evalAlgebraMatrix L.schurAuxiliaryPolynomial X*evalAlgebraMatrix S.inversePolynomial X=1 ∧
    evalAlgebraMatrix S.inversePolynomial X*evalAlgebraMatrix L.schurAuxiliaryPolynomial X=1 := by
  constructor
  · rw [←evalAlgebraMatrix_mul,S.auxiliary_mul_inverse,evalAlgebraMatrix_one]
  · rw [←evalAlgebraMatrix_mul,S.inverse_mul_auxiliary,evalAlgebraMatrix_one]

theorem schur_eval (X : Fin k→R) :
    evalStarAlgebra L.schurDiagonalPolynomial X-
      (evalAlgebraMatrix L.schurRowPolynomial X*evalAlgebraMatrix S.inversePolynomial X*
        evalAlgebraMatrix L.schurColumnPolynomial X) () ()=evalStarAlgebra p X := by
  rw [←evalAlgebraMatrix_mul,←evalAlgebraMatrix_mul]
  have h := congrArg (FreeAlgebra.lift ℂ X) S.schur
  simpa only [map_sub,evalStarAlgebra,evalAlgebraMatrix,Matrix.map_apply] using h

theorem inversePolynomial_eval_hermitian
    (X : Fin k→R) (hX : ∀r,star (X r)=X r) :
    (evalAlgebraMatrix S.inversePolynomial X).conjTranspose=evalAlgebraMatrix S.inversePolynomial X := by
  let Q := evalAlgebraMatrix S.inversePolynomial X
  let D := evalAlgebraMatrix L.schurAuxiliaryPolynomial X
  have hDQ : D*Q=1 := (S.auxiliary_inverse_eval X).1
  have hQD : Q.conjTranspose*D=1 := by
    have h := congrArg Matrix.conjTranspose hDQ
    rw [Matrix.conjTranspose_mul,L.schurAuxiliaryPolynomial_eval_hermitian X hX,
      Matrix.conjTranspose_one] at h
    exact h
  change Q.conjTranspose=Q
  calc
    Q.conjTranspose=Q.conjTranspose*(D*Q) := by rw [hDQ,Matrix.mul_one]
    _ =(Q.conjTranspose*D)*Q := (Matrix.mul_assoc _ _ _).symm
    _ = Q := by rw [hQD,Matrix.one_mul]


section Finite
variable {N : ℕ}

def matrixSchurPencil (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    Matrix (Unit⊕κ) (Unit⊕κ) (Matrix (Fin N) (Fin N) ℂ) :=
  Matrix.fromBlocks (fun _ _:Unit=>evalMatrix L.schurDiagonalPolynomial X-z • 1)
    (evalAlgebraMatrix L.schurRowPolynomial X)
    (evalAlgebraMatrix L.schurColumnPolynomial X)
    (evalAlgebraMatrix L.schurAuxiliaryPolynomial X)

def matrixSchurInverse (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    Matrix (Unit⊕κ) (Unit⊕κ) (Matrix (Fin N) (Fin N) ℂ) :=
  let b := evalAlgebraMatrix L.schurColumnPolynomial X
  operatorSchurInverse b.conjTranspose b (evalAlgebraMatrix S.inversePolynomial X)
    (fun _ _:Unit=>(evalMatrix p X-z • 1)⁻¹)

theorem evaluate_eq_comp (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    L.evaluate z X =
      (Matrix.comp (Unit⊕κ) (Unit⊕κ) (Fin N) (Fin N) ℂ
        (matrixSchurPencil (L:=L) X z)).submatrix
          (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _))
          (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _)) := by
  have he := L.algebraEvaluation_eq_polynomialSchur X z
  ext ⟨i,a⟩ ⟨j,b⟩
  have hh := congrArg (fun M=>M i j a b) he
  simpa only [Pencil.evaluate,algebraEvaluation,Matrix.sub_apply,Matrix.sum_apply,matrixScalarTensor,
    Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply,Matrix.comp_apply,Matrix.submatrix_apply,
    Equiv.prodCongr_apply,Equiv.coe_refl,id_eq,matrixSchurPencil] using hh

theorem matrixSchurInverse_right_inverse (hp : SelfAdjointPolynomial p)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (z : ℂ) (hz : z.im≠0) :
    matrixSchurPencil (L:=L) X z*S.matrixSchurInverse X z=1 := by
  let b := evalAlgebraMatrix L.schurColumnPolynomial X
  let Q := evalAlgebraMatrix S.inversePolynomial X
  let a : Matrix Unit Unit (Matrix (Fin N) (Fin N) ℂ) :=
    fun _ _=>evalMatrix L.schurDiagonalPolynomial X-z • 1
  let g : Matrix Unit Unit (Matrix (Fin N) (Fin N) ℂ) :=
    fun _ _=>(evalMatrix p X-z • 1)⁻¹
  have hself (r) : star (X r)=X r := hX r
  have hS : a-b.conjTranspose*Q*b=(fun _ _:Unit=>evalMatrix p X-z • 1) := by
    have hh := S.schur_eval X
    rw [L.schurRowPolynomial_eval_eq_adjoint_column X hself] at hh
    apply Matrix.ext
    intro u v
    cases u; cases v
    change evalMatrix L.schurDiagonalPolynomial X-z • 1-(b.conjTranspose*Q*b) () ()=_
    change evalMatrix L.schurDiagonalPolynomial X-(b.conjTranspose*Q*b) () ()=evalMatrix p X at hh
    rw [sub_right_comm,hh]
  have hd := isUnit_iff_ne_zero.mpr (hermitian_shift_det_ne_zero (evalMatrix p X) (hp N X hX) z hz)
  have hSg : (a-b.conjTranspose*Q*b)*g=1 := by
    rw [hS]
    apply Matrix.ext
    intro u v
    cases u; cases v
    simpa only [g,Matrix.mul_apply,Fintype.sum_unique,Matrix.one_apply_eq] using
      Matrix.mul_nonsing_inv (evalMatrix p X-z • 1) hd
  have hgS : g*(a-b.conjTranspose*Q*b)=1 := by
    rw [hS]
    apply Matrix.ext
    intro u v
    cases u; cases v
    simpa only [g,Matrix.mul_apply,Fintype.sum_unique,Matrix.one_apply_eq] using
      Matrix.nonsing_inv_mul (evalMatrix p X-z • 1) hd
  have hi := S.auxiliary_inverse_eval X
  have h := (operatorSchurInverse_two_sided a b.conjTranspose b
    (evalAlgebraMatrix L.schurAuxiliaryPolynomial X) Q g hi.1 hi.2 hSg hgS).1
  unfold matrixSchurPencil
  rw [L.schurRowPolynomial_eval_eq_adjoint_column X hself]
  exact h

theorem inverse_eq_comp (hp : SelfAdjointPolynomial p)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (z : ℂ) (hz : z.im≠0) :
    (L.evaluate z X)⁻¹=
      (Matrix.comp (Unit⊕κ) (Unit⊕κ) (Fin N) (Fin N) ℂ (S.matrixSchurInverse X z)).submatrix
        (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _))
        (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _)) := by
  have hi := S.matrixSchurInverse_right_inverse hp X hX z hz
  have hh := congrArg (Matrix.compRingEquiv (Unit⊕κ) (Fin N) ℂ) hi
  simp only [map_mul,map_one,Matrix.compRingEquiv_apply] at hh
  rw [evaluate_eq_comp (L:=L) X z,Matrix.inv_submatrix_equiv,Matrix.inv_eq_right_inv hh]


include S in
/-- The supplied literal polynomial Schur identities realize the same scalar
polynomial at every finite Hermitian matrix size. -/
theorem realizes (hp : SelfAdjointPolynomial p) : L.Realizes p := by
  intro N X z hX hz
  have hi := S.matrixSchurInverse_right_inverse hp X hX z hz
  have hh := congrArg (Matrix.compRingEquiv (Unit⊕κ) (Fin N) ℂ) hi
  simp only [map_mul,map_one,Matrix.compRingEquiv_apply] at hh
  constructor
  · rw [evaluate_eq_comp (L:=L) X z,Matrix.det_submatrix_equiv_self]
    exact Matrix.det_ne_zero_of_right_inverse hh
  · intro i j
    rw [S.inverse_eq_comp hp X hX z hz]
    change S.matrixSchurInverse X z (Sum.inl ()) (Sum.inl ()) i j=_
    rw [matrixSchurInverse,operatorSchurInverse_blocks]
    rfl

end Finite

end PolynomialSchurRealization
end Pencil
end PolynomialWigner
