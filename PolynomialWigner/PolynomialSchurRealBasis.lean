import PolynomialWigner.PolynomialSchurSpectralBasis
import PolynomialWigner.RealMinimalAssembly

/-! Reality of the actual Schur coefficients and a real spectral basis for
an arbitrary real polynomial pencil. Reality of the polynomial auxiliary
inverse is proved from its two-sided inverse identities. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
namespace Pencil.PolynomialSchurRealization
variable {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {L : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
variable (S : L.PolynomialSchurRealization p)
variable (hK0 : ∀i j,star (L.K₀ i j)=L.K₀ i j)
    (hK : ∀r i j,star (L.K r i j)=L.K r i j)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (hXreal : ∀r i j,star (X r i j)=X r i j)

include hK0 hK hXreal

 theorem schurPolynomialMatrix_eval_real (i j : Unit⊕κ) (a b : Fin N) :
    star (evalAlgebraMatrix L.schurPolynomialMatrix X i j a b)=
      evalAlgebraMatrix L.schurPolynomialMatrix X i j a b := by
  rw [Pencil.schurPolynomialMatrix,evalAlgebraMatrix_affinePolynomialMatrix]
  simp only [Pencil.schurIndexedConstant,Pencil.schurIndexedCoefficient,Matrix.submatrix_apply,
    Matrix.sub_apply,Matrix.sum_apply,matrixScalarTensor,Matrix.smul_apply,smul_eq_mul,
    star_sub,star_sum,star_mul,hK0,hK,hXreal,Matrix.one_apply,apply_ite,star_one,star_zero]
  simp only [mul_comm]

 theorem inversePolynomial_eval_real (i j : κ) (a b : Fin N) :
    star (evalAlgebraMatrix S.inversePolynomial X i j a b)=
      evalAlgebraMatrix S.inversePolynomial X i j a b := by
  let D := evalAlgebraMatrix L.schurAuxiliaryPolynomial X
  let Q := evalAlgebraMatrix S.inversePolynomial X
  let F := Matrix.compRingEquiv κ (Fin N) ℂ
  have hd : ∀u v,star (F D u v)=F D u v := by
    intro u v
    have h := schurPolynomialMatrix_eval_real hK0 hK X hXreal (Sum.inr u.1) (Sum.inr v.1) u.2 v.2
    simpa [F,D,Matrix.compRingEquiv,Matrix.comp_apply,Pencil.schurAuxiliaryPolynomial,
      Pencil.schurAuxiliaryConstant,Pencil.schurAuxiliaryCoefficient,Pencil.schurPolynomialMatrix,
      evalAlgebraMatrix,affinePolynomialMatrix_apply,Matrix.toBlocks₂₂] using h
  have hi := S.auxiliary_inverse_eval X
  have hDQ : F D*F Q=1 := by simpa only [map_mul,map_one] using congrArg F hi.1
  have hQD : F Q*F D=1 := by simpa only [map_mul,map_one] using congrArg F hi.2
  exact real_matrix_inverse_of_two_sided (F D) (F Q) hd hDQ hQD (i,a) (j,b)

 theorem schurLift_real : ∀i j,star (S.schurLift X i j)=S.schurLift X i j := by
  have hQ := S.inversePolynomial_eval_real hK0 hK X hXreal
  have hM := schurPolynomialMatrix_eval_real hK0 hK X hXreal
  intro i j
  change star (operatorSchurLift (evalAlgebraMatrix S.inversePolynomial X)
    (evalAlgebraMatrix L.schurColumnPolynomial X) ((distinguishedIndexEquiv κ).symm i.1) () i.2 j)=
    operatorSchurLift (evalAlgebraMatrix S.inversePolynomial X)
    (evalAlgebraMatrix L.schurColumnPolynomial X) ((distinguishedIndexEquiv κ).symm i.1) () i.2 j
  cases hi : (distinguishedIndexEquiv κ).symm i.1 with
  | inl u => simp [operatorSchurLift,Matrix.fromRows,Matrix.one_apply,apply_ite,hi]
  | inr u =>
    have hb (a : κ) (v w : Fin N) :
        star (evalAlgebraMatrix L.schurColumnPolynomial X a () v w)=
          evalAlgebraMatrix L.schurColumnPolynomial X a () v w := hM (Sum.inr a) (Sum.inl ()) v w
    simp only [operatorSchurLift,Matrix.fromRows,hi,Matrix.of_apply,Sum.elim_inr,Matrix.neg_apply,
      Matrix.mul_apply,Matrix.sum_apply,star_neg,star_sum,star_mul,hQ,hb]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro t _
    ring

 theorem schurBackground_real : ∀i j,star (S.schurBackground X i j)=S.schurBackground X i j := by
  have hQ := S.inversePolynomial_eval_real hK0 hK X hXreal
  intro i j
  rw [S.schurBackground_eq_comp]
  change star (operatorSchurBackground (m:=Unit) (evalAlgebraMatrix S.inversePolynomial X)
    ((distinguishedIndexEquiv κ).symm i.1) ((distinguishedIndexEquiv κ).symm j.1) i.2 j.2)=
    operatorSchurBackground (m:=Unit) (evalAlgebraMatrix S.inversePolynomial X)
    ((distinguishedIndexEquiv κ).symm i.1) ((distinguishedIndexEquiv κ).symm j.1) i.2 j.2
  cases hi : (distinguishedIndexEquiv κ).symm i.1 <;>
    cases hj : (distinguishedIndexEquiv κ).symm j.1 <;>
    simp [operatorSchurBackground,Matrix.fromBlocks,hi,hj,hQ]

/-- The real basis uses precisely the original Hermitian eigenvalues,
including multiplicities, and its Schur lift is genuinely entrywise real. -/
 theorem real_spectral_basis (hp : SelfAdjointPolynomial p) (hreal : RealCoefficients p)
    (hX : ∀r,(X r).conjTranspose=X r) :
    ∃U : Matrix (Fin N) (Fin N) ℂ,U.conjTranspose*U=1 ∧ U*U.conjTranspose=1 ∧
      (∀i j,star (U i j)=U i j) ∧
      evalMatrix p X=U*Matrix.diagonal (fun i=>((show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues i:ℂ))*U.conjTranspose ∧
      (∀i j,star ((S.schurLift X*U) i j)=(S.schurLift X*U) i j) := by
  obtain ⟨U,hU,hUU,hUr,hHU⟩ := exists_real_eigenbasis_same_eigenvalues (evalMatrix p X)
    (show (evalMatrix p X).IsHermitian from hp N X hX) (hreal.evalMatrix_real X hXreal)
  exact ⟨U,hU,hUU,hUr,hHU,matrix_mul_entrywise_real _ _ (S.schurLift_real hK0 hK X hXreal) hUr⟩

end Pencil.PolynomialSchurRealization
end PolynomialWigner
