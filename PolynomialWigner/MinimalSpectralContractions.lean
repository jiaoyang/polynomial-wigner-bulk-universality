import PolynomialWigner.SpectralInteractionContractions
import PolynomialWigner.MinimalMesoscopicOverlap

/-! The projected spectral square for the actual minimal polynomial pencil. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1500000
variable {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

 theorem minimalSchurBackground_first_row (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (a : Fin (Fintype.card κ+1)) :
    minimalSchurBackground p b₀ hb hr B X (0,i) (a,j)=0 := by
  simp [minimalSchurBackground,operatorSchurBackground,Matrix.comp_apply]
  cases h : (distinguishedIndexEquiv κ).symm a <;> simp [h]

 theorem minimalSchurBackground_first_column (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (a : Fin (Fintype.card κ+1)) :
    minimalSchurBackground p b₀ hb hr B X (a,i) (0,j)=0 := by
  simp [minimalSchurBackground,operatorSchurBackground,Matrix.comp_apply]
  cases h : (distinguishedIndexEquiv κ).symm a <;> simp [h]

 theorem minimalSchurBackground_mul_distinguished (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    minimalSchurBackground p b₀ hb hr B X*fullPhysicalLift (distinguished (Fintype.card κ))=0 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,fullPhysicalLift_apply,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,distinguished]
  by_cases hb : b=0 <;> simp [hb,minimalSchurBackground_first_column]

 theorem distinguished_mul_minimalSchurBackground (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    fullPhysicalLift (distinguished (Fintype.card κ))*minimalSchurBackground p b₀ hb hr B X=0 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,fullPhysicalLift_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,distinguished]
  by_cases ha : a=0 <;> simp [ha,minimalSchurBackground_first_row]

 theorem minimalSchurLift_distinguished_gram (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    (minimalSchurLift p b₀ hb hr B X).conjTranspose*fullPhysicalLift (distinguished (Fintype.card κ))*
      minimalSchurLift p b₀ hb hr B X=(1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,fullPhysicalLift_apply,
    Finset.sum_mul,mul_ite,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,
    Finset.mem_univ,if_true,distinguished]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp [minimalSchurLift_first_block,Matrix.one_apply,eq_comm]

section Actual
variable (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)

/-- The actual lifted Hermitian eigenvectors satisfy the distinguished Gram
normalization in the same basis used by all overlap observables. -/
 theorem minimalOverlapEigenvectors_distinguished_gram :
    (minimalOverlapEigenvectors p hp b₀ hb hr B X hX).conjTranspose*
      fullPhysicalLift (distinguished (Fintype.card κ))*minimalOverlapEigenvectors p hp b₀ hb hr B X hX=
        (1 : Matrix (Fin N) (Fin N) ℂ) := by
  let U : Matrix (Fin N) (Fin N) ℂ := (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvectorUnitary
  have hU : U.conjTranspose*U=1 := unitary.coe_star_mul_self (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvectorUnitary
  change (minimalSchurLift p b₀ hb hr B X*U).conjTranspose*_*(_*U)=_
  rw [Matrix.conjTranspose_mul]
  have he : U.conjTranspose*(minimalSchurLift p b₀ hb hr B X).conjTranspose*
      fullPhysicalLift (distinguished (Fintype.card κ))*(minimalSchurLift p b₀ hb hr B X*U)=
      U.conjTranspose*((minimalSchurLift p b₀ hb hr B X).conjTranspose*
        fullPhysicalLift (distinguished (Fintype.card κ))*minimalSchurLift p b₀ hb hr B X)*U := by
    simp only [Matrix.mul_assoc]
  rw [he,minimalSchurLift_distinguished_gram,Matrix.mul_one,hU]

include hN ho in
/-- Equation (4.37)'s first identity for the actual minimal pencil, with the
actual polynomial eigenvalues and actual overlap eigenvectors. -/
 theorem polynomialMinimalPencil_spectral_inverse (z : ℂ) (hz : z.im≠0) :
    ((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate z X)⁻¹=
      minimalSchurBackground p b₀ hb hr B X+
      minimalOverlapEigenvectors p hp b₀ hb hr B X hX*
        Matrix.diagonal (fun i=>(((show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues i : ℂ)-z)⁻¹)*
        (minimalOverlapEigenvectors p hp b₀ hb hr B X hX).conjTranspose := by
  rw [polynomialMinimalPencil_schur_decomposition p hp b₀ hN hb hr ho hs B X hX z hz,
    hermitian_resolvent_spectral (evalMatrix p X) (hp N X hX) z hz]
  simp only [minimalOverlapEigenvectors,Matrix.conjTranspose_mul,Matrix.star_eq_conjTranspose,
    Matrix.mul_assoc]

include hN ho in
/-- Equation (4.37)'s second identity has no background contribution. -/
 theorem polynomialMinimalPencil_spectral_projected_square (z : ℂ) (hz : z.im≠0) :
    let G := ((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate z X)⁻¹
    G*fullPhysicalLift (distinguished (Fintype.card κ))*G=
      minimalOverlapEigenvectors p hp b₀ hb hr B X hX*
        Matrix.diagonal (fun i=>((((show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues i : ℂ)-z)⁻¹)^2)*
        (minimalOverlapEigenvectors p hp b₀ hb hr B X hX).conjTranspose := by
  dsimp only
  rw [polynomialMinimalPencil_spectral_inverse p hp b₀ hN hb hr ho hs B X hX z hz]
  exact schur_projected_square _ _ _ _
    (minimalSchurBackground_mul_distinguished p b₀ hb hr B X)
    (distinguished_mul_minimalSchurBackground p b₀ hb hr B X)
    (minimalOverlapEigenvectors_distinguished_gram p hp b₀ hb hr B X hX)

end Actual
end PolynomialWigner
