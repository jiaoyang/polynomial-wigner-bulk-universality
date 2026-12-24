import PolynomialWigner.MinimalSpectralContractions
import PolynomialWigner.SpectralContractionErrors
import PolynomialWigner.PhysicalOverlapRows

/-! Lemma 4.6 for the actual minimal polynomial pencil on bounded-input
sets. All background constants are fixed before the physical dimension. -/
noncomputable section
open scoped BigOperators Matrix.L2OpNorm
namespace PolynomialWigner
set_option maxHeartbeats 1600000
variable {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [NeZero N]
variable (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hNil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb₀ : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (basis : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (R : ℝ) (hR : 1≤R) (hbound : ∀r,L2ActionBound (X r) R)

include hR hbound in
 theorem minimalOverlapEigenvectors_l2_bound :
    L2ActionBound (minimalOverlapEigenvectors p hp b₀ hb₀ hr basis X hX)
      (polynomialBlockL2Constant (minimalSchurLiftPolynomial p b₀ hb₀ hr basis) R) := by
  have hL := minimalSchurLift_l2_bound p b₀ hb₀ hr basis X R hR
    (fun r=>l2OpNorm_le_of_action (X r) R (zero_le_one.trans hR) (hbound r))
  have hU := l2ActionBound_unitary
    ((show (evalMatrix p X).IsHermitian from hp N X hX).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    (unitary.coe_star_mul_self _)
  simpa only [minimalOverlapEigenvectors,mul_one] using hL.mul hU

include hNil ho hR hbound in
 theorem polynomialMinimalPencil_interaction_spectral_error (β : Beta) (σ zw zv : ℂ)
    (hzw : zw.im≠0) (hzv : zv.im≠0) :
    let P := polynomialMinimalPencil p hp b₀ hb₀ hr hs basis
    let V := minimalOverlapEigenvectors p hp b₀ hb₀ hr basis X hX
    let eigenvalue := (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues
    let a := polynomialBlockL2Constant (minimalSchurBackgroundPolynomial p b₀ hb₀ hr basis) R
    let v := polynomialBlockL2Constant (minimalSchurLiftPolynomial p b₀ hb₀ hr basis) R
    ‖P.scalarInteraction β σ (P.physicalResolvent zw X) (P.physicalResolvent zv X)-
      (2/(β.value*(N:ℂ)^3*σ))*(∑i,∑j,(((eigenvalue i:ℂ)-zw)⁻¹*(((eigenvalue j:ℂ)-zv)⁻¹)^2)*
        Matrix.trace (varianceMap P.K (physicalOverlap V i j)*physicalOverlap V j i))‖≤
      ‖(2:ℂ)/(β.value*(N:ℂ)^3*σ)‖*
        ((∑r,internalTraceBound (P.K r) a*‖P.K r‖*v^2)*(∑i,‖((eigenvalue i:ℂ)-zv)⁻¹‖^2)) := by
  dsimp only
  rw [Pencil.physicalResolvent,Pencil.physicalResolvent,
    polynomialMinimalPencil_spectral_inverse p hp b₀ hNil hb₀ hr ho hs basis X hX zw hzw,
    polynomialMinimalPencil_spectral_inverse p hp b₀ hNil hb₀ hr ho hs basis X hX zv hzv]
  apply Pencil.scalarInteraction_spectral_error
  · exact minimalSchurBackground_mul_distinguished p b₀ hb₀ hr basis X
  · exact distinguished_mul_minimalSchurBackground p b₀ hb₀ hr basis X
  · exact minimalOverlapEigenvectors_distinguished_gram p hp b₀ hb₀ hr basis X hX
  · exact polynomialBlockL2Constant_nonneg _ _
  · exact polynomialBlockL2Constant_nonneg _ _
  · intro r; exact norm_nonneg _
  · exact minimalSchurBackground_l2_bound p b₀ hb₀ hr basis X R hR
      (fun r=>l2OpNorm_le_of_action (X r) R (zero_le_one.trans hR) (hbound r))
  · intro r; exact l2ActionBound_opNorm _
  · exact minimalOverlapEigenvectors_l2_bound p hp b₀ hb₀ hr basis X hX R hR hbound

include hNil ho hR hbound in
/-- The real channel retains the necessary real-form hypotheses explicitly;
Hermitian matrices alone do not imply physical transpose symmetry. -/
 theorem polynomialMinimalPencil_transpose_spectral_error (z : ℂ) (hz : z.im≠0)
    (hKreal : ∀r,((polynomialMinimalPencil p hp b₀ hb₀ hr hs basis).K r).transpose=
      (polynomialMinimalPencil p hp b₀ hb₀ hr hs basis).K r)
    (hVreal : ∀a i,star (minimalOverlapEigenvectors p hp b₀ hb₀ hr basis X hX a i)=
      minimalOverlapEigenvectors p hp b₀ hb₀ hr basis X hX a i) :
    let P := polynomialMinimalPencil p hp b₀ hb₀ hr hs basis
    let V := minimalOverlapEigenvectors p hp b₀ hb₀ hr basis X hX
    let eigenvalue := (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues
    let a := polynomialBlockL2Constant (minimalSchurBackgroundPolynomial p b₀ hb₀ hr basis) R
    let v := polynomialBlockL2Constant (minimalSchurLiftPolynomial p b₀ hb₀ hr basis) R
    let γ := partialTransposeBound (Fin (Fintype.card κ+1)) a
    ‖P.scalarTransposeContraction (P.physicalResolvent z X)-
      (N:ℂ)⁻¹^2*(∑i,∑j,(((eigenvalue i:ℂ)-z)⁻¹*((eigenvalue j:ℂ)-z)⁻¹)*
        Matrix.trace (varianceMap P.K (physicalOverlap V i j)*physicalOverlap V i j))‖≤
      (N:ℝ)⁻¹^2*(((Fintype.card κ+1:ℕ):ℝ)*γ*a*(∑r,‖P.K r‖^2)*(N:ℝ)+
        2*γ*v^2*(∑r,‖P.K r‖^2)*(∑i,‖((eigenvalue i:ℂ)-z)⁻¹‖)) := by
  dsimp only
  rw [Pencil.physicalResolvent,
    polynomialMinimalPencil_spectral_inverse p hp b₀ hNil hb₀ hr ho hs basis X hX z hz]
  apply Pencil.scalarTransposeContraction_spectral_error
  · exact hKreal
  · exact hVreal
  · exact polynomialBlockL2Constant_nonneg _ _
  · exact polynomialBlockL2Constant_nonneg _ _
  · intro r; exact norm_nonneg _
  · exact minimalSchurBackground_l2_bound p b₀ hb₀ hr basis X R hR
      (fun r=>l2OpNorm_le_of_action (X r) R (zero_le_one.trans hR) (hbound r))
  · intro r; exact l2ActionBound_opNorm _
  · exact minimalOverlapEigenvectors_l2_bound p hp b₀ hb₀ hr basis X hX R hR hbound

end PolynomialWigner
