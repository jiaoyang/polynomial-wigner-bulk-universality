import PolynomialWigner.PolynomialSchurFiniteFamily
import PolynomialWigner.MinimalMesoscopicOverlap
import PolynomialWigner.SpectralInteractionContractions

/-! Exact spectral and overlap identities for an arbitrary literal polynomial
Schur realization. All spectral labels are the original Hermitian polynomial
matrix labels; no minimality or simplicity of the spectrum is required. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
namespace Pencil.PolynomialSchurRealization
variable {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {L : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
variable (S : L.PolynomialSchurRealization p)
set_option maxHeartbeats 1500000
attribute [local instance] Matrix.normedAddCommGroup

 theorem schurBackground_first_row (X : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (a : Fin (Fintype.card κ+1)) : S.schurBackground X (0,i) (a,j)=0 := by
  rw [S.schurBackground_eq_comp]
  simp [operatorSchurBackground,Matrix.comp_apply]
  cases h : (distinguishedIndexEquiv κ).symm a <;> simp [h]

 theorem schurBackground_first_column (X : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (a : Fin (Fintype.card κ+1)) : S.schurBackground X (a,i) (0,j)=0 := by
  rw [S.schurBackground_eq_comp]
  simp [operatorSchurBackground,Matrix.comp_apply]
  cases h : (distinguishedIndexEquiv κ).symm a <;> simp [h]

 theorem schurBackground_mul_distinguished (X : Fin k→Matrix (Fin N) (Fin N) ℂ) :
    S.schurBackground X*fullPhysicalLift (distinguished (Fintype.card κ))=0 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,fullPhysicalLift_apply,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,distinguished]
  by_cases hb : b=0 <;> simp [hb,S.schurBackground_first_column]

 theorem distinguished_mul_schurBackground (X : Fin k→Matrix (Fin N) (Fin N) ℂ) :
    fullPhysicalLift (distinguished (Fintype.card κ))*S.schurBackground X=0 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,fullPhysicalLift_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,distinguished]
  by_cases ha : a=0 <;> simp [ha,S.schurBackground_first_row]

 theorem schurLift_distinguished_gram (X : Fin k→Matrix (Fin N) (Fin N) ℂ) :
    (S.schurLift X).conjTranspose*fullPhysicalLift (distinguished (Fintype.card κ))*S.schurLift X=
      (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,fullPhysicalLift_apply,
    Finset.sum_mul,mul_ite,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,
    Finset.mem_univ,if_true,distinguished]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  simp [S.schurLift_first_block,Matrix.one_apply,eq_comm]

 theorem schurLift_overlap_first_block (X : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : U.conjTranspose*U=1) (i j : Fin N) :
    physicalOverlap (S.schurLift X*U) i j 0 0=if i=j then 1 else 0 := by
  apply physicalOverlap_first_block_of_matrix _ U hU 0 _ i j
  intro a b
  simp [Matrix.mul_apply,S.schurLift_first_block]

/-- The genuine lifted canonical eigenvectors. -/
def overlapEigenvectors (hp : SelfAdjointPolynomial p)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r) :
    Matrix (Fin (Fintype.card κ+1)×Fin N) (Fin N) ℂ :=
  S.schurLift X*((show (evalMatrix p X).IsHermitian from hp N X hX).eigenvectorUnitary :
    Matrix (Fin N) (Fin N) ℂ)

 theorem overlapEigenvectors_distinguished_gram (hp : SelfAdjointPolynomial p)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r) :
    (S.overlapEigenvectors hp X hX).conjTranspose*fullPhysicalLift (distinguished (Fintype.card κ))*
      S.overlapEigenvectors hp X hX=(1 : Matrix (Fin N) (Fin N) ℂ) := by
  let U : Matrix (Fin N) (Fin N) ℂ := (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvectorUnitary
  have hU : U.conjTranspose*U=1 := unitary.coe_star_mul_self
    (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvectorUnitary
  change (S.schurLift X*U).conjTranspose*_*(_*U)=_
  rw [Matrix.conjTranspose_mul]
  have he : U.conjTranspose*(S.schurLift X).conjTranspose*
      fullPhysicalLift (distinguished (Fintype.card κ))*(S.schurLift X*U)=
      U.conjTranspose*((S.schurLift X).conjTranspose*
        fullPhysicalLift (distinguished (Fintype.card κ))*S.schurLift X)*U := by
    simp only [Matrix.mul_assoc]
  rw [he,S.schurLift_distinguished_gram,Matrix.mul_one,hU]

 theorem spectral_inverse (hp : SelfAdjointPolynomial p)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (z : ℂ) (hz : z.im≠0) :
    (L.evaluate z X)⁻¹=S.schurBackground X+
      S.overlapEigenvectors hp X hX*
        Matrix.diagonal (fun i=>(((show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues i : ℂ)-z)⁻¹)*
        (S.overlapEigenvectors hp X hX).conjTranspose := by
  rw [S.schur_decomposition hp X hX z hz,
    hermitian_resolvent_spectral (evalMatrix p X) (hp N X hX) z hz]
  simp only [overlapEigenvectors,Matrix.conjTranspose_mul,Matrix.star_eq_conjTranspose,Matrix.mul_assoc]

 theorem spectral_projected_square (hp : SelfAdjointPolynomial p)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (z : ℂ) (hz : z.im≠0) :
    let G := (L.evaluate z X)⁻¹
    G*fullPhysicalLift (distinguished (Fintype.card κ))*G=
      S.overlapEigenvectors hp X hX*
        Matrix.diagonal (fun i=>((((show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues i : ℂ)-z)⁻¹)^2)*
        (S.overlapEigenvectors hp X hX).conjTranspose := by
  dsimp only
  rw [S.spectral_inverse hp X hX z hz]
  exact schur_projected_square _ _ _ _ (S.schurBackground_mul_distinguished X)
    (S.distinguished_mul_schurBackground X) (S.overlapEigenvectors_distinguished_gram hp X hX)

 theorem overlapPositiveTrace (hp : SelfAdjointPolynomial p)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (z : ℂ) (hz : z.im≠0) (T : InternalMatrix (Fintype.card κ)) :
    PolynomialWigner.overlapPositiveTrace
      (fun i=>(show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues i-z.re) z.im
      (S.overlapEigenvectors hp X hX) T=
    let G := (L.evaluate z X)⁻¹
    let T₀ := Matrix.kronecker T (1 : Matrix (Fin N) (Fin N) ℂ)
    (Matrix.trace (hermitianImag G*T₀*hermitianImag G*T₀.conjTranspose)).re/(N:ℝ) := by
  dsimp only
  rw [S.schur_decomposition hp X hX z hz]
  rw [←overlapPoissonMatrix_eq_hermitianImag (evalMatrix p X) (hp N X hX)
    (S.schurLift X) (S.schurBackground X) (S.schurBackground_hermitian X hX) z hz]
  rfl

 theorem physicalMean_spectral (hp : SelfAdjointPolynomial p)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (z : ℂ) (hz : z.im≠0) :
    physicalBlockMeanLinearMap (N:ℂ)⁻¹ ((L.evaluate z X)⁻¹)=
      matrixSpectralTransform (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues
        (physicalSpectralWeight (S.overlapEigenvectors hp X hX))
        (physicalBlockMeanLinearMap (N:ℂ)⁻¹ (S.schurBackground X)) z := by
  rw [S.schur_decomposition hp X hX z hz]
  exact physicalBlockMean_lifted_resolvent _ _ _ (hp N X hX) z hz

/-- The simultaneous all-label mesoscopic overlap error. -/
def overlapMaximum (hp : SelfAdjointPolynomial p)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (E : ℝ) (P : InternalMatrix (Fintype.card κ)) : ℝ :=
  mesoscopicOverlapMaximum
    (fun i=>(show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues i-E)
    ((N:ℝ)^(-(2:ℝ)/3)) (S.overlapEigenvectors hp X hX) P 0

 theorem overlapMaximum_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hp : SelfAdjointPolynomial p)
    (X : (N : ℕ)→Ω→Fin k→Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀N ω r,(X N ω r).conjTranspose=X N ω r)
    (E : ℝ) (P : InternalMatrix (Fintype.card κ))
    (htrace : ∀a b (st : Bool×Bool),StochasticallyDominated μ
      (fun N ω=>‖signedTwoTrace
        ((L.evaluate ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (X N ω))⁻¹)
        (Matrix.kronecker (regularCoordinate P 0 a b) (1 : Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ))
      (fun _=>1)) :
    StochasticallyDominated μ (fun N ω=>S.overlapMaximum hp (X N ω) (hX N ω) E P)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  apply mesoscopicOverlapMaximum_stochasticallyDominated
  · exact Eventually.of_forall fun N ω i j=>S.schurLift_overlap_first_block
      (X N ω) _ (unitary.coe_star_mul_self
        (show (evalMatrix p (X N ω)).IsHermitian from hp N (X N ω) (hX N ω)).eigenvectorUnitary) i j
  · intro a b
    have ht := positiveTrace_stochasticallyDominated
      (fun N ω=>(L.evaluate ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (X N ω))⁻¹)
      (fun N _=>Matrix.kronecker (regularCoordinate P 0 a b) (1 : Matrix (Fin N) (Fin N) ℂ))
      (htrace a b)
    apply ht.mono _ (Eventually.of_forall fun _=>le_rfl)
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro ω
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hz : (((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I)).im≠0 := by
      simpa using ne_of_gt (Real.rpow_pos_of_pos hn (-(2:ℝ)/3))
    have heq := S.overlapPositiveTrace hp (X N ω) (hX N ω) _ hz (regularCoordinate P 0 a b)
    simpa [overlapEigenvectors] using le_of_eq (congrArg abs heq)

end Pencil.PolynomialSchurRealization
end PolynomialWigner
