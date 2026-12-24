import PolynomialWigner.PolynomialSchurSpectral
import PolynomialWigner.SpectralBasisOverlap

/-! Arbitrary unitary spectral bases for a literal polynomial Schur realization.
This permits a real eigenbasis in the real symmetry class while retaining the
same original eigenvalue labels. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
namespace Pencil.PolynomialSchurRealization
variable {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {L : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
variable (S : L.PolynomialSchurRealization p)
attribute [local instance] Matrix.normedAddCommGroup

 theorem spectral_inverse_in_basis (hp : SelfAdjointPolynomial p)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (a : Fin N→ℝ) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U.conjTranspose*U=1) (hUU : U*U.conjTranspose=1)
    (hH : evalMatrix p X=U*Matrix.diagonal (fun i=>(a i:ℂ))*U.conjTranspose)
    (z : ℂ) (hz : z.im≠0) :
    (L.evaluate z X)⁻¹=S.schurBackground X+
      (S.schurLift X*U)*Matrix.diagonal (fun i=>((a i:ℂ)-z)⁻¹)*(S.schurLift X*U).conjTranspose := by
  rw [S.schur_decomposition hp X hX z hz,
    resolvent_spectral_of_unitary (evalMatrix p X) a U hU hUU hH z hz]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

 theorem schurLift_basis_distinguished_gram
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : U.conjTranspose*U=1) :
    (S.schurLift X*U).conjTranspose*fullPhysicalLift (distinguished (Fintype.card κ))*
      (S.schurLift X*U)=(1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [Matrix.conjTranspose_mul]
  calc
    _ = U.conjTranspose*((S.schurLift X).conjTranspose*
        fullPhysicalLift (distinguished (Fintype.card κ))*S.schurLift X)*U := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [S.schurLift_distinguished_gram,Matrix.mul_one,hU]

 theorem spectral_projected_square_in_basis (hp : SelfAdjointPolynomial p)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (a : Fin N→ℝ) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U.conjTranspose*U=1) (hUU : U*U.conjTranspose=1)
    (hH : evalMatrix p X=U*Matrix.diagonal (fun i=>(a i:ℂ))*U.conjTranspose)
    (z : ℂ) (hz : z.im≠0) :
    let G := (L.evaluate z X)⁻¹
    G*fullPhysicalLift (distinguished (Fintype.card κ))*G=
      (S.schurLift X*U)*Matrix.diagonal (fun i=>(((a i:ℂ)-z)⁻¹)^2)*(S.schurLift X*U).conjTranspose := by
  dsimp only
  rw [S.spectral_inverse_in_basis hp X hX a U hU hUU hH z hz]
  exact schur_projected_square _ _ _ _ (S.schurBackground_mul_distinguished X)
    (S.distinguished_mul_schurBackground X) (S.schurLift_basis_distinguished_gram X U hU)

 theorem overlapPositiveTrace_in_basis (hp : SelfAdjointPolynomial p)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (a : Fin N→ℝ) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U.conjTranspose*U=1) (hUU : U*U.conjTranspose=1)
    (hH : evalMatrix p X=U*Matrix.diagonal (fun i=>(a i:ℂ))*U.conjTranspose)
    (z : ℂ) (hz : z.im≠0) (T : InternalMatrix (Fintype.card κ)) :
    PolynomialWigner.overlapPositiveTrace (fun i=>a i-z.re) z.im (S.schurLift X*U) T=
      let G := (L.evaluate z X)⁻¹
      let T₀ := Matrix.kronecker T (1 : Matrix (Fin N) (Fin N) ℂ)
      (Matrix.trace (hermitianImag G*T₀*hermitianImag G*T₀.conjTranspose)).re/(N:ℝ) := by
  dsimp only
  rw [S.schur_decomposition hp X hX z hz]
  rw [←overlapPoissonMatrix_eq_of_unitary (evalMatrix p X) a U hU hUU hH
    (S.schurLift X) (S.schurBackground X) (S.schurBackground_hermitian X hX) z hz]
  rfl

 theorem overlapMaximum_stochasticallyDominated_in_basis
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hp : SelfAdjointPolynomial p)
    (X : (N : ℕ)→Ω→Fin k→Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀N ω r,(X N ω r).conjTranspose=X N ω r)
    (a : (N : ℕ)→Ω→Fin N→ℝ) (U : (N : ℕ)→Ω→Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀N ω,(U N ω).conjTranspose*U N ω=1)
    (hUU : ∀N ω,U N ω*(U N ω).conjTranspose=1)
    (hH : ∀N ω,evalMatrix p (X N ω)=
      U N ω*Matrix.diagonal (fun i=>(a N ω i:ℂ))*(U N ω).conjTranspose)
    (E : ℝ) (P : InternalMatrix (Fintype.card κ))
    (htrace : ∀a b (st : Bool×Bool),StochasticallyDominated μ
      (fun N ω=>‖signedTwoTrace
        ((L.evaluate ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (X N ω))⁻¹)
        (Matrix.kronecker (regularCoordinate P 0 a b) (1 : Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ))
      (fun _=>1)) :
    StochasticallyDominated μ (fun N ω=>mesoscopicOverlapMaximum
      (fun i=>a N ω i-E) ((N:ℝ)^(-(2:ℝ)/3)) (S.schurLift (X N ω)*U N ω) P 0)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  apply mesoscopicOverlapMaximum_stochasticallyDominated
  · exact Eventually.of_forall fun N ω i j=>S.schurLift_overlap_first_block
      (X N ω) (U N ω) (hU N ω) i j
  · intro i j
    have ht := positiveTrace_stochasticallyDominated
      (fun N ω=>(L.evaluate ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (X N ω))⁻¹)
      (fun N _=>Matrix.kronecker (regularCoordinate P 0 i j) (1 : Matrix (Fin N) (Fin N) ℂ))
      (htrace i j)
    apply ht.mono _ (Eventually.of_forall fun _=>le_rfl)
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro ω
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hz : (((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I)).im≠0 := by
      simpa using ne_of_gt (Real.rpow_pos_of_pos hn (-(2:ℝ)/3))
    have he := S.overlapPositiveTrace_in_basis hp (X N ω) (hX N ω)
      (a N ω) (U N ω) (hU N ω) (hUU N ω) (hH N ω) _ hz (regularCoordinate P 0 i j)
    simpa using le_of_eq (congrArg abs he)

end Pencil.PolynomialSchurRealization
end PolynomialWigner
