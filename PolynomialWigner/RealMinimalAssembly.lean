import PolynomialWigner.RealMinimalPencil
import PolynomialWigner.MinimalDeterministicAssembly
import PolynomialWigner.SpectralBasisOverlap

/-! The real minimal coordinate construction, physical Dyson branch, and
real spectral basis are assembled on the same canonical minimal pencil. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace PolynomialWigner
variable {k : ℕ}

/-- The real symmetry class enjoys all proved deterministic conclusions on
the very same minimal real symmetric pencil. -/
theorem exists_minimal_real_deterministic_assembly (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hreal : RealCoefficients p) (hnc : Nonconstant p) :
    ∃d,∃L : Pencil k d,∃D : DysonData L,Nonempty (MinimalDeterministicData p hp L D) ∧
      (∀i j,star (L.K₀ i j)=L.K₀ i j) ∧ (∀r i j,star (L.K r i j)=L.K r i j) ∧
      (∀r,(L.K r).transpose=L.K r) := by
  obtain ⟨b₀,hN,hb,hr,ho,hs⟩ := polynomial_reciprocal_descriptor_symmetric p hp hnc
  obtain ⟨B,hB,hC,hK⟩ := exists_real_polynomialMinimalPencil_basis p hp hreal b₀ hN hb hr hs
  let L := polynomialMinimalPencil p hp b₀ hb hr hs B
  exact ⟨_,L,(minimalFockSchurRealization p hp b₀ hN hb hr ho hs B).dysonData,
    minimalFockSchurRealization_deterministicData p hp hnc b₀ hN hb hr ho hs B,
    hC,hK,L.transpose_eq_self_of_real hK⟩

/-- The general noncomposite case in the real symmetry class: real pencil
coefficients, minimality, physical Dyson data and all mixed bulk regularity
are obtained on the same pencil, with no external Bertini input. -/
theorem exists_minimal_real_deterministic_assembly_noncomposite (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hreal : RealCoefficients p) (hnc : Nonconstant p)
    (hncmp : Noncomposite p) :
    ∃d,∃L : Pencil k d,∃D : DysonData L,∃A : MinimalDeterministicData p hp L D,
      (∀i j,star (L.K₀ i j)=L.K₀ i j) ∧ (∀r i j,star (L.K r i j)=L.K r i j) ∧
      (∀r,(L.K r).transpose=L.K r) ∧ ∃T : Set ℝ,T.Finite ∧ A.exceptional⊆T ∧
      (∀E∉T,NormalizedIrreducible L E) ∧ ∀E∉T,0<fockSpectralDensity p hp E →
        (physicalBoundaryData D E).P.PosDef ∧ RegularAt D E (physicalBoundaryData D E) := by
  obtain ⟨d,L,D,⟨A⟩,hC,hK,hKt⟩ := exists_minimal_real_deterministic_assembly p hp hreal hnc
  exact ⟨d,L,D,A,hC,hK,hKt,A.noncomposite_regularAt_outside_finite_set hncmp⟩

/-- Real lifted eigenvectors can use exactly the eigenvalues of the original
Hermitian spectral realization, including all repeated eigenvalues. -/
theorem polynomialMinimal_real_spectral_basis {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hreal : RealCoefficients p)
    (b₀ : PolynomialMinimalState p) (hN : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (hB : ∀i,∃w,B i=descriptorProjectedWord (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb w)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (hXreal : ∀r i j,star (X r i j)=X r i j) :
    ∃U : Matrix (Fin N) (Fin N) ℂ,U.conjTranspose*U=1 ∧ U*U.conjTranspose=1 ∧
      (∀i j,star (U i j)=U i j) ∧
      evalMatrix p X=U*Matrix.diagonal (fun i=>((show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues i:ℂ))*U.conjTranspose ∧
      (∀i j,star ((minimalSchurLift p b₀ hb hr B X*U) i j)=
        (minimalSchurLift p b₀ hb hr B X*U) i j) := by
  obtain ⟨U,hU,hUU,hUr,hHU⟩ := exists_real_eigenbasis_same_eigenvalues (evalMatrix p X)
    (show (evalMatrix p X).IsHermitian from hp N X hX) (hreal.evalMatrix_real X hXreal)
  exact ⟨U,hU,hUU,hUr,hHU,matrix_mul_entrywise_real _ _
    (polynomialMinimal_real_schur_data p hp hreal b₀ hN hb hr ho hs B hB X hXreal).1 hUr⟩

/-- The actual minimal resolvent has the spectral representation in any real
basis supplied above; its eigenvalue labels need no permutation. -/
theorem polynomialMinimalPencil_spectral_inverse_in_basis {N : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (a : Fin N → ℝ) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U.conjTranspose*U=1) (hUU : U*U.conjTranspose=1)
    (hHU : evalMatrix p X=U*Matrix.diagonal (fun i=>(a i:ℂ))*U.conjTranspose)
    (z : ℂ) (hz : z.im≠0) :
    ((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate z X)⁻¹=
      minimalSchurBackground p b₀ hb hr B X+
      (minimalSchurLift p b₀ hb hr B X*U)*Matrix.diagonal (fun i=>((a i:ℂ)-z)⁻¹)*
        (minimalSchurLift p b₀ hb hr B X*U).conjTranspose := by
  rw [polynomialMinimalPencil_schur_decomposition p hp b₀ hN hb hr ho hs B X hX z hz,
    resolvent_spectral_of_unitary (evalMatrix p X) a U hU hUU hHU z hz]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

end PolynomialWigner
