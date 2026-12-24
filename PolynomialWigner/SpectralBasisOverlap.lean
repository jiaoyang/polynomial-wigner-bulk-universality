import PolynomialWigner.SpectralReindexing
import PolynomialWigner.MinimalMesoscopicOverlap

/-! The lifted-overlap bound in any unitary spectral basis. In particular
the real eigenbasis can use exactly the original measurable eigenvalues. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
variable {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
attribute [local instance] Matrix.normedAddCommGroup

theorem resolvent_imaginary_spectral_of_unitary (H : Matrix (Fin N) (Fin N) ℂ)
    (a : Fin N → ℝ) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U.conjTranspose*U=1) (hUU : U*U.conjTranspose=1)
    (hH : H=U*Matrix.diagonal (fun i => (a i:ℂ))*U.conjTranspose)
    (z : ℂ) (hz : z.im≠0) :
    hermitianImag (H-z • 1)⁻¹=U*
      Matrix.diagonal (fun i => ((z.im/((a i-z.re)^2+z.im^2):ℝ):ℂ))*U.conjTranspose := by
  rw [resolvent_spectral_of_unitary H a U hU hUU hH z hz,
    hermitianImag_conjugation,hermitianImag_diagonal]
  congr 2
  ext i
  congr 1
  simp [Complex.inv_im,Complex.normSq_apply,pow_two]

theorem overlapPoissonMatrix_eq_of_unitary (H : Matrix (Fin N) (Fin N) ℂ)
    (a : Fin N → ℝ) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U.conjTranspose*U=1) (hUU : U*U.conjTranspose=1)
    (hH : H=U*Matrix.diagonal (fun i => (a i:ℂ))*U.conjTranspose)
    (V : Matrix (α × Fin N) (Fin N) ℂ)
    (D : Matrix (α × Fin N) (α × Fin N) ℂ) (hD : D.conjTranspose=D)
    (z : ℂ) (hz : z.im≠0) :
    overlapPoissonMatrix (fun i => a i-z.re) z.im (V*U)=
      hermitianImag (D+V*(H-z • 1)⁻¹*V.conjTranspose) := by
  have hb (R : Matrix (α × Fin N) (α × Fin N) ℂ) : hermitianImag (D+R)=hermitianImag R := by
    simp only [hermitianImag,Matrix.conjTranspose_add,hD]
    congr 1
    abel
  rw [hb,hermitianImag_conjugation,resolvent_imaginary_spectral_of_unitary H a U hU hUU hH z hz]
  simp only [overlapPoissonMatrix,Matrix.conjTranspose_mul,Matrix.mul_assoc]

variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem polynomialMinimalPencil_overlapPositiveTrace_in_basis
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r,(X r).conjTranspose=X r)
    (a : Fin N → ℝ) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U.conjTranspose*U=1) (hUU : U*U.conjTranspose=1)
    (hH : evalMatrix p X=U*Matrix.diagonal (fun i => (a i:ℂ))*U.conjTranspose)
    (z : ℂ) (hz : z.im≠0) (T : InternalMatrix (Fintype.card κ)) :
    overlapPositiveTrace (fun i => a i-z.re) z.im (minimalSchurLift p b₀ hb hr B X*U) T=
      let G := ((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate z X)⁻¹
      let T₀ := Matrix.kronecker T (1:Matrix (Fin N) (Fin N) ℂ)
      (Matrix.trace (hermitianImag G*T₀*hermitianImag G*T₀.conjTranspose)).re/(N:ℝ) := by
  dsimp only
  rw [polynomialMinimalPencil_schur_decomposition p hp b₀ hN hb hr ho hs B X hX z hz]
  rw [←overlapPoissonMatrix_eq_of_unitary (evalMatrix p X) a U hU hUU hH
    (minimalSchurLift p b₀ hb hr B X) (minimalSchurBackground p b₀ hb hr B X)
    (minimalSchurBackground_hermitian p hp b₀ hN hb hr ho hs B X hX) z hz]
  rfl

theorem minimalMesoscopicOverlap_stochasticallyDominated_in_basis
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hnil : ∀ r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : (N : ℕ) → Ω → Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ N ω r,(X N ω r).conjTranspose=X N ω r)
    (a : (N : ℕ) → Ω → Fin N → ℝ)
    (U : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ N ω,(U N ω).conjTranspose*U N ω=1)
    (hUU : ∀ N ω,U N ω*(U N ω).conjTranspose=1)
    (hH : ∀ N ω,evalMatrix p (X N ω)=
      U N ω*Matrix.diagonal (fun i => (a N ω i:ℂ))*(U N ω).conjTranspose)
    (E : ℝ) (P : InternalMatrix (Fintype.card κ))
    (htrace : ∀ a b (st : Bool × Bool),StochasticallyDominated μ
      (fun N ω => ‖signedTwoTrace
        (((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
          ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (X N ω))⁻¹)
        (Matrix.kronecker (regularCoordinate P 0 a b) (1:Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ))
      (fun _ => 1)) :
    StochasticallyDominated μ (fun N ω =>
      mesoscopicOverlapMaximum (fun i => a N ω i-E) ((N:ℝ)^(-(2:ℝ)/3))
        (minimalSchurLift p b₀ hb hr B (X N ω)*U N ω) P 0)
      (fun N => (N:ℝ)^(-(1:ℝ)/6)) := by
  apply mesoscopicOverlapMaximum_stochasticallyDominated
  · exact Eventually.of_forall fun N ω i j =>
      minimalSchurLift_overlap_first_block p b₀ hb hr B (X N ω) (U N ω) (hU N ω) i j
  · intro i j
    have ht := positiveTrace_stochasticallyDominated
      (fun N ω => ((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
        ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (X N ω))⁻¹)
      (fun N _ => Matrix.kronecker (regularCoordinate P 0 i j) (1:Matrix (Fin N) (Fin N) ℂ))
      (htrace i j)
    apply ht.mono _ (Eventually.of_forall fun _ => le_rfl)
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro ω
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hz : (((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I)).im≠0 := by
      simpa using ne_of_gt (Real.rpow_pos_of_pos hn (-(2:ℝ)/3))
    have he := polynomialMinimalPencil_overlapPositiveTrace_in_basis p hp b₀ hnil hb hr ho hs B
      (X N ω) (hX N ω) (a N ω) (U N ω) (hU N ω) (hUU N ω) (hH N ω)
      _ hz (regularCoordinate P 0 i j)
    simpa using le_of_eq (congrArg abs he)

end PolynomialWigner
