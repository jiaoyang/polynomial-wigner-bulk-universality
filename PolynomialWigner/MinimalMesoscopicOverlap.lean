import PolynomialWigner.MesoscopicFourSigns
import PolynomialWigner.MinimalSchurDecomposition

/-! Identification of the mesoscopic overlap observables with the actual
minimal polynomial pencil and its genuine Hermitian eigenvectors. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
set_option maxHeartbeats 1000000
variable {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
attribute [local instance] Matrix.normedAddCommGroup

/-- Orthonormality of the ordinary eigenvectors normalizes the physical
coordinate of every lifted mixed overlap. -/
theorem physicalOverlap_first_block_of_matrix
    (V : Matrix (α × Fin N) (Fin N) ℂ) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U.conjTranspose*U=1) (a₀ : α)
    (hV : ∀ p i, V (a₀,p) i=U p i) (i j : Fin N) :
    physicalOverlap V i j a₀ a₀ = if i=j then 1 else 0 := by
  rw [physicalOverlap_apply]
  simp only [hV]
  have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M j i) hU
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,mul_comm,eq_comm] using h

/-- The imaginary part of the Hermitian background is zero, so the actual
Schur resolvent has exactly the positive spectral matrix used in the bound. -/
theorem overlapPoissonMatrix_eq_hermitianImag
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (V : Matrix (α × Fin N) (Fin N) ℂ)
    (background : Matrix (α × Fin N) (α × Fin N) ℂ)
    (hbackground : background.conjTranspose=background)
    (z : ℂ) (hz : z.im≠0) :
    overlapPoissonMatrix (fun i => hH.eigenvalues i-z.re) z.im
      (V*(hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)) =
    hermitianImag (background+V*(H-z • 1)⁻¹*V.conjTranspose) := by
  have hb (R : Matrix (α × Fin N) (α × Fin N) ℂ) :
      hermitianImag (background+R)=hermitianImag R := by
    simp only [hermitianImag,Matrix.conjTranspose_add,hbackground]
    congr 1
    abel
  rw [hb,hermitianImag_conjugation,hermitian_resolvent_imaginary_spectral H hH z hz]
  simp only [overlapPoissonMatrix,Matrix.conjTranspose_mul,Matrix.star_eq_conjTranspose,
    Matrix.mul_assoc]

variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The lift attached to the canonical minimal pencil is the identity in
its distinguished physical block. -/
theorem minimalSchurLift_first_block (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    minimalSchurLift p b₀ hb hr B X (0,i) j = if i=j then 1 else 0 := by
  simp [minimalSchurLift,flattenUnitColumn,operatorSchurLift,Matrix.one_apply]

/-- Consequently every pair of actual eigenvectors has the exact required
normalization, without choosing a simple spectrum. -/
theorem minimalSchurLift_overlap_first_block (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : U.conjTranspose*U=1) (i j : Fin N) :
    physicalOverlap (minimalSchurLift p b₀ hb hr B X*U) i j 0 0 =
      if i=j then 1 else 0 := by
  apply physicalOverlap_first_block_of_matrix _ U hU 0 _ i j
  intro a b
  simp [Matrix.mul_apply,minimalSchurLift_first_block]

section ActualPencil
variable (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose=X r)

include hN ho in
/-- The spectral positivity observable is the original two-resolvent trace
of the very same canonical minimal polynomial pencil. -/
theorem polynomialMinimalPencil_overlapPositiveTrace (z : ℂ) (hz : z.im≠0)
    (T : Matrix (Fin (Fintype.card κ+1)) (Fin (Fintype.card κ+1)) ℂ) :
    overlapPositiveTrace (fun i => (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues i-z.re) z.im
      (minimalSchurLift p b₀ hb hr B X *
        ((show (evalMatrix p X).IsHermitian from hp N X hX).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)) T =
    let G := ((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate z X)⁻¹
    let T₀ := Matrix.kronecker T (1 : Matrix (Fin N) (Fin N) ℂ)
    (Matrix.trace (hermitianImag G*T₀*hermitianImag G*T₀.conjTranspose)).re/(N:ℝ) := by
  dsimp only
  rw [polynomialMinimalPencil_schur_decomposition p hp b₀ hN hb hr ho hs B X hX z hz]
  rw [← overlapPoissonMatrix_eq_hermitianImag (evalMatrix p X) (hp N X hX)
    (minimalSchurLift p b₀ hb hr B X) (minimalSchurBackground p b₀ hb hr B X)
    (minimalSchurBackground_hermitian p hp b₀ hN hb hr ho hs B X hX) z hz]
  rfl

end ActualPencil

/-- The actual mixed lifted eigenvectors of the canonical minimal pencil. -/
def minimalOverlapEigenvectors (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose=X r) :
    Matrix (Fin (Fintype.card κ+1) × Fin N) (Fin N) ℂ :=
  minimalSchurLift p b₀ hb hr B X *
    ((show (evalMatrix p X).IsHermitian from hp N X hX).eigenvectorUnitary :
      Matrix (Fin N) (Fin N) ℂ)

/-- The complete overlap maximum for the actual polynomial matrix and the
same canonical minimal pencil used in the local law. -/
def minimalMesoscopicOverlapMaximum (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose=X r)
    (E : ℝ) (P : Matrix (Fin (Fintype.card κ+1)) (Fin (Fintype.card κ+1)) ℂ) : ℝ :=
  mesoscopicOverlapMaximum
    (fun i => (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues i-E)
    ((N:ℝ)^(-(2:ℝ)/3)) (minimalOverlapEigenvectors p hp b₀ hb hr B X hX) P 0

/-- Lemma 4.1 for the actual minimal polynomial pencil. Its only stochastic
inputs are the original four signed weak two-resolvent observables of the
finite regular-coordinate family. All eigenvector labels are simultaneous. -/
theorem minimalMesoscopicOverlap_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hnil : ∀ r, polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : (N : ℕ) → Ω → Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ N ω r, (X N ω r).conjTranspose=X N ω r)
    (E : ℝ) (P : Matrix (Fin (Fintype.card κ+1)) (Fin (Fintype.card κ+1)) ℂ)
    (htrace : ∀ a b (st : Bool × Bool), StochasticallyDominated μ
      (fun N ω => ‖signedTwoTrace
        (((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
          ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (X N ω))⁻¹)
        (Matrix.kronecker (regularCoordinate P 0 a b) (1 : Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ))
      (fun _ => 1)) :
    StochasticallyDominated μ
      (fun N ω => minimalMesoscopicOverlapMaximum p hp b₀ hb hr B (X N ω) (hX N ω) E P)
      (fun N => (N:ℝ)^(-(1:ℝ)/6)) := by
  apply mesoscopicOverlapMaximum_stochasticallyDominated
  · exact Eventually.of_forall fun N ω i j => minimalSchurLift_overlap_first_block p b₀ hb hr B
      (X N ω) _ (unitary.coe_star_mul_self
        (show (evalMatrix p (X N ω)).IsHermitian from hp N (X N ω) (hX N ω)).eigenvectorUnitary) i j
  · intro a b
    have ht := positiveTrace_stochasticallyDominated
      (fun N ω => ((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
        ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (X N ω))⁻¹)
      (fun N _ => Matrix.kronecker (regularCoordinate P 0 a b) (1 : Matrix (Fin N) (Fin N) ℂ))
      (htrace a b)
    apply ht.mono _ (Eventually.of_forall fun _ => le_rfl)
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro ω
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hz : (((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I)).im≠0 := by
      simpa using ne_of_gt (Real.rpow_pos_of_pos hn (-(2:ℝ)/3))
    have heq := polynomialMinimalPencil_overlapPositiveTrace p hp b₀ hnil hb hr ho hs B
      (X N ω) (hX N ω) _ hz (regularCoordinate P 0 a b)
    simpa [minimalOverlapEigenvectors] using le_of_eq (congrArg abs heq)

end PolynomialWigner
