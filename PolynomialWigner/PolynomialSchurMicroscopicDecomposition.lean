import PolynomialWigner.PolynomialSchurSpectral
import PolynomialWigner.MinimalMicroscopicDecomposition
import PolynomialWigner.MicroscopicReference
import PolynomialWigner.MicroscopicStochasticDecomposition
import PolynomialWigner.MicroscopicReciprocalCounts
import PolynomialWigner.MicroscopicParameterGeometry

/-! The actual physical matrix spectral remainder for any literal polynomial
Schur linearization. All weights and particle labels come from its evaluated
polynomial and normalized Schur lift. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1200000
namespace Pencil.PolynomialSchurRealization
variable {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {L : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
variable (S : L.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)

theorem schurBackground_mean_first_entry
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    physicalBlockMeanLinearMap (N:ℂ)⁻¹ (S.schurBackground X) 0 0=0 := by
  simp [physicalBlockMeanLinearMap_apply,physicalBlockMean,Matrix.trace,Matrix.sum_apply,
    Matrix.smul_apply,physicalBlocks_apply,S.schurBackground_first_block]

theorem overlapEigenvectors_weight_first_entry
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r) (i : Fin N) :
    physicalSpectralWeight (S.overlapEigenvectors hp X hX) i 0 0=1 := by
  rw [physicalSpectralWeight_eq_overlap]
  have hh := S.schurLift_overlap_first_block X
    ((show (evalMatrix p X).IsHermitian from hp N X hX).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    (unitary.coe_star_mul_self _) i i
  simpa only [physicalOverlap,overlapEigenvectors,if_pos rfl] using hh

include S in
/-- The actual minimal-pencil physical mean has the exact spectral transform
whose weights are the actual diagonal lifted overlaps. -/
theorem mean_spectral
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose=X r)
    (z : ℂ) (hz : z.im≠0) :
    physicalBlockMeanLinearMap (N:ℂ)⁻¹ (((L).evaluate z X)⁻¹) =
      matrixSpectralTransform
        (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues
        (physicalSpectralWeight (S.overlapEigenvectors hp X hX))
        (physicalBlockMeanLinearMap (N:ℂ)⁻¹ (S.schurBackground X)) z := by
  rw [S.schur_decomposition hp X hX z hz]
  exact physicalBlockMean_lifted_resolvent _ _ (evalMatrix p X) (hp N X hX) z hz

include S in
/-- Reference-point remainder from the original averaged local law for the
actual inverse of this minimal pencil. -/
theorem reference_remainder
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (D : DysonData (L))
    (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hR : RegularAt D E b) (hHol : UpperHolomorphic D)
    (X : (N : ℕ) → Ω → Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ N ω r, (X N ω r).conjTranspose=X N ω r)
    (hlocal : StochasticallyDominated μ
      (fun N ω => ‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        (((L).evaluate
          ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I) (X N ω))⁻¹)-
        D.M ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)‖)
      (fun N => (N:ℝ)^(-(1:ℝ)/6))) :
    StochasticallyDominated μ
      (fun N ω => ‖matrixSpectralRemainder
        (show (evalMatrix p (X N ω)).IsHermitian from hp N (X N ω) (hX N ω)).eigenvalues
        (physicalSpectralWeight (S.overlapEigenvectors hp (X N ω) (hX N ω)))
        (physicalBlockMeanLinearMap (N:ℂ)⁻¹ (S.schurBackground (X N ω)))
        b.U b.P (b.P 0 0) (b.U 0 0)
        ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)‖)
      (fun N => (N:ℝ)^(-(1:ℝ)/6)) := by
  apply matrixSpectralRemainder_reference_stochasticallyDominated D E b hR hHol
  · exact Eventually.of_forall fun N ω => S.schurBackground_mean_first_entry (X N ω)
  · exact Eventually.of_forall fun N ω i => S.overlapEigenvectors_weight_first_entry hp (X N ω) (hX N ω) i
  · apply hlocal.mono _ (Eventually.of_forall fun _ => le_rfl)
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro ω
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    rw [S.mean_spectral hp (X N ω) (hX N ω) _
      (by simpa using ne_of_gt (Real.rpow_pos_of_pos hn (-(5:ℝ)/6)))]

include S in
/-- Equation (4.11), including its actual finite microscopic Stieltjes
normalization, is exactly the spectral remainder already estimated. -/
theorem microscopic_centered_mean
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose=X r)
    (E : ℝ) (b : BoundaryData (Fintype.card κ)) (w : ℂ) (hN : N≠0) (hw : w.im≠0) :
    physicalBlockMeanLinearMap (N:ℂ)⁻¹
      (((L).evaluate (spectralParameter N E b.sigma w) X)⁻¹) -
        b.U - microscopicResolvent
          (rescaledParticles (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues E b.sigma)
          b.center w • b.P =
      matrixSpectralRemainder
        (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues
        (physicalSpectralWeight (S.overlapEigenvectors hp X hX))
        (physicalBlockMeanLinearMap (N:ℂ)⁻¹ (S.schurBackground X))
        b.U b.P (b.P 0 0) (b.U 0 0) (spectralParameter N E b.sigma w) := by
  have hσ : b.sigma≠0 := ne_of_gt b.sigma_pos
  have hz : (spectralParameter N E b.sigma w).im≠0 := by
    rw [spectralParameter_im]
    exact div_ne_zero hw (mul_ne_zero (by exact_mod_cast hN) hσ)
  rw [S.mean_spectral hp X hX _ hz]
  have hp0 : (b.sigma:ℂ)=b.P 0 0 :=
    (show b.P.IsHermitian from b.hermitianP).coe_re_apply_self 0
  have hu0 : ((b.U 0 0).re:ℂ)=b.U 0 0 :=
    (show b.U.IsHermitian from b.hermitianU).coe_re_apply_self 0
  simpa only [BoundaryData.center,hp0,hu0] using
    (matrixSpectralRemainder_microscopic
      (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues
      (physicalSpectralWeight (S.overlapEigenvectors hp X hX))
      (physicalBlockMeanLinearMap (N:ℂ)⁻¹ (S.schurBackground X))
      b.U b.P E b.sigma (b.U 0 0).re hN hσ w).symm

include S in
/-- Proposition 4.2 for the actual canonical minimal pencil. Every analytic
input is an original averaged, two-resolvent, count or reciprocal-sum estimate;
none assumes the microscopic matrix remainder being proved. -/
theorem microscopic_decomposition
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (D : DysonData (L))
    (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hR : RegularAt D E b) (hHol : UpperHolomorphic D)
    (X : (N : ℕ) → Ω → Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ N ω r, (X N ω r).conjTranspose=X N ω r)
    (w : ℕ → ℂ) (R : ℝ) (hRbound : 0≤R)
    (hw : ∀ᶠ N in atTop, ‖w N‖≤R ∧ (w N).im≠0)
    (Global Count : ℕ → Ω → ℝ) (G : ℕ → Set Ω)
    (hG : ∀ D : ℝ, 0<D → ∀ᶠ N in atTop, μ (G N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hGlobal : StochasticallyDominated μ Global (fun _ => 1))
    (hCount : StochasticallyDominated μ Count (fun _ => 1))
    (hglobal : ∀ᶠ N in atTop, ∀ ω∈G N, ∀ i,
      (N:ℝ)^(-(2:ℝ)/3)< |polynomialMatrixEigenvalues p hp (X N ω) (hX N ω) i-E| →
      ‖physicalSpectralWeight (S.overlapEigenvectors hp (X N ω) (hX N ω)) i-
        (b.P 0 0)⁻¹ • b.P‖≤|Global N ω|)
    (hcount : ∀ᶠ N in atTop, ∀ ω∈G N, ∀ v, (N:ℝ)^(-(2:ℝ)/3)≤v →
      particleCount (polynomialMatrixEigenvalues p hp (X N ω) (hX N ω)) (E-v) (E+v)≤
        (N:ℝ)*|Count N ω| * v)
    (hreciprocal : StochasticallyDominated μ
      (fun N ω => normalizedReciprocalSum (polynomialMatrixEigenvalues p hp (X N ω) (hX N ω))
          (spectralParameter N E b.sigma (w N)) +
        normalizedReciprocalSum (polynomialMatrixEigenvalues p hp (X N ω) (hX N ω))
          ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)) (fun _ => 1))
    (htrace : ∀ a c (st : Bool × Bool), StochasticallyDominated μ
      (fun N ω => ‖signedTwoTrace
        (((L).evaluate
          ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (X N ω))⁻¹)
        (Matrix.kronecker (regularCoordinate b.P 0 a c) (1 : Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ))
      (fun _ => 1))
    (hlocal : StochasticallyDominated μ
      (fun N ω => ‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        (((L).evaluate
          ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I) (X N ω))⁻¹)-
        D.M ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)‖)
      (fun N => (N:ℝ)^(-(1:ℝ)/6))) :
    StochasticallyDominated μ
      (fun N ω => ‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        (((L).evaluate
          (spectralParameter N E b.sigma (w N)) (X N ω))⁻¹)-b.U-
        microscopicResolvent
          (rescaledParticles (polynomialMatrixEigenvalues p hp (X N ω) (hX N ω)) E b.sigma)
          b.center (w N) • b.P‖)
      (fun N => (N:ℝ)^(-(1:ℝ)/6)) := by
  let x := fun N ω => polynomialMatrixEigenvalues p hp (X N ω) (hX N ω)
  let V := fun N ω => S.overlapEigenvectors hp (X N ω) (hX N ω)
  let bg := fun (N : ℕ) ω => physicalBlockMeanLinearMap (N:ℂ)⁻¹ (S.schurBackground (X N ω))
  let z := fun N => spectralParameter N E b.sigma (w N)
  let zref := fun (N : ℕ) => (E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I
  let Den := fun N ω => normalizedReciprocalSum (x N ω) (z N)+normalizedReciprocalSum (x N ω) (zref N)
  have hnear := S.overlapMaximum_stochasticallyDominated hp X hX E b.P htrace
  have href := S.reference_remainder hp
    D E b hR hHol X hX hlocal
  have hgeometry := microscopic_parameters_comparison_geometry E b.sigma R b.sigma_pos hRbound w
    (hw.mono fun N hN => hN.1)
  have hden : ∀ᶠ N : ℕ in atTop, ∀ ω∈G N,
      (∑ i, ‖((x N ω i:ℂ)-z N)⁻¹‖)+(∑ i, ‖((x N ω i:ℂ)-zref N)⁻¹‖)≤(N:ℝ)*|Den N ω| := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro ω hω
    have hn : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
    have hpos : 0≤Den N ω := by dsimp [Den,normalizedReciprocalSum]; positivity
    rw [abs_of_nonneg hpos]
    apply le_of_eq
    dsimp [Den,normalizedReciprocalSum]
    field_simp [hn]
  have hmain := matrixSpectralRemainder_stochasticallyDominated x V bg b.U b.P 0 (b.U 0 0)
    E z zref (R/b.sigma+1) (by have := b.sigma_pos; positivity)
    Global Count Den G hG hgeometry hglobal hcount hden hGlobal hCount hreciprocal hnear href
  apply hmain.mono _ (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [hw,eventually_ge_atTop 1] with N hwN hN
  intro ω
  simp only [polynomialMatrixEigenvalues]
  rw [S.microscopic_centered_mean hp
    (X N ω) (hX N ω) E b (w N) (by omega) hwN.2]
  exact le_rfl


end Pencil.PolynomialSchurRealization
end PolynomialWigner
