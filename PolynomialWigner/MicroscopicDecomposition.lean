import PolynomialWigner.MesoscopicCounting
import PolynomialWigner.Overlaps
import PolynomialWigner.Stochastic

/-!
# Spectral comparison for the microscopic matrix decomposition

The spectral matrix transform retains the actual overlap weights. Subtracting
the density mode at two spectral parameters cancels the background exactly.
The remaining sum is split into the mesoscopic window and its complement.
-/

noncomputable section
open scoped BigOperators Topology
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}

/-- Matrix-valued spectral transform of the diagonal lifted overlaps. -/
def matrixSpectralTransform (eigenvalues : Fin N → ℝ) (Ω : Fin N → Matrix n n ℂ)
    (Gbackground : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  Gbackground + (N : ℂ)⁻¹ • ∑ i, ((eigenvalues i : ℂ) - z)⁻¹ • Ω i

/-- The density mode subtracted from the averaged matrix resolvent. -/
def matrixSpectralRemainder (eigenvalues : Fin N → ℝ) (Ω : Fin N → Matrix n n ℂ)
    (Gbackground U P : Matrix n n ℂ) (σ u : ℂ) (z : ℂ) : Matrix n n ℂ :=
  matrixSpectralTransform eigenvalues Ω Gbackground z - U - ((physicalStieltjes eigenvalues z - u) / σ) • P

/-- Equation (4.12): both the spectral-parameter-independent background and
its center cancel exactly, leaving the centered overlap weights. -/
theorem matrixSpectralRemainder_sub (eigenvalues : Fin N → ℝ) (Ω : Fin N → Matrix n n ℂ)
    (Gbackground U P : Matrix n n ℂ) (σ u z w : ℂ) :
    matrixSpectralRemainder eigenvalues Ω Gbackground U P σ u z -
      matrixSpectralRemainder eigenvalues Ω Gbackground U P σ u w =
    (N : ℂ)⁻¹ • ∑ i, (((eigenvalues i : ℂ) - z)⁻¹ - ((eigenvalues i : ℂ) - w)⁻¹) •
      (Ω i - σ⁻¹ • P) := by
  simp only [matrixSpectralRemainder, matrixSpectralTransform, physicalStieltjes,
    div_eq_mul_inv, mul_smul, sub_smul, smul_sub, Finset.sum_smul,
    Finset.smul_sum, Finset.sum_sub_distrib]
  abel

/-- A weighted spectral difference has an inner-window term controlled by the
small overlap error and an exterior term controlled by its global bound. -/
theorem norm_weighted_spectral_difference_le
    (eigenvalues : Fin N → ℝ) (A : Fin N → Matrix n n ℂ) (E t ε B : ℝ) (z w : ℂ)
    (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hin : ∀ i, |eigenvalues i - E| ≤ t → ‖A i‖ ≤ ε)
    (hout : ∀ i, t < |eigenvalues i - E| → ‖A i‖ ≤ B) :
    ‖∑ i, (((eigenvalues i : ℂ) - z)⁻¹ - ((eigenvalues i : ℂ) - w)⁻¹) • A i‖ ≤
      ε * ((∑ i, ‖((eigenvalues i : ℂ) - z)⁻¹‖) + (∑ i, ‖((eigenvalues i : ℂ) - w)⁻¹‖)) +
      B * ∑ i, if t < |eigenvalues i - E| then
        ‖((eigenvalues i : ℂ) - z)⁻¹ - ((eigenvalues i : ℂ) - w)⁻¹‖ else 0 := by
  apply (norm_sum_le _ _).trans
  rw [← Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul]
  by_cases hi : t < |eigenvalues i - E|
  · rw [if_pos hi]
    have hb := mul_le_mul_of_nonneg_left (hout i hi)
      (norm_nonneg (((eigenvalues i : ℂ) - z)⁻¹ - ((eigenvalues i : ℂ) - w)⁻¹))
    calc
      _ ≤ B * ‖((eigenvalues i : ℂ) - z)⁻¹ - ((eigenvalues i : ℂ) - w)⁻¹‖ := by simpa [mul_comm] using hb
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hε (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  · rw [if_neg hi, mul_zero, add_zero]
    calc
      _ ≤ ‖((eigenvalues i : ℂ) - z)⁻¹ - ((eigenvalues i : ℂ) - w)⁻¹‖ * ε :=
        mul_le_mul_of_nonneg_left (hin i (le_of_not_gt hi)) (norm_nonneg _)
      _ ≤ (‖((eigenvalues i : ℂ) - z)⁻¹‖ + ‖((eigenvalues i : ℂ) - w)⁻¹‖) * ε :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) hε
      _ = _ := mul_comm _ _

/-- The comparison error is bounded by a near-window overlap term and a
far-window count term, with the inverse-square tail derived from local counts. -/
theorem matrixSpectralRemainder_difference_bound
    (eigenvalues : Fin N → ℝ) (Ω : Fin N → Matrix n n ℂ)
    (Gbackground U P : Matrix n n ℂ) (σ u z w : ℂ) (E t ε B A S : ℝ)
    (ht : 0 < t) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hz : ‖z - (E : ℂ)‖ ≤ t / 2) (hw : ‖w - (E : ℂ)‖ ≤ t / 2)
    (hin : ∀ i, |eigenvalues i - E| ≤ t → ‖Ω i - σ⁻¹ • P‖ ≤ ε)
    (hout : ∀ i, t < |eigenvalues i - E| → ‖Ω i - σ⁻¹ • P‖ ≤ B)
    (hden : (∑ i, ‖((eigenvalues i : ℂ) - z)⁻¹‖) +
      (∑ i, ‖((eigenvalues i : ℂ) - w)⁻¹‖) ≤ S)
    (hcount : ∀ v : ℝ, t ≤ v → particleCount eigenvalues (E - v) (E + v) ≤ A * v) :
    ‖matrixSpectralRemainder eigenvalues Ω Gbackground U P σ u z -
      matrixSpectralRemainder eigenvalues Ω Gbackground U P σ u w‖ ≤
      (N : ℝ)⁻¹ * (ε * S + B * (16 * A * ‖z - w‖ / t)) := by
  rw [matrixSpectralRemainder_sub, norm_smul]
  simp only [norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg N))
  apply (norm_weighted_spectral_difference_le eigenvalues (fun i => Ω i - σ⁻¹ • P)
    E t ε B z w hε hB hin hout).trans
  exact add_le_add (mul_le_mul_of_nonneg_left hden hε)
    (mul_le_mul_of_nonneg_left
      (sum_reciprocal_difference_tail_le eigenvalues E t A z w ht hA hz hw hcount) hB)

/-- Adding the comparison-point error gives the full deterministic estimate
underlying Proposition 4.2, for both upper and lower microscopic parameters. -/
theorem matrixSpectralRemainder_bound
    (eigenvalues : Fin N → ℝ) (Ω : Fin N → Matrix n n ℂ)
    (Gbackground U P : Matrix n n ℂ) (σ u z w : ℂ) (E t ε B A S R : ℝ)
    (ht : 0 < t) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hz : ‖z - (E : ℂ)‖ ≤ t / 2) (hw : ‖w - (E : ℂ)‖ ≤ t / 2)
    (hin : ∀ i, |eigenvalues i - E| ≤ t → ‖Ω i - σ⁻¹ • P‖ ≤ ε)
    (hout : ∀ i, t < |eigenvalues i - E| → ‖Ω i - σ⁻¹ • P‖ ≤ B)
    (hden : (∑ i, ‖((eigenvalues i : ℂ) - z)⁻¹‖) +
      (∑ i, ‖((eigenvalues i : ℂ) - w)⁻¹‖) ≤ S)
    (hcount : ∀ v : ℝ, t ≤ v → particleCount eigenvalues (E - v) (E + v) ≤ A * v)
    (href : ‖matrixSpectralRemainder eigenvalues Ω Gbackground U P σ u w‖ ≤ R) :
    ‖matrixSpectralRemainder eigenvalues Ω Gbackground U P σ u z‖ ≤
      R + (N : ℝ)⁻¹ * (ε * S + B * (16 * A * ‖z - w‖ / t)) := by
  have h := matrixSpectralRemainder_difference_bound eigenvalues Ω Gbackground U P σ u z w
    E t ε B A S ht hε hB hA hz hw hin hout hden hcount
  have htriangle := norm_add_le
    (matrixSpectralRemainder eigenvalues Ω Gbackground U P σ u z -
      matrixSpectralRemainder eigenvalues Ω Gbackground U P σ u w)
    (matrixSpectralRemainder eigenvalues Ω Gbackground U P σ u w)
  rw [sub_add_cancel] at htriangle
  exact htriangle.trans ((add_le_add h href).trans_eq (add_comm _ _))

/-- The scalar mode at the physical microscopic parameter is precisely the
finite centered microscopic resolvent, with the correct normalization. -/
theorem matrixSpectralRemainder_microscopic
    (eigenvalues : Fin N → ℝ) (Ω : Fin N → Matrix n n ℂ)
    (Gbackground U P : Matrix n n ℂ) (E σ u : ℝ) (hN : N ≠ 0) (hσ : σ ≠ 0)
    (w : ℂ) :
    matrixSpectralRemainder eigenvalues Ω Gbackground U P (σ : ℂ) (u : ℂ)
        (spectralParameter N E σ w) =
      matrixSpectralTransform eigenvalues Ω Gbackground (spectralParameter N E σ w) - U -
        microscopicResolvent (rescaledParticles eigenvalues E σ) (u / σ) w • P := by
  unfold matrixSpectralRemainder
  rw [microscopic_normalization eigenvalues E σ u w hN hσ]

end PolynomialWigner
