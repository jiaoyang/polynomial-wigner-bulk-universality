import Mathlib.Analysis.Normed.Algebra.Spectrum
import PolynomialWigner.WignerInputEvent
import PolynomialWigner.MicroscopicSpectralRealization

/-! Polynomial spectral diameter on a measurable overwhelming-probability
event, derived from the original Wigner input operator bounds. -/
noncomputable section
open scoped BigOperators ENNReal Matrix.L2OpNorm
open MeasureTheory Filter
namespace PolynomialWigner

theorem abs_eigenvalue_le_operatorNorm {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) (i : Fin N) :
    |hH.eigenvalues i| ≤ ‖H‖ := by
  letI : NeZero N := ⟨by have := i.isLt; omega⟩
  simpa only [Real.norm_eq_abs] using
    spectrum.norm_le_norm_of_mem (hH.eigenvalues_mem_spectrum_real i)

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

omit [IsProbabilityMeasure μ] in
theorem canonical_spectral_diameter_on_input_event
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (E : ℝ) :
    ∀ᶠ N in atTop, ∀ ω ∈ W.inputL2Event 1 N, ∀ i,
      |(show (evalMatrix p (fun r => W.X N r ω)).IsHermitian from hp N _ (fun r => W.hermitian N r ω)).eigenvalues i-E|
        ≤ (N:ℝ)^(freePolynomialDegree p+1) := by
  have hC : ∀ᶠ N : ℕ in atTop, freeCoefficientNormSum p+|E| ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hC,eventually_ge_atTop 1] with N hCN hN ω hω i
  letI : NeZero N := ⟨by omega⟩
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hcut : inputL2Cutoff 1 N = N := by
    simp only [inputL2Cutoff,Real.rpow_one,max_eq_right hN1]
  have hX (r : Fin k) : ‖W.X N r ω‖ ≤ (N:ℝ) := by
    have h := hω r
    rw [hcut] at h
    exact opNorm_le_of_l2ActionBound _ (Nat.cast_nonneg _) h
  have hnorm : ‖evalMatrix p (fun r => W.X N r ω)‖ ≤
      freeCoefficientNormSum p*(N:ℝ)^freePolynomialDegree p :=
    norm_evalStarAlgebra_le p _ _ hN1 hX
  have hpow : (1:ℝ) ≤ (N:ℝ)^freePolynomialDegree p := one_le_pow₀ hN1
  calc
    _ ≤ |(show (evalMatrix p (fun r => W.X N r ω)).IsHermitian from hp N _ (fun r => W.hermitian N r ω)).eigenvalues i|+|E| := abs_sub _ _
    _ ≤ ‖evalMatrix p (fun r => W.X N r ω)‖+|E| :=
      add_le_add_right (abs_eigenvalue_le_operatorNorm _ _ i) _
    _ ≤ freeCoefficientNormSum p*(N:ℝ)^freePolynomialDegree p+|E| := add_le_add_right hnorm _
    _ ≤ (freeCoefficientNormSum p+|E|)*(N:ℝ)^freePolynomialDegree p := by
      rw [add_mul]
      exact add_le_add_left (le_mul_of_one_le_right (abs_nonneg _) hpow) _
    _ ≤ (N:ℝ)*(N:ℝ)^freePolynomialDegree p :=
      mul_le_mul_of_nonneg_right hCN (pow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by rw [pow_succ]; ring

omit [IsProbabilityMeasure μ] in
theorem spectral_diameter_on_input_event
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (L : SpectralRealization W p) (E : ℝ) :
    ∀ᶠ N in atTop, ∀ ω ∈ W.inputL2Event 1 N, ∀ i,
      |L.eigenvalue N ω i-E| ≤ (N:ℝ)^(freePolynomialDegree p+1) := by
  filter_upwards [W.canonical_spectral_diameter_on_input_event p hp E] with N hN ω hω i
  obtain ⟨e,he⟩ := eigenvalues_equiv_of_charpoly _
    (hp N (fun r => W.X N r ω) (fun r => W.hermitian N r ω))
    (L.eigenvalue N ω) (L.charpoly_eq N ω)
  simpa only [←he,e.apply_symm_apply] using hN ω hω (e.symm i)

/-- The actual input event has arbitrarily high real polynomial tail decay. -/
theorem inputL2Event_real_tail (δ : ℝ) (hδ : 0 < δ) :
    ∀ D : ℝ, 0 < D → ∀ᶠ N in atTop,
      μ (W.inputL2Event δ N)ᶜ ≤ ENNReal.ofReal ((N:ℝ)^(-D)) := by
  intro D _
  obtain ⟨q,hq⟩ := exists_nat_gt D
  filter_upwards [W.inputL2Event_tail δ hδ q,eventually_ge_atTop 1] with N ht hN
  apply ht.trans
  apply ENNReal.ofReal_le_ofReal
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [←Real.rpow_natCast,←Real.rpow_neg (Nat.cast_nonneg N)]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

end WignerInput
end PolynomialWigner
