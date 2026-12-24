import PolynomialWigner.MeasurableSpectralEncoding
import Mathlib.Topology.Instances.Matrix

/-! Measurable spectral realization for every self-adjoint polynomial Wigner matrix. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1000000
local instance spectralMatrixMeasurableSpace {m n R : Type*} [MeasurableSpace R] :
    MeasurableSpace (Matrix m n R) := inferInstanceAs (MeasurableSpace (m → n → R))
local instance spectralMatrixBorelSpace {m n : Type*} [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) := inferInstanceAs (BorelSpace (m → n → ℂ))

def matrixSpectralSamples {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) : Fin (N+1) → ℂ :=
  fun j => Matrix.det ((j.val:ℂ) • 1-H)

theorem matrixSpectralSamples_continuous (N : ℕ) :
    Continuous (matrixSpectralSamples (N := N)) := by
  apply continuous_pi
  intro j
  exact (continuous_const.sub continuous_id).matrix_det

def decodedMatrixSpectrum {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) : Fin N → ℝ :=
  spectrumDecoder N (matrixSpectralSamples H)

theorem decodedMatrixSpectrum_measurable (N : ℕ) :
    Measurable (decodedMatrixSpectrum (N := N)) :=
  (spectrumDecoder_measurable N).comp (matrixSpectralSamples_continuous N).measurable

theorem matrixSpectralSamples_eq_encoding {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) : matrixSpectralSamples H = spectrumEncoding N
      ⟨hH.eigenvalues ∘ Tuple.sort hH.eigenvalues, Tuple.monotone_sort hH.eigenvalues⟩ := by
  funext j
  change Matrix.det ((j.val:ℂ) • 1-H) =
    ∏ i, ((j.val:ℂ)-(hH.eigenvalues (Tuple.sort hH.eigenvalues i):ℂ))
  rw [← eval_matrix_charpoly, hermitian_charpoly_eq H hH]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact (Equiv.prod_comp (Tuple.sort hH.eigenvalues)
    (fun i => ((j.val:ℂ)-(hH.eigenvalues i:ℂ)))).symm

theorem decodedMatrixSpectrum_eq_sorted {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) :
    decodedMatrixSpectrum H=hH.eigenvalues ∘ Tuple.sort hH.eigenvalues := by
  unfold decodedMatrixSpectrum
  rw [matrixSpectralSamples_eq_encoding H hH, spectrumDecoder_encoding]

theorem decodedMatrixSpectrum_charpoly {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) :
    H.charpoly=∏ i,(Polynomial.X-Polynomial.C (decodedMatrixSpectrum H i:ℂ)) := by
  rw [decodedMatrixSpectrum_eq_sorted H hH, hermitian_charpoly_eq H hH]
  exact (Equiv.prod_comp (Tuple.sort hH.eigenvalues)
    (fun i => (Polynomial.X-Polynomial.C (hH.eigenvalues i:ℂ)))).symm

theorem evalMatrix_continuous {k N : ℕ} (p : NCPolynomial k) :
    Continuous (fun X : Fin k → Matrix (Fin N) (Fin N) ℂ => evalMatrix p X) := by
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    simpa only [evalMatrix, AlgHom.commutes] using
      (continuous_const : Continuous (fun _ : Fin k → Matrix (Fin N) (Fin N) ℂ =>
        algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) c))
  | grade1 r => simpa only [evalMatrix, FreeAlgebra.lift_ι_apply] using continuous_apply r
  | add p q hp hq => simpa only [evalMatrix, map_add] using hp.add hq
  | mul p q hp hq => simpa only [evalMatrix, map_mul] using hp.matrix_mul hq

theorem WignerInput.measurable_polynomialMatrix {k β Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} (W : WignerInput k β Ω μ) (p : NCPolynomial k) (N : ℕ) :
    Measurable (fun ω => evalMatrix p (fun r => W.X N r ω)) := by
  letI : BorelSpace (Fin k → Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (BorelSpace (Fin k → Fin N → Fin N → ℂ))
  apply (evalMatrix_continuous (N := N) p).measurable.comp
  apply measurable_pi_lambda
  intro r
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact W.measurable_entry N r i j

def canonicalSpectralRealization {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : WignerInput k β Ω μ) (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) :
    SpectralRealization W p where
  eigenvalue N ω := decodedMatrixSpectrum (evalMatrix p (fun r => W.X N r ω))
  measurable_eigenvalue N i := (measurable_pi_apply i).comp
    ((decodedMatrixSpectrum_measurable N).comp (W.measurable_polynomialMatrix p N))
  charpoly_eq N ω := decodedMatrixSpectrum_charpoly _ (hp N _ (fun r => W.hermitian N r ω))

theorem exists_spectralRealization {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : WignerInput k β Ω μ) (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) :
    Nonempty (SpectralRealization W p) := ⟨canonicalSpectralRealization W p hp⟩

end PolynomialWigner
