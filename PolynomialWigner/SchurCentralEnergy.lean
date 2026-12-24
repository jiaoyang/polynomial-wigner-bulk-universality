import PolynomialWigner.HilbertSchmidt

/-! The exact Schur central-energy identity behind (3.18). -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Hilbert--Schmidt energy is the real trace of the actual Gram matrix. -/
theorem entryEnergy_eq_trace_gram (A : Matrix m n ℂ) :
    entryEnergy A = (Matrix.trace (A*A.conjTranspose)).re := by
  simp only [entryEnergy,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

section Unitary
variable [DecidableEq m] [DecidableEq n]

/-- Unitary coordinate changes preserve the actual rectangular HS energy. -/
theorem entryEnergy_unitary_left (U : Matrix m m ℂ) (A : Matrix m n ℂ)
    (hU : U.conjTranspose*U=1) : entryEnergy (U*A) = entryEnergy A := by
  rw [entryEnergy_eq_trace_gram,entryEnergy_eq_trace_gram,Matrix.conjTranspose_mul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]
  rw [hU,Matrix.mul_one]

theorem entryEnergy_unitary_right (A : Matrix m n ℂ) (U : Matrix n n ℂ)
    (hU : U*U.conjTranspose=1) : entryEnergy (A*U) = entryEnergy A := by
  rw [←entryEnergy_conjTranspose (A*U),Matrix.conjTranspose_mul]
  rw [entryEnergy_unitary_left U.conjTranspose A.conjTranspose (by simpa using hU),entryEnergy_conjTranspose]

theorem entryEnergy_unitary_sandwich (U : Matrix n n ℂ) (A : Matrix n n ℂ)
    (hU : U.conjTranspose*U=1) : entryEnergy (U*A*U.conjTranspose) = entryEnergy A := by
  rw [entryEnergy_unitary_right (U*A) U.conjTranspose (by simpa using hU),entryEnergy_unitary_left U A hU]

end Unitary

/-- A Hermitian background has no imaginary part in the Schur decomposition. -/
theorem hermitianImag_background_sandwich (D : Matrix m m ℂ) (V : Matrix m n ℂ) (g : Matrix n n ℂ)
    (hD : D.conjTranspose=D) :
    hermitianImag (D+V*g*V.conjTranspose) = V*hermitianImag g*V.conjTranspose := by
  rw [←hermitianImag_conjugation]
  unfold hermitianImag
  rw [Matrix.conjTranspose_add,hD]
  congr 1
  abel

section Spectral
variable [DecidableEq n]

def scalarSpectralResolvent (x : n → ℝ) (E η : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => ((x i : ℂ)-((E : ℂ)+(η : ℂ)*Complex.I))⁻¹)

theorem imaginary_scalarSpectralResolvent (x : n → ℝ) (E η : ℝ) :
    hermitianImag (scalarSpectralResolvent x E η) =
      Matrix.diagonal (fun i => ((η/((x i-E)^2+η^2) : ℝ) : ℂ)) := by
  rw [scalarSpectralResolvent,hermitianImag_diagonal]
  congr 1
  funext i
  congr 1
  simp [Complex.inv_im,Complex.normSq_apply,pow_two]

/-- The central Schur term has exactly the positive trace energy, for all
four sign pairs. The lift need not be unitary. -/
theorem spectral_schur_central_energy (x : n → ℝ) (E η ηs ηt : ℝ)
    (hs : ηs=η ∨ ηs= -η) (ht : ηt=η ∨ ηt= -η)
    (D B : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D) :
    η^2*entryEnergy (scalarSpectralResolvent x E ηs*(V.conjTranspose*B*V)*scalarSpectralResolvent x E ηt) =
      (Matrix.trace (hermitianImag (D+V*scalarSpectralResolvent x E η*V.conjTranspose)*B*
        hermitianImag (D+V*scalarSpectralResolvent x E η*V.conjTranspose)*B.conjTranspose)).re := by
  rw [hermitianImag_background_sandwich D V _ hD,imaginary_scalarSpectralResolvent]
  have hh := spectral_resolvent_hs_identity x E η ηs ηt hs ht (V.conjTranspose*B*V)
  rw [diagonal_weight_trace] at hh
  simpa only [lifted_spectral_trace] using hh

/-- The same identity for actual ordinary Hermitian resolvents, obtained by
the spectral theorem and unitary invariance of HS energy. -/
theorem hermitian_schur_central_energy (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η ηs ηt : ℝ) (hη : η ≠ 0) (hs : ηs=η ∨ ηs= -η) (ht : ηt=η ∨ ηt= -η)
    (D B : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D) :
    η^2*entryEnergy ((H-((E : ℂ)+(ηs : ℂ)*Complex.I) • 1)⁻¹*(V.conjTranspose*B*V)*
      (H-((E : ℂ)+(ηt : ℂ)*Complex.I) • 1)⁻¹) =
      (Matrix.trace (hermitianImag (D+V*(H-((E : ℂ)+(η : ℂ)*Complex.I) • 1)⁻¹*V.conjTranspose)*B*
        hermitianImag (D+V*(H-((E : ℂ)+(η : ℂ)*Complex.I) • 1)⁻¹*V.conjTranspose)*B.conjTranspose)).re := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hU : U.conjTranspose*U=1 := unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hz (a : ℝ) (ha : a=η ∨ a= -η) : ((E : ℂ)+(a : ℂ)*Complex.I).im ≠ 0 := by
    rcases ha with rfl | rfl <;> simpa using hη
  have hspectral (a : ℝ) (ha : a=η ∨ a= -η) :
      (H-((E : ℂ)+(a : ℂ)*Complex.I) • 1)⁻¹ = U*scalarSpectralResolvent hH.eigenvalues E a*U.conjTranspose :=
    hermitian_resolvent_spectral H hH _ (hz a ha)
  rw [hspectral ηs hs,hspectral ηt ht,hspectral η (Or.inl rfl)]
  have hc : U*scalarSpectralResolvent hH.eigenvalues E ηs*U.conjTranspose*(V.conjTranspose*B*V)*
      (U*scalarSpectralResolvent hH.eigenvalues E ηt*U.conjTranspose) =
      U*(scalarSpectralResolvent hH.eigenvalues E ηs*((V*U).conjTranspose*B*(V*U))*
        scalarSpectralResolvent hH.eigenvalues E ηt)*U.conjTranspose := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hc,entryEnergy_unitary_sandwich U _ hU]
  simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using
    spectral_schur_central_energy hH.eigenvalues E η ηs ηt hs ht D B (V*U) hD

end Spectral
end PolynomialWigner
