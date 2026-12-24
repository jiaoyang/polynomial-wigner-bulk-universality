import PolynomialWigner.PolynomialSchurFamily

/-! Size-uniform rough inverse bounds for arbitrary spectral families of a
concrete polynomial Schur family. The constants may depend on the fixed
inverse-height coefficient, but never on the matrix size or sample. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Pencil.PolynomialSchurFamily
variable {k d : ℕ} {P : Pencil k d} (F : P.PolynomialSchurFamily)

 include F in
 theorem uniform_inverse_growth (z : ℕ→ℂ) (hz : ∀N,(z N).im≠0)
    (M : ℝ) (hM : 0≤M) (a : ℕ)
    (hη : ∀N,0<N → |(z N).im|⁻¹≤M*(N:ℝ)^a) :
    UniformEntryBound k (fun N=>Fin (d+1)×Fin N) (fun N=>Fin (d+1)×Fin N)
      (fun N x=>(P.evaluate (z N) (hermitianMatricesFromEntries x))⁻¹) := by
  obtain ⟨CD,hCD,mD,hDgrowth⟩ := F.backgroundBound_polynomial
  obtain ⟨CV,hCV,mV,hVgrowth⟩ := F.liftBound_polynomial
  refine ⟨2*(CD+CV^2*M),by positivity,mD+2*mV+a,?_⟩
  intro N hN x i j
  let R := scaledEntryEnvelope N x
  have hR : 1≤R := scaledEntryEnvelope_one_le hN x
  have hR0 := zero_le_one.trans hR
  have hNR : (N:ℝ)≤R := natCast_le_scaledEntryEnvelope x
  have hinput (r : Fin k) : L2ActionBound (hermitianMatricesFromEntries x r) R := by
    have hh := embeddedInput_l2ActionBound_entryEnvelope x (Function.Embedding.refl (Fin N)) r
    simpa only [embeddedInput,Function.Embedding.refl_apply,Matrix.submatrix_id_id] using hh
  obtain ⟨S,hD,hV⟩ := F.uniformSchurControl R hR N hN (hermitianMatricesFromEntries x)
    (hermitianMatricesFromEntries_hermitian x) hinput
  have hD' : L2ActionBound S.D (CD*R^mD) :=
    hD.mono (F.backgroundBound_nonneg R) ((le_abs_self _).trans (hDgrowth R hR))
  have hV' : L2ActionBound S.V (CV*R^mV) :=
    hV.mono (F.liftBound_nonneg R) ((le_abs_self _).trans (hVgrowth R hR))
  have hg := l2ActionBound_hermitian_resolvent S.H S.hermitian_H (z N).re (z N).im (hz N)
  rw [Complex.re_add_im] at hg
  have hg' : L2ActionBound (S.H-z N • 1)⁻¹ (M*R^a) := hg.mono (by positivity)
    ((hη N hN).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N) hNR a) hM))
  have hbound := hD'.add ((hV'.mul hg').mul (hV'.conjTranspose (by positivity)))
    (by positivity) (by positivity)
  rw [←S.inverse_eq (z N) (hz N)] at hbound
  apply (hbound.entry_norm_le (by positivity) i j).trans
  have hpow : (CV*R^mV*(M*R^a))*(CV*R^mV)=(CV^2*M)*R^(2*mV+a) := by
    rw [pow_add,show 2*mV=mV+mV by omega,pow_add]
    ring
  rw [hpow]
  have hpD : R^mD≤R^(mD+2*mV+a) := pow_le_pow_right₀ hR (by omega)
  have hpV : R^(2*mV+a)≤R^(mD+2*mV+a) := pow_le_pow_right₀ hR (by omega)
  nlinarith [mul_le_mul_of_nonneg_left hpD hCD,
    mul_le_mul_of_nonneg_left hpV (mul_nonneg (sq_nonneg CV) hM)]

end Pencil.PolynomialSchurFamily
end PolynomialWigner
