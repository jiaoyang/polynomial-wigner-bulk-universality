import PolynomialWigner.UniformMinimalInverseGrowth
import PolynomialWigner.UniformMinimalAtomMoments
import PolynomialWigner.SchurCoefficientEvents

/-! Polynomial Schur coefficient bounds give actual uniform inverse and
finite-minor atom bounds. The constants are chosen before N and z. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}
set_option maxHeartbeats 1200000

 theorem Pencil.uniform_inverse_spectral_growth_of_schur_control (P : Pencil k d)
    (a v : ℝ→ℝ) (ha : ∀R,0≤a R) (hv : ∀R,0≤v R)
    (hpa : CutoffPolynomialBound a) (hpv : CutoffPolynomialBound v)
    (hcontrol : ∀R,1≤R → UniformSchurControl P R (a R) (v R)) (b : ℕ) :
    ∃C : ℝ,0≤C ∧ ∃m : ℕ,∀N : ℕ,0<N → ∀z : ℂ,z.im≠0 → |z.im|⁻¹≤(N:ℝ)^b →
      ∀x : EntryIndex k N→ℂ,∀i j : Fin (d+1)×Fin N,
        ‖(P.evaluate z (hermitianMatricesFromEntries x))⁻¹ i j‖≤C*scaledEntryEnvelope N x^m := by
  obtain ⟨CD,hCD,mD,hDgrowth⟩ := hpa
  obtain ⟨CV,hCV,mV,hVgrowth⟩ := hpv
  refine ⟨2*(CD+CV^2),by positivity,mD+2*mV+b,?_⟩
  intro N hN z hz hη x i j
  let R := scaledEntryEnvelope N x
  have hR : 1≤R := scaledEntryEnvelope_one_le hN x
  have hR0 := zero_le_one.trans hR
  have hNR : (N:ℝ)≤R := natCast_le_scaledEntryEnvelope x
  have hinput (r : Fin k) : L2ActionBound (hermitianMatricesFromEntries x r) R := by
    have hh := embeddedInput_l2ActionBound_entryEnvelope x (Function.Embedding.refl (Fin N)) r
    simpa only [embeddedInput,Function.Embedding.refl_apply,Matrix.submatrix_id_id] using hh
  obtain ⟨S,hD,hV⟩ := hcontrol R hR N hN (hermitianMatricesFromEntries x)
    (hermitianMatricesFromEntries_hermitian x) hinput
  have hD' : L2ActionBound S.D (CD*R^mD) :=
    hD.mono (ha R) ((le_abs_self _).trans (hDgrowth R hR))
  have hV' : L2ActionBound S.V (CV*R^mV) :=
    hV.mono (hv R) ((le_abs_self _).trans (hVgrowth R hR))
  have hg := l2ActionBound_hermitian_resolvent S.H S.hermitian_H z.re z.im hz
  rw [Complex.re_add_im] at hg
  have hg' : L2ActionBound (S.H-z • 1)⁻¹ (R^b) := hg.mono (by positivity)
    (hη.trans (pow_le_pow_left₀ (Nat.cast_nonneg N) hNR b))
  have hbound := hD'.add ((hV'.mul hg').mul (hV'.conjTranspose (by positivity)))
    (by positivity) (by positivity)
  rw [←S.inverse_eq z hz] at hbound
  apply (hbound.entry_norm_le (by positivity) i j).trans
  have hpow : (CV*R^mV*R^b)*(CV*R^mV)=CV^2*R^(2*mV+b) := by
    rw [pow_add,show 2*mV=mV+mV by omega,pow_add]
    ring
  rw [hpow]
  have hpD : R^mD≤R^(mD+2*mV+b) := pow_le_pow_right₀ hR (by omega)
  have hpV : R^(2*mV+b)≤R^(mD+2*mV+b) := pow_le_pow_right₀ hR (by omega)
  nlinarith [mul_le_mul_of_nonneg_left hpD hCD,mul_le_mul_of_nonneg_left hpV (sq_nonneg CV)]

 theorem Pencil.uniform_atom_growth_of_schur_control (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p)
    (a v : ℝ→ℝ) (ha : ∀R,0≤a R) (hv : ∀R,0≤v R)
    (hpa : CutoffPolynomialBound a) (hpv : CutoffPolynomialBound v)
    (hcontrol : ∀R,1≤R → UniformSchurControl P R (a R) (v R))
    (b : ℕ) (R : ℝ) (hR : 0≤R) :
    ∃A : ℝ,0≤A ∧ ∃m : ℕ,∀N : ℕ,0<N → ∀z : ℂ,z.im≠0 →
      |z.im|⁻¹≤(N:ℝ)^b → ‖z‖≤R → ∀x : EntryIndex k N→ℂ,∀w : FluctuationWord.Atom (Fin N),
      ‖FluctuationWord.coordinateAtom P z w x‖≤A*scaledEntryEnvelope N x^m := by
  obtain ⟨C,hC,m,hG⟩ := P.uniform_inverse_spectral_growth_of_schur_control a v ha hv hpa hpv hcontrol b
  let Z := ‖P.K₀‖+R*‖distinguished d‖
  have hZ : 0≤Z := by dsimp [Z]; positivity
  refine ⟨FluctuationWord.atomGrowthConstant P C Z,
    FluctuationWord.atomGrowthConstant_nonneg P hC hZ,m+4,?_⟩
  intro N hN z hz him hzr x w
  simpa only [zero_add] using FluctuationWord.coordinateAtom_growth_of_inverse_bound
    P hP z hz hN C Z hC hZ m 0 (hG N hN z hz him)
    (by simpa using P.constant_norm_le z R hzr) x w

end PolynomialWigner
