import PolynomialWigner.DeletedAtomGrowth

/-! Genuine all-order moments of deleted resolvent atoms, obtained from the
original Wigner entry moments and uniform pointwise envelope bounds. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
local instance deletedAtomMomentMatrixMeasurableSpace {m n R : Type*} [MeasurableSpace R] : MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))
local instance deletedAtomMomentMatrixBorelSpace {m n : Type*} [Fintype m] [Fintype n] : BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- A common deterministic entry-envelope bound gives explicit polynomial
moments; both integrability and the bound are conclusions. -/
theorem tuple_norm_moment_of_scaledEnvelope_bound
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (N : ℕ) (hN : 0 < N)
    (F : (EntryIndex k N → ℂ) → E) (hF : Measurable F)
    (A : ℝ) (hA : 0 ≤ A) (m : ℕ)
    (hb : ∀ x, ‖F x‖ ≤ A * scaledEntryEnvelope N x ^ m) (q : ℕ) :
    Integrable (fun ω => ‖F (W.entryTuple N ω)‖^q) μ ∧
    (∫ ω, ‖F (W.entryTuple N ω)‖^q ∂μ) ≤
      (A^q * (((k:ℝ)+1)^(m*q)*(1+(k:ℝ)*W.entryMomentConstant (m*q)))) *
        (N:ℝ)^(3*(m*q)+2) := by
  have hpoly (ω : Ω) : ‖F (W.entryTuple N ω)‖^q ≤
      (A^q*(N:ℝ)^(m*q))*W.entryEnvelope N ω^(m*q) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (hb _) q).trans_eq
    simp only [scaledEntryEnvelope, mul_pow, ← pow_mul, entryEnvelope]
    ring
  have hi := (W.integrable_entryEnvelope_pow N (m*q)).const_mul (A^q*(N:ℝ)^(m*q))
  have hmeas : Measurable (fun ω => ‖F (W.entryTuple N ω)‖^q) :=
    ((hF.comp (W.measurable_entryTuple N)).norm).pow_const q
  constructor
  · apply hi.mono' hmeas.aestronglyMeasurable
    exact ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact hpoly ω)
  · apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => pow_nonneg (norm_nonneg _) _))
      hi (ae_of_all _ hpoly)).trans
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (W.integral_entryEnvelope_pow_le N (m*q) hN)
      (by positivity)).trans_eq
    rw [show 3*(m*q)+2=m*q+2*(m*q+1) by omega, pow_add]
    ring

theorem coordinateAtom_rough_moment {d N : ℕ} (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (hN : 0 < N) (C Z : ℝ) (hC : 0 ≤ C) (hZ : 0 ≤ Z) (m s : ℕ)
    (hG : ∀ x a b, ‖(P.evaluate z (hermitianMatricesFromEntries x))⁻¹ a b‖ ≤
      C * scaledEntryEnvelope N x ^ m)
    (hconst : ‖P.constant z‖ ≤ Z*(N:ℝ)^s)
    (b : FluctuationWord.Atom (Fin N)) (q : ℕ) :
    Integrable (fun ω => ‖FluctuationWord.coordinateAtom P z b (W.entryTuple N ω)‖^q) μ ∧
    (∫ ω, ‖FluctuationWord.coordinateAtom P z b (W.entryTuple N ω)‖^q ∂μ) ≤
      (FluctuationWord.atomGrowthConstant P C Z ^ q *
        (((k:ℝ)+1)^((s+m+4)*q)*(1+(k:ℝ)*W.entryMomentConstant ((s+m+4)*q)))) *
        (N:ℝ)^(3*((s+m+4)*q)+2) :=
  W.tuple_norm_moment_of_scaledEnvelope_bound N hN _
    (FluctuationWord.measurable_coordinateAtom P z b) _
    (FluctuationWord.atomGrowthConstant_nonneg P hC hZ) _
    (fun x => FluctuationWord.coordinateAtom_growth_of_inverse_bound P hP z hz hN
      C Z hC hZ m s hG hconst x b) q

end WignerInput
end PolynomialWigner
