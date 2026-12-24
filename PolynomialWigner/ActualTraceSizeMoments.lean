import PolynomialWigner.CumulantChannelMoments

/-! Genuine integrability of the fractional moments in the cumulant inequality. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace NormPolynomialBound
/-- Polynomial growth also controls every integer power of the norm. -/
theorem norm_pow {Z A : Type*} [NormedAddCommGroup A] {R : Z → ℝ} {f : Z → A}
    (hf : NormPolynomialBound R f) (_hR : ∀ z, 0 ≤ R z) (q : ℕ) :
    NormPolynomialBound R (fun z => ‖f z‖^q) := by
  obtain ⟨C,hC,m,hf⟩ := hf
  refine ⟨C^q,by positivity,m*q,fun z => ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hf z) q).trans_eq (by rw [mul_pow,←pow_mul])
end NormPolynomialBound

namespace TwoResolventTraceData

/-- The full-matrix representation of the actual normalized trace. -/
theorem matrixValue_full {k d N : ℕ} (T : TwoResolventTraceData d) (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    T.matrixValue P X = projectedPhysicalTrace (N : ℂ)⁻¹ T.Bb
      ((P.evaluate T.zs X)⁻¹ * physicalBlocks.symm (physicalLift T.Ba) * (P.evaluate T.zt X)⁻¹) := by
  simp only [projectedPhysicalTrace_apply,map_mul,AlgEquiv.apply_symm_apply,matrixValue,
    Pencil.physicalTwoResolvent,Pencil.physicalResolvent]

theorem continuous_matrixValue_hermitian {k d N : ℕ} (T : TwoResolventTraceData d)
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p) :
    Continuous (fun z : EntryIndex k N → ℂ => T.matrixValue P (hermitianMatricesFromEntries z)) := by
  simp_rw [T.matrixValue_full P]
  exact (projectedPhysicalTrace (N : ℂ)⁻¹ T.Bb).continuous.comp
    (((P.continuous_inverse_evaluate_hermitian p hP T.zs T.hs).mul continuous_const).mul
      (P.continuous_inverse_evaluate_hermitian p hP T.zt T.ht))

theorem polynomialBound_matrixValue_hermitian {k d N : ℕ} (T : TwoResolventTraceData d)
    (P : Pencil k d) (R : (EntryIndex k N → ℂ) → ℝ) (hR : ∀ z, 1 ≤ R z)
    (hG : ∀ b : Bool, NormPolynomialBound R (fun z =>
      (P.evaluate (if b then T.zt else T.zs) (hermitianMatricesFromEntries z))⁻¹)) :
    NormPolynomialBound R (fun z => T.matrixValue P (hermitianMatricesFromEntries z)) := by
  simp_rw [T.matrixValue_full P]
  exact (((hG false).mul (.constant _) hR).mul (hG true) hR).continuousLinearMap _

end TwoResolventTraceData

/-- The square-root energy of finitely many traces is bounded by their
ordinary norm envelope. -/
theorem regularTraceSize_le_envelope {ι : Type*} [Fintype ι] (t : ι → ℂ) :
    regularTraceSize t ≤ entryNormEnvelope t := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨zero_le_one.trans (entryNormEnvelope_one_le t),?_⟩
  have hh := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => ‖t i‖)
    (fun _ _ => norm_nonneg _)
  have hs : 0 ≤ ∑ i, ‖t i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  dsimp [entryNormEnvelope]
  nlinarith

theorem measurable_regularTraceSize {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (t : Ω → ι → ℂ) (ht : Measurable t) : Measurable (fun ω => regularTraceSize (t ω)) := by
  apply Real.continuous_sqrt.measurable.comp
  exact measurable_const.add (Finset.measurable_sum _
    (fun i _ => (((measurable_pi_apply i).comp ht).norm).pow_const 2))

/-- All fractional trace-energy moments used in (3.48)--(3.61) are integrable
as soon as the finitely many component traces have ordinary integer moments. -/
theorem integrable_regularTraceSize_rpow {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (t : Ω → ι → ℂ) (ht : Measurable t)
    (hm : ∀ i q, Integrable (fun ω => ‖t ω i‖^q) μ) (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun ω => regularTraceSize (t ω)^q) μ := by
  apply (integrable_entryNormEnvelope_pow t ht hm ⌈q⌉₊).mono'
    (((Real.continuous_rpow_const hq).measurable.comp (measurable_regularTraceSize t ht)).aestronglyMeasurable)
  apply ae_of_all
  intro ω
  dsimp only [Function.comp_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg
    (zero_le_one.trans (one_le_regularTraceSize (t ω))) q)]
  calc
    regularTraceSize (t ω)^q ≤ regularTraceSize (t ω)^⌈q⌉₊ := by
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le
        (one_le_regularTraceSize (t ω)) (Nat.le_ceil q)
    _ ≤ entryNormEnvelope (t ω)^⌈q⌉₊ := pow_le_pow_left₀
      (zero_le_one.trans (one_le_regularTraceSize (t ω))) (regularTraceSize_le_envelope (t ω)) _

/-- Every actual regular-trace fractional moment is finite from rough inverse
growth and the Wigner moment assumptions, before a local law is applied. -/
theorem WignerInput.integrable_actualTraceSize_rpow
    {k d N : ℕ} {β : Beta} {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p) (T : ι → TwoResolventTraceData d)
    (hrough : ∀ i, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then (T i).zt else (T i).zs) (hermitianMatricesFromEntries z))⁻¹))
    (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun ω => regularTraceSize (fun i => (T i).matrixValue P (fun r => W.X N r ω))^q) μ := by
  have he (ω : Ω) : (fun r => W.X N r ω) = hermitianMatricesFromEntries (W.entryTuple N ω) :=
    (W.hermitianMatricesFromEntries_entryTuple N ω).symm
  simp_rw [he]
  have ht : Measurable (fun ω i => (T i).matrixValue P (hermitianMatricesFromEntries (W.entryTuple N ω))) := by
    apply measurable_pi_lambda
    intro i
    exact ((T i).continuous_matrixValue_hermitian P p hP).measurable.comp (W.measurable_entryTuple N)
  apply integrable_regularTraceSize_rpow _ ht _ q hq
  intro i j
  obtain ⟨C,hC,m,hb⟩ := ((T i).polynomialBound_matrixValue_hermitian P entryNormEnvelope
    entryNormEnvelope_one_le (hrough i)).norm_pow
      (fun z => zero_le_one.trans (entryNormEnvelope_one_le z)) j
  apply NormPolynomialBound.integrable (R := W.entryEnvelope N)
    (⟨C,hC,m,fun ω => hb (W.entryTuple N ω)⟩)
  · exact (((measurable_pi_apply i).comp ht).norm.pow_const j).aestronglyMeasurable
  · exact W.integrable_entryEnvelope_pow N

end PolynomialWigner
