import PolynomialWigner.CompactJetMajorant
import PolynomialWigner.AveragedLocalizedRemainder

/-! Weighted moments of the concrete compact Taylor majorant. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

/-- A polynomial majorant times an entry power is bounded by a single power
of the entry envelope, uniformly over all weights up to the chosen order. -/
theorem weighted_polynomial_majorant_sq_le {ι : Type*} [Fintype ι]
    (C : (ι → ℂ) → ℝ) (A : ℝ) (m J : ℕ) (hC : ∀ z, 0 ≤ C z) (hA : 0 ≤ A)
    (hpoly : ∀ z, C z ≤ A*entryNormEnvelope z^m) (z : ι → ℂ) (a : ι)
    (q : ℕ) (hq : q ≤ J) :
    (C z * ‖z a‖^q)^2 ≤ A^2*entryNormEnvelope z^(2*(m+J)) := by
  have hR := entryNormEnvelope_one_le z
  have hp : C z*‖z a‖^q ≤ A*entryNormEnvelope z^(m+J) := by
    calc
      _ ≤ (A*entryNormEnvelope z^m)*entryNormEnvelope z^q :=
        mul_le_mul (hpoly z)
          (pow_le_pow_left₀ (norm_nonneg _) (norm_le_entryNormEnvelope z a) q)
          (pow_nonneg (norm_nonneg _) _) (mul_nonneg hA (pow_nonneg (zero_le_one.trans hR) _))
      _ = A*entryNormEnvelope z^(m+q) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.add_le_add_left hq m)) hA
  calc
    _ ≤ (A*entryNormEnvelope z^(m+J))^2 :=
      pow_le_pow_left₀ (mul_nonneg (hC z) (pow_nonneg (norm_nonneg _) _)) hp 2
    _ = _ := by rw [mul_pow,←pow_mul,Nat.mul_comm (m+J) 2]

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- All weighted second moments of a polynomially bounded tuple majorant
are finite under the actual Wigner law, with an explicit polynomial bound. -/
theorem weighted_majorant_second_moments [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 0 < N) (a : EntryIndex k N)
    (C : (EntryIndex k N → ℂ) → ℝ) (hCm : Measurable C) (hC : ∀ z, 0 ≤ C z)
    (A : ℝ) (m J : ℕ) (hA : 0 ≤ A)
    (hpoly : ∀ z, C z ≤ A*entryNormEnvelope z^m) :
    ∀ q ≤ J,
      Integrable (fun ω => (C (W.entryTuple N ω)*‖W.entryTuple N ω a‖^q)^2) μ ∧
      (∫ ω, (C (W.entryTuple N ω)*‖W.entryTuple N ω a‖^q)^2 ∂μ) ≤
        A^2 * (((k : ℝ)+1)^(2*(m+J)) *
          (1+(k : ℝ)*W.entryMomentConstant (2*(m+J)))) *
            (N : ℝ)^(2*(2*(m+J)+1)) := by
  intro q hq
  have hm : Measurable (fun ω => (C (W.entryTuple N ω)*‖W.entryTuple N ω a‖^q)^2) := by
    apply Measurable.pow_const
    exact (hCm.comp (W.measurable_entryTuple N)).mul
      (((measurable_pi_apply a).comp (W.measurable_entryTuple N)).norm.pow_const q)
  have hb := fun ω => weighted_polynomial_majorant_sq_le C A m J hC hA hpoly
    (W.entryTuple N ω) a q hq
  have hi : Integrable (fun ω => A^2*W.entryEnvelope N ω^(2*(m+J))) μ :=
    (W.integrable_entryEnvelope_pow N (2*(m+J))).const_mul _
  constructor
  · apply hi.mono' hm.aestronglyMeasurable
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hb ω
  · apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) hi
      (ae_of_all _ hb)).trans
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left
      (W.integral_entryEnvelope_pow_le N (2*(m+J)) hN) (sq_nonneg A)).trans_eq
    ring

/-- The explicit compact derivative majorant automatically supplies every
weighted second-moment hypothesis in the localized cumulant theorem. -/
theorem entryJetMajorant_weighted_second_moments [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 0 < N) (a : EntryIndex k N)
    (D : (ℕ × ℕ) → (EntryIndex k N → ℂ) → ℂ) (hD : ∀ q, Continuous (D q)) (L J : ℕ)
    (hpoly : ∀ q ∈ cumulantRectangle (L+1,L+1), NormPolynomialBound entryNormEnvelope (D q)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ q ≤ J,
      Integrable (fun ω =>
        (entryJetMajorant D a L (W.entryTuple N ω)*‖W.entryTuple N ω a‖^q)^2) μ ∧
      (∫ ω, (entryJetMajorant D a L (W.entryTuple N ω)*‖W.entryTuple N ω a‖^q)^2 ∂μ) ≤ H := by
  obtain ⟨A,hA,m,hpoly⟩ := entryJetMajorant_polynomialBound D hD a L hpoly
  have hC := entryJetMajorant_nonneg D hD a L
  have hp : ∀ z, entryJetMajorant D a L z ≤ A*entryNormEnvelope z^m := by
    intro z
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hC z)] using hpoly z
  refine ⟨A^2 * (((k : ℝ)+1)^(2*(m+J)) *
    (1+(k : ℝ)*W.entryMomentConstant (2*(m+J)))) *
      (N : ℝ)^(2*(2*(m+J)+1)),?_,?_⟩
  · have hm := W.entryMomentConstant_nonneg (2*(m+J))
    positivity
  · exact W.weighted_majorant_second_moments N hN a _
      (continuous_entryJetMajorant D hD a L).measurable hC A m J hA hp

end WignerInput
end PolynomialWigner
