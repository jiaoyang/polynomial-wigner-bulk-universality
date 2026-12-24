import PolynomialWigner.OperatorPolynomialLinearization
import PolynomialWigner.ZeroEntryEvent
import PolynomialWigner.SummedEntryRemainder

/-!
# Rough polynomial growth for evaluated free polynomials

The constants and degrees depend only on the fixed free polynomial. These
estimates supply polynomial moment bounds for Schur lifts and backgrounds.
-/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner

def freePolynomialDegree {k : ℕ} (p : NCPolynomial k) : ℕ :=
  (freeCoefficients p).support.sup List.length

def freeCoefficientNormSum {k : ℕ} (p : NCPolynomial k) : ℝ :=
  ∑ w ∈ (freeCoefficients p).support, ‖freeCoefficients p w‖

theorem freeCoefficientNormSum_nonneg {k : ℕ} (p : NCPolynomial k) :
    0 ≤ freeCoefficientNormSum p := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem norm_wordProduct_le {A : Type*} [NormedRing A] [NormOneClass A]
    {k : ℕ} (s : Fin k → A) (R : ℝ) (hR : 0 ≤ R)
    (hs : ∀ r, ‖s r‖ ≤ R) (w : List (Fin k)) :
    ‖(w.map s).prod‖ ≤ R ^ w.length := by
  induction w with
  | nil => simp
  | cons r w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul (hs r) ih (norm_nonneg _) hR).trans_eq
    ring

/-- The usual coefficient/degree bound is independent of the target algebra
and therefore independent of the physical matrix size. -/
theorem norm_evalStarAlgebra_le {A : Type*} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℂ A] {k : ℕ} (p : NCPolynomial k) (s : Fin k → A)
    (R : ℝ) (hR : 1 ≤ R) (hs : ∀ r, ‖s r‖ ≤ R) :
    ‖evalStarAlgebra p s‖ ≤ freeCoefficientNormSum p * R ^ freePolynomialDegree p := by
  rw [evalStarAlgebra_eq_sum_coefficients]
  apply (norm_sum_le _ _).trans
  calc
    (∑ w ∈ (freeCoefficients p).support, ‖freeCoefficients p w • (w.map s).prod‖) ≤
        ∑ w ∈ (freeCoefficients p).support, ‖freeCoefficients p w‖ * R ^ freePolynomialDegree p := by
      apply Finset.sum_le_sum
      intro w hw
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_wordProduct_le s R (zero_le_one.trans hR) hs w).trans
        (pow_le_pow_right₀ hR (Finset.le_sup hw))
    _ = _ := by rw [← Finset.sum_mul]; rfl

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- A crude entry-sum envelope controls every evaluated matrix polynomial. -/
theorem norm_evalMatrix_le_entry_envelope {k N : ℕ} [NeZero N]
    (p : NCPolynomial k) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (R : ℝ) (hR : 1 ≤ R) (hX : ∀ r i, ∑ j, ‖X r i j‖ ≤ R) :
    ‖evalMatrix p X‖ ≤ freeCoefficientNormSum p * R ^ freePolynomialDegree p := by
  exact norm_evalStarAlgebra_le p X R hR
    (fun r => matrix_opNorm_le_row_sum (X r) R (zero_le_one.trans hR) (hX r))

section Envelope
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

def entryNormEnvelope (x : ι → ℂ) : ℝ := 1 + ∑ i, ‖x i‖

theorem entryNormEnvelope_one_le (x : ι → ℂ) : 1 ≤ entryNormEnvelope x := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

theorem norm_le_entryNormEnvelope (x : ι → ℂ) (i : ι) : ‖x i‖ ≤ entryNormEnvelope x := by
  exact (Finset.single_le_sum (fun j _ => norm_nonneg (x j)) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

/-- A finite entry envelope has a polynomial majorant in the individual
entry powers, without any independence requirement. -/
theorem entryNormEnvelope_pow_le (x : ι → ℂ) (q : ℕ) :
    entryNormEnvelope x ^ q ≤ (Fintype.card ι + 1 : ℝ)^q * (1 + ∑ i, ‖x i‖^q) := by
  classical
  by_cases hq : q = 0
  · subst q
    simp
  let f : Option ι → ℝ := fun j => j.elim 1 (fun i => ‖x i‖)
  have hf : ∀ j ∈ (Finset.univ : Finset (Option ι)), 0 ≤ f j := by
    intro j _
    cases j <;> simp [f]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hh := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := (Finset.univ : Finset (Option ι))) (f := f) hq1 hf
  have hcard : (1 : ℝ) ≤ Fintype.card ι + 1 :=
    le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hc : (Fintype.card ι + 1 : ℝ)^((q : ℝ)-1) ≤ (Fintype.card ι+1 : ℝ)^q := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hcard (by linarith)
  simp only [Fintype.sum_option, f, Option.elim_none, Option.elim_some, one_pow,
    Finset.card_univ, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    Real.rpow_natCast] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hc (by positivity))

@[measurability] theorem measurable_entryNormEnvelope
    (x : Ω → ι → ℂ) (hx : Measurable x) : Measurable (fun ω => entryNormEnvelope (x ω)) := by
  exact measurable_const.add (Finset.measurable_sum _ (fun i _ => ((measurable_pi_apply i).comp hx).norm))

/-- All moments of the finite entry envelope follow from the stated Wigner
entry moment assumptions. -/
theorem integrable_entryNormEnvelope_pow [IsFiniteMeasure μ]
    (x : Ω → ι → ℂ) (hx : Measurable x)
    (hi : ∀ i q, Integrable (fun ω => ‖x ω i‖^q) μ) (q : ℕ) :
    Integrable (fun ω => entryNormEnvelope (x ω)^q) μ := by
  have hb : Integrable (fun ω => (Fintype.card ι+1 : ℝ)^q * (1+∑ i, ‖x ω i‖^q)) μ :=
    (integrable_const (1 : ℝ) |>.add (integrable_finset_sum _ (fun i _ => hi i q))).const_mul _
  apply hb.mono' ((measurable_entryNormEnvelope x hx).pow_const q).aestronglyMeasurable
  exact ae_of_all _ (fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (zero_le_one.trans (entryNormEnvelope_one_le _)) _)]
    exact entryNormEnvelope_pow_le (x ω) q)

theorem integral_entryNormEnvelope_pow_le [IsProbabilityMeasure μ]
    (x : Ω → ι → ℂ) (hx : Measurable x)
    (hi : ∀ i q, Integrable (fun ω => ‖x ω i‖^q) μ) (q : ℕ) (M : ℝ)
    (hm : ∀ i, (∫ ω, ‖x ω i‖^q ∂μ) ≤ M) :
    (∫ ω, entryNormEnvelope (x ω)^q ∂μ) ≤
      (Fintype.card ι+1 : ℝ)^q * (1 + Fintype.card ι * M) := by
  have hs : Integrable (fun ω => ∑ i, ‖x ω i‖^q) μ :=
    integrable_finset_sum _ (fun i _ => hi i q)
  calc
    _ ≤ ∫ ω, (Fintype.card ι+1 : ℝ)^q * (1+∑ i, ‖x ω i‖^q) ∂μ :=
      integral_mono (integrable_entryNormEnvelope_pow x hx hi q)
        ((integrable_const (1 : ℝ)).add hs |>.const_mul _)
        (fun ω => entryNormEnvelope_pow_le (x ω) q)
    _ = (Fintype.card ι+1 : ℝ)^q * (1+∑ i, ∫ ω, ‖x ω i‖^q ∂μ) := by
      rw [integral_const_mul, integral_add (integrable_const _) hs,
        integral_finset_sum _ (fun i _ => hi i q)]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_left (by simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hm i)) _)
      (by positivity)

end Envelope

namespace WignerInput
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {β : Beta} (W : WignerInput k β Ω μ)

def entryEnvelope (N : ℕ) (ω : Ω) : ℝ := entryNormEnvelope (W.entryTuple N ω)

theorem integrable_entryEnvelope_pow [IsFiniteMeasure μ] (N q : ℕ) :
    Integrable (fun ω => W.entryEnvelope N ω ^ q) μ :=
  integrable_entryNormEnvelope_pow (W.entryTuple N) (W.measurable_entryTuple N)
    (fun a q => W.moment_integrable N a.1 a.2.1.1 a.2.1.2 q) q

/-- Rough moments grow by an explicit polynomial in the matrix size. This
is enough to remove exceptional events with arbitrarily high tail powers. -/
theorem integral_entryEnvelope_pow_le [IsProbabilityMeasure μ] (N q : ℕ) (hN : 0 < N) :
    (∫ ω, W.entryEnvelope N ω ^ q ∂μ) ≤
      ((k : ℝ)+1)^q * (1+(k : ℝ)*W.entryMomentConstant q) * (N : ℝ)^(2*(q+1)) := by
  have hM := W.entryMomentConstant_nonneg q
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : 1 ≤ Real.sqrt (N : ℝ) := by
    simpa using Real.sqrt_le_sqrt hN1
  have hs0 : 0 ≤ (Real.sqrt (N : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hs1 : (Real.sqrt (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq
  have hm (a : EntryIndex k N) :
      (∫ ω, ‖W.entryTuple N ω a‖ ^ q ∂μ) ≤ W.entryMomentConstant q := by
    apply (W.scaled_entry_moment_le q N hN a.1 a.2.1.1 a.2.1.2).trans
    exact mul_le_of_le_one_left (W.entryMomentConstant_nonneg q) (pow_le_one₀ hs0 hs1)
  have hb := integral_entryNormEnvelope_pow_le (W.entryTuple N) (W.measurable_entryTuple N)
    (fun a q => W.moment_integrable N a.1 a.2.1.1 a.2.1.2 q) q
    (W.entryMomentConstant q) hm
  have hc : (Fintype.card (EntryIndex k N) : ℝ) ≤ (k : ℝ)*(N : ℝ)^2 := by
    exact_mod_cast card_entryIndex_le k N
  have hN2 : (1 : ℝ) ≤ (N : ℝ)^2 := one_le_pow₀ hN1
  have hbase : (Fintype.card (EntryIndex k N) : ℝ)+1 ≤ ((k : ℝ)+1)*(N : ℝ)^2 := by
    nlinarith
  have hlast : 1+(Fintype.card (EntryIndex k N) : ℝ)*W.entryMomentConstant q ≤
      (1+(k : ℝ)*W.entryMomentConstant q)*(N : ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hc (W.entryMomentConstant_nonneg q)]
  apply hb.trans
  calc
    _ ≤ (((k : ℝ)+1)*(N : ℝ)^2)^q *
        ((1+(k : ℝ)*W.entryMomentConstant q)*(N : ℝ)^2) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hbase q) hlast
        (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, show 2*(q+1)=2*q+2 by omega, pow_add]; ring

end WignerInput

end PolynomialWigner
