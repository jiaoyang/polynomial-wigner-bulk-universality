import PolynomialWigner.ActualTraceSizeMoments

/-! The exact high-moment energy identity for the genuine resolvent tests. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Listing the finite family in the actual smooth test gives precisely the
power of the article's trace-energy variable. -/
theorem actualHighMomentTest_ofFn {k d N n : ℕ} (P : Pencil k d)
    (T : Fin n → TwoResolventTraceData d) (m : ℕ) (i : Fin n)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    actualHighMomentTest P (T i) (List.ofFn T) m X =
      star ((T i).matrixValue P X) *
        ((regularTraceSize (fun j => (T j).matrixValue P X))^(2*m) : ℝ) := by
  have hZ : regularTraceSize (fun j => (T j).matrixValue P X)^2 =
      1+∑ j, ‖(T j).matrixValue P X‖^2 := Real.sq_sqrt (by positivity)
  simp only [actualHighMomentTest,List.map_ofFn,List.sum_ofFn]
  rw [show 2*m=2*m by rfl, pow_mul,hZ]
  simp

/-- Multiplying the genuine tests by their own traces and summing is exactly
(3.58), with no replacement of the observable by an abstract family. -/
theorem actualHighMomentTest_energy {k d N n : ℕ} (P : Pencil k d)
    (T : Fin n → TwoResolventTraceData d) (m : ℕ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    (∑ i, (T i).matrixValue P X * actualHighMomentTest P (T i) (List.ofFn T) m X) =
      ((regularTraceSize (fun j => (T j).matrixValue P X)^(2*m+2)-
        regularTraceSize (fun j => (T j).matrixValue P X)^(2*m) : ℝ) : ℂ) := by
  rw [←high_moment_energy_identity]
  simp only [actualHighMomentTest_ofFn,Complex.ofReal_sum,Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_assoc]
  congr 1
  simpa only [Complex.mul_conj,Complex.sq_norm,starRingEnd_apply] using
    Complex.mul_conj ((T i).matrixValue P X)

/-- The integrability of the exact energy test follows from the genuine
trace moments, already proved from Wigner moments and rough inverse growth. -/
theorem WignerInput.integrable_actualHighMomentEnergy
    {k d N n : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : Fin n → TwoResolventTraceData d) (m : ℕ)
    (hrough : ∀ i, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then (T i).zt else (T i).zs) (hermitianMatricesFromEntries z))⁻¹))
    (i : Fin n) :
    Integrable (fun ω => (T i).matrixValue P (fun r => W.X N r ω) *
      actualHighMomentTest P (T i) (List.ofFn T) m (fun r => W.X N r ω)) μ := by
  have hI : Integrable (fun ω =>
      regularTraceSize (fun j => (T j).matrixValue P (fun r => W.X N r ω))^(2*m+2)) μ := by
    simpa only [Real.rpow_natCast] using
      W.integrable_actualTraceSize_rpow P p hP T hrough (2*m+2 : ℕ) (by positivity)
  have hcont (j) := (T j).continuous_matrixValue_hermitian P p hP (N := N)
  have ht (j) : Measurable (fun ω => (T j).matrixValue P (fun r => W.X N r ω)) := by
    have hh := (hcont j).measurable.comp (W.measurable_entryTuple N)
    have he : (fun ω => (T j).matrixValue P (fun r => W.X N r ω)) =
        (fun ω => (T j).matrixValue P (hermitianMatricesFromEntries (W.entryTuple N ω))) := by
      funext ω
      exact congrArg ((T j).matrixValue P) (W.hermitianMatricesFromEntries_entryTuple N ω).symm
    rw [he]
    exact hh
  have hZ : Measurable (fun ω => regularTraceSize
      (fun j => (T j).matrixValue P (fun r => W.X N r ω))) :=
    measurable_regularTraceSize (fun ω j => (T j).matrixValue P (fun r => W.X N r ω))
      (measurable_pi_lambda _ ht)
  have hpow : Measurable (fun ω => ((regularTraceSize
      (fun j => (T j).matrixValue P (fun r => W.X N r ω)))^(2*m) : ℝ)) := hZ.pow_const _
  have hcast := Complex.measurable_ofReal.comp hpow
  have hstar : Measurable (fun ω => star ((T i).matrixValue P (fun r => W.X N r ω))) :=
    Complex.continuous_conj.measurable.comp (ht i)
  apply hI.mono'
  · simp_rw [actualHighMomentTest_ofFn]
    exact ((ht i).mul (hstar.mul hcast)).aestronglyMeasurable
  · apply ae_of_all
    intro ω
    rw [norm_mul,actualHighMomentTest_ofFn,Complex.ofReal_pow]
    apply (mul_le_mul (norm_le_regularTraceSize (fun j => (T j).matrixValue P (fun r => W.X N r ω)) i)
      (norm_high_moment_test_le (fun j => (T j).matrixValue P (fun r => W.X N r ω)) m i) (norm_nonneg _) (zero_le_one.trans (one_le_regularTraceSize _))).trans_eq
    rw [←pow_succ']

/-- Taking expectation in the exact energy identity is justified by the
proved polynomial moments; all summands are the actual differentiated tests. -/
theorem WignerInput.integral_actualHighMomentTest_energy
    {k d N n : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : Fin n → TwoResolventTraceData d) (m : ℕ)
    (hrough : ∀ i, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then (T i).zt else (T i).zs) (hermitianMatricesFromEntries z))⁻¹)) :
    (∑ i, ∫ ω, (T i).matrixValue P (fun r => W.X N r ω) *
      actualHighMomentTest P (T i) (List.ofFn T) m (fun r => W.X N r ω) ∂μ) =
      (((∫ ω, regularTraceSize (fun j => (T j).matrixValue P (fun r => W.X N r ω))^(2*m+2) ∂μ)-
        (∫ ω, regularTraceSize (fun j => (T j).matrixValue P (fun r => W.X N r ω))^(2*m) ∂μ) : ℝ) : ℂ) := by
  rw [←integral_finset_sum _ (fun i _ => W.integrable_actualHighMomentEnergy P p hP T m hrough i)]
  simp_rw [actualHighMomentTest_energy]
  have hI (q : ℕ) : Integrable (fun ω =>
      regularTraceSize (fun j => (T j).matrixValue P (fun r => W.X N r ω))^q) μ := by
    simpa only [Real.rpow_natCast] using
      W.integrable_actualTraceSize_rpow P p hP T hrough q (by positivity)
  rw [integral_complex_ofReal,integral_sub (hI _) (hI _)]

end PolynomialWigner
