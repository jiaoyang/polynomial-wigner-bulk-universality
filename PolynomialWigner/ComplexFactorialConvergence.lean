import PolynomialWigner.FactorialTopology
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Complex compact tests for factorial correlation convergence

The finite statistic retains injective particle labels, including when particle
locations coincide. The target statistic restricts the product counting measure
to distinct locations. Both complex integrals are genuinely integrable, and the
real correlation theorem implies its complex-valued version.
-/

noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter

namespace PolynomialWigner

private theorem complex_integral_re {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ := by
  simpa only [RCLike.re_to_complex] using (integral_re hf).symm

private theorem complex_integral_im {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).im = ∫ x, (f x).im ∂μ := by
  simpa only [RCLike.im_to_complex] using (integral_im hf).symm

/-- The complex ordered factorial statistic over distinct particle labels. -/
def complexFactorialStatistic {N q : ℕ} (x : Fin N → ℝ)
    (φ : (Fin q → ℝ) → ℂ) : ℂ :=
  ∑ a : Fin q → Fin N, if Function.Injective a then φ (fun j => x (a j)) else 0

/-- The complex factorial integral over distinct locations. -/
def complexFactorialIntegral {q : ℕ} (φ : (Fin q → ℝ) → ℂ)
    (ξ : LocalCountingMeasure) : ℂ :=
  ∫ y : Fin q → ℝ, if Function.Injective y then φ y else 0
    ∂Measure.pi (fun _ : Fin q => ξ.measure)

/-- Complex-valued factorial expectations of the simple target process. -/
def TargetProcess.complexFactorialExpectation (target : TargetProcess) (q : ℕ)
    (φ : (Fin q → ℝ) → ℂ) : ℂ :=
  ∫ ξ, complexFactorialIntegral φ ξ ∂target.law

private def reTest {q : ℕ} (φ : C((Fin q → ℝ), ℂ)) : C((Fin q → ℝ), ℝ) :=
  ⟨fun y => (φ y).re, Complex.continuous_re.comp φ.continuous⟩

private def imTest {q : ℕ} (φ : C((Fin q → ℝ), ℂ)) : C((Fin q → ℝ), ℝ) :=
  ⟨fun y => (φ y).im, Complex.continuous_im.comp φ.continuous⟩

private theorem reTest_support {q : ℕ} (φ : C((Fin q → ℝ), ℂ))
    (hs : HasCompactSupport φ) : HasCompactSupport (reTest φ) :=
  hs.comp_left (g := Complex.re) rfl

private theorem imTest_support {q : ℕ} (φ : C((Fin q → ℝ), ℂ))
    (hs : HasCompactSupport φ) : HasCompactSupport (imTest φ) :=
  hs.comp_left (g := Complex.im) rfl

@[simp] theorem complexFactorialStatistic_re {N q : ℕ} (x : Fin N → ℝ)
    (φ : (Fin q → ℝ) → ℂ) :
    (complexFactorialStatistic x φ).re = factorialStatistic x (fun y => (φ y).re) := by
  classical
  simp only [complexFactorialStatistic, factorialStatistic, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> rfl

@[simp] theorem complexFactorialStatistic_im {N q : ℕ} (x : Fin N → ℝ)
    (φ : (Fin q → ℝ) → ℂ) :
    (complexFactorialStatistic x φ).im = factorialStatistic x (fun y => (φ y).im) := by
  classical
  simp only [complexFactorialStatistic, factorialStatistic, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> rfl

theorem complexFactorialStatistic_eq_re_add_im {N q : ℕ} (x : Fin N → ℝ)
    (φ : (Fin q → ℝ) → ℂ) :
    complexFactorialStatistic x φ =
      (factorialStatistic x (fun y => (φ y).re) : ℂ) +
      (factorialStatistic x (fun y => (φ y).im) : ℂ) * Complex.I := by
  rw [← complexFactorialStatistic_re, ← complexFactorialStatistic_im, Complex.re_add_im]

/-- No location simplicity assumption is needed for finite-particle integrability. -/
theorem integrable_complexFactorialStatistic_of_compactSupport {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {N q : ℕ}
    (x : Ω → Fin N → ℝ) (hx : ∀ i, Measurable (fun ω => x ω i))
    (φ : C((Fin q → ℝ), ℂ)) (hs : HasCompactSupport φ) :
    Integrable (fun ω => complexFactorialStatistic (x ω) φ) μ := by
  have hr := integrable_factorialStatistic_of_compactSupport μ x hx
    (reTest φ) (reTest_support φ hs)
  have hi := integrable_factorialStatistic_of_compactSupport μ x hx
    (imTest φ) (imTest_support φ hs)
  convert hr.ofReal.add (hi.ofReal.mul_const Complex.I) using 1
  funext ω
  exact complexFactorialStatistic_eq_re_add_im (x ω) φ

/-- The inner product-measure integral is integrable on every simple configuration. -/
theorem LocalCountingMeasure.integrable_complexFactorial_of_compactSupport
    (ξ : LocalCountingMeasure) (hsimple : ∀ x, ξ.measure {x} ≤ 1) {q : ℕ}
    (φ : C((Fin q → ℝ), ℂ)) (hs : HasCompactSupport φ) :
    Integrable (fun y : Fin q → ℝ => if Function.Injective y then φ y else 0)
      (Measure.pi (fun _ : Fin q => ξ.measure)) := by
  classical
  have hr := ξ.integrable_factorial_of_compactSupport hsimple
    (reTest φ) (reTest_support φ hs)
  have hi := ξ.integrable_factorial_of_compactSupport hsimple
    (imTest φ) (imTest_support φ hs)
  convert hr.ofReal.add (hi.ofReal.mul_const Complex.I) using 1
  funext y
  change (if Function.Injective y then φ y else 0) =
    ((if Function.Injective y then (φ y).re else 0 : ℝ) : ℂ) +
    ((if Function.Injective y then (φ y).im else 0 : ℝ) : ℂ) * Complex.I
  split_ifs <;> simp

theorem complexFactorialIntegral_re {q : ℕ} (φ : C((Fin q → ℝ), ℂ))
    (hs : HasCompactSupport φ) (ξ : LocalCountingMeasure)
    (hξ : ∀ x, ξ.measure {x} ≤ 1) :
    (complexFactorialIntegral φ ξ).re = factorialIntegral (fun y => (φ y).re) ξ := by
  classical
  rw [complexFactorialIntegral, complex_integral_re
    ((_root_.PolynomialWigner.LocalCountingMeasure.integrable_complexFactorial_of_compactSupport ξ) hξ φ hs)]
  unfold factorialIntegral
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp; split_ifs <;> rfl

theorem complexFactorialIntegral_im {q : ℕ} (φ : C((Fin q → ℝ), ℂ))
    (hs : HasCompactSupport φ) (ξ : LocalCountingMeasure)
    (hξ : ∀ x, ξ.measure {x} ≤ 1) :
    (complexFactorialIntegral φ ξ).im = factorialIntegral (fun y => (φ y).im) ξ := by
  classical
  rw [complexFactorialIntegral, complex_integral_im
    ((_root_.PolynomialWigner.LocalCountingMeasure.integrable_complexFactorial_of_compactSupport ξ) hξ φ hs)]
  unfold factorialIntegral
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp; split_ifs <;> rfl

/-- Genuine outer integrability follows from the already proved target count moments. -/
theorem TargetProcess.integrable_complexFactorialIntegral (target : TargetProcess)
    {q : ℕ} (φ : C((Fin q → ℝ), ℂ)) (hs : HasCompactSupport φ) :
    Integrable (complexFactorialIntegral φ) target.law := by
  have hr := target.integrable_factorialIntegral (reTest φ) (reTest_support φ hs)
  have hi := target.integrable_factorialIntegral (imTest φ) (imTest_support φ hs)
  apply (hr.ofReal.add (hi.ofReal.mul_const Complex.I)).congr
  filter_upwards [target.simple] with ξ hξ
  change (factorialIntegral (fun y => (φ y).re) ξ : ℂ) +
    (factorialIntegral (fun y => (φ y).im) ξ : ℂ) * Complex.I = _
  rw [← complexFactorialIntegral_re φ hs ξ hξ,
    ← complexFactorialIntegral_im φ hs ξ hξ, Complex.re_add_im]

theorem TargetProcess.complexFactorialExpectation_re (target : TargetProcess)
    {q : ℕ} (φ : C((Fin q → ℝ), ℂ)) (hs : HasCompactSupport φ) :
    ((_root_.PolynomialWigner.TargetProcess.complexFactorialExpectation target) q φ).re =
      target.factorialExpectation q (fun y => (φ y).re) := by
  rw [TargetProcess.complexFactorialExpectation, complex_integral_re
    ((_root_.PolynomialWigner.TargetProcess.integrable_complexFactorialIntegral target) φ hs)]
  apply integral_congr_ae
  filter_upwards [target.simple] with ξ hξ
  exact complexFactorialIntegral_re φ hs ξ hξ

theorem TargetProcess.complexFactorialExpectation_im (target : TargetProcess)
    {q : ℕ} (φ : C((Fin q → ℝ), ℂ)) (hs : HasCompactSupport φ) :
    ((_root_.PolynomialWigner.TargetProcess.complexFactorialExpectation target) q φ).im =
      target.factorialExpectation q (fun y => (φ y).im) := by
  rw [TargetProcess.complexFactorialExpectation, complex_integral_im
    ((_root_.PolynomialWigner.TargetProcess.integrable_complexFactorialIntegral target) φ hs)]
  apply integral_congr_ae
  filter_upwards [target.simple] with ξ hξ
  exact complexFactorialIntegral_im φ hs ξ hξ

/-- Correlation convergence for arbitrary complex continuous compactly supported tests. -/
def ComplexCorrelationConverges {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ : ℝ) (target : TargetProcess) : Prop :=
  ∀ q : ℕ, ∀ φ : (Fin q → ℝ) → ℂ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun N => ∫ ω, complexFactorialStatistic (scaledParticles L E σ N ω) φ ∂μ)
      atTop (𝓝 ((_root_.PolynomialWigner.TargetProcess.complexFactorialExpectation target) q φ))

/-- The real theorem already determines every complex compact test, without additional
moment, measurability, or finite-configuration assumptions. -/
theorem CorrelationConverges.complex {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    {L : SpectralRealization W p} {E σ : ℝ} {target : TargetProcess}
    (h : CorrelationConverges L E σ target) : ComplexCorrelationConverges L E σ target := by
  intro q φ hφ hs
  let f : C((Fin q → ℝ), ℂ) := ⟨φ, hφ⟩
  have hr := h q (reTest f) (reTest f).continuous (reTest_support f hs)
  have hi := h q (imTest f) (imTest f).continuous (imTest_support f hs)
  have hfi (N : ℕ) := integrable_complexFactorialStatistic_of_compactSupport μ
    (scaledParticles L E σ N)
      (fun i => measurable_const.mul ((L.measurable_eigenvalue N i).sub_const E)) f hs
  change ∀ N, Integrable (fun ω => complexFactorialStatistic (scaledParticles L E σ N ω) φ) μ at hfi
  have hsource (N : ℕ) : (∫ ω, complexFactorialStatistic (scaledParticles L E σ N ω) φ ∂μ) =
      (∫ ω, factorialStatistic (scaledParticles L E σ N ω) (reTest f) ∂μ : ℝ) +
      (∫ ω, factorialStatistic (scaledParticles L E σ N ω) (imTest f) ∂μ : ℝ) *
        (Complex.I : ℂ) := by
    apply Complex.ext
    · rw [complex_integral_re (hfi N)]
      simp [reTest, f]
    · rw [complex_integral_im (hfi N)]
      simp [imTest, f]
  have htarget : (_root_.PolynomialWigner.TargetProcess.complexFactorialExpectation target) q φ =
      (target.factorialExpectation q (reTest f) : ℂ) +
      (target.factorialExpectation q (imTest f) : ℂ) * Complex.I := by
    change (_root_.PolynomialWigner.TargetProcess.complexFactorialExpectation target) q f =
      (target.factorialExpectation q (fun y => (f y).re) : ℂ) +
      (target.factorialExpectation q (fun y => (f y).im) : ℂ) * Complex.I
    rw [← (_root_.PolynomialWigner.TargetProcess.complexFactorialExpectation_re target) f hs,
      ← (_root_.PolynomialWigner.TargetProcess.complexFactorialExpectation_im target) f hs, Complex.re_add_im]
  simpa only [← hsource, ← htarget] using hr.ofReal.add (hi.ofReal.mul_const Complex.I)

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  LocalCountingMeasure.integrable_complexFactorial_of_compactSupport
  TargetProcess.complexFactorialExpectation
  TargetProcess.complexFactorialExpectation_im
  TargetProcess.complexFactorialExpectation_re
  TargetProcess.integrable_complexFactorialIntegral)
end BourgadeHuang
