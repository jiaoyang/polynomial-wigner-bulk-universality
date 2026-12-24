import PolynomialWigner.LoopEquations
import PolynomialWigner.FactorialAlgebra
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Tensor approximation for compactly supported factorial tests

Stone–Weierstrass supplies the approximation by separated coordinate functions.
A common one-dimensional cutoff turns every factor into a compactly supported
factor without losing uniform approximation or a common support box.
-/
noncomputable section
open scoped BigOperators Topology CompactlySupported
open MeasureTheory Filter

namespace PolynomialWigner

theorem vagueLawConverges_factorial_tensorSpan {k β Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ : ℝ) (Ξ : ScaledProcess L E σ)
    (target : TargetProcess) (hw : VagueLawConverges μ Ξ.configuration target.law)
    (hc : UniformCountMoments μ Ξ.configuration) {q : ℕ}
    {φ : C((Fin q → ℝ), ℝ)} (hφ : φ ∈ compactTensorSpan q) :
    Tendsto (fun N => ∫ ω, factorialStatistic (scaledParticles L E σ N ω) φ ∂μ)
      atTop (𝓝 (target.factorialExpectation q φ)) := by
  have hxm (N i) : Measurable (fun ω => scaledParticles L E σ N ω i) :=
    measurable_const.mul ((L.measurable_eigenvalue N i).sub_const E)
  have hi (N) (f : C((Fin q → ℝ), ℝ)) (hf : HasCompactSupport f) :=
    integrable_factorialStatistic_of_compactSupport μ (scaledParticles L E σ N) (hxm N) f hf
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨f, rfl⟩ := hφ
    exact vagueLawConverges_factorial_tensor L E σ Ξ target hw hc f
  | zero =>
    have hz (N ω) : factorialStatistic (scaledParticles L E σ N ω)
        (0 : C((Fin q → ℝ), ℝ)) = 0 := factorialStatistic_zero _
    simp only [hz, integral_zero]
    have ht : target.factorialExpectation q (0 : C((Fin q → ℝ), ℝ)) = 0 := by
      simp [TargetProcess.factorialExpectation]
    rw [ht]
    exact tendsto_const_nhds
  | add φ ψ hφ hψ ihφ ihψ =>
    have hsφ := (compactTensorSpan_continuous_observable hφ).1
    have hsψ := (compactTensorSpan_continuous_observable hψ).1
    have hsum (N) :
        (∫ ω, factorialStatistic (scaledParticles L E σ N ω) (φ + ψ) ∂μ) =
        (∫ ω, factorialStatistic (scaledParticles L E σ N ω) φ ∂μ) +
        (∫ ω, factorialStatistic (scaledParticles L E σ N ω) ψ ∂μ) := by
      change (∫ ω, factorialStatistic (scaledParticles L E σ N ω)
        (fun y => φ y + ψ y) ∂μ) = _
      simp_rw [factorialStatistic_add]
      exact integral_add (hi N φ hsφ) (hi N ψ hsψ)
    simpa only [hsum, target.factorialExpectation_add φ ψ hsφ hsψ] using ihφ.add ihψ
  | smul r φ hφ ih =>
    have hmul (N) :
        (∫ ω, factorialStatistic (scaledParticles L E σ N ω) (r • φ) ∂μ) =
        r * (∫ ω, factorialStatistic (scaledParticles L E σ N ω) φ ∂μ) := by
      change (∫ ω, factorialStatistic (scaledParticles L E σ N ω)
        (fun y => r * φ y) ∂μ) = _
      simp_rw [factorialStatistic_smul, integral_const_mul]
    simpa only [hmul, target.factorialExpectation_smul] using ih.const_mul r

theorem vagueLawConverges_factorial_compact {k β Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ : ℝ) (Ξ : ScaledProcess L E σ)
    (target : TargetProcess) (hw : VagueLawConverges μ Ξ.configuration target.law)
    (hc : UniformCountMoments μ Ξ.configuration) {q : ℕ}
    (φ : C((Fin q → ℝ), ℝ)) (hφ : HasCompactSupport φ) :
    Tendsto (fun N => ∫ ω, factorialStatistic (scaledParticles L E σ N ω) φ ∂μ)
      atTop (𝓝 (target.factorialExpectation q φ)) := by
  obtain ⟨R, hR, hsφ, happrox⟩ := exists_compactTensorSpan_uniform_approx φ hφ
  obtain ⟨M, hM⟩ := (hc (-R) R q).2
  let T := ∫ ξ, (ξ.measure (Set.Icc (-R) R)).toReal ^ q ∂target.law
  let B := max M 0 + |T| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hMB : M ≤ B := by dsimp [B]; linarith [le_max_left M 0, abs_nonneg T]
  have hTB : T ≤ B := by dsimp [B]; linarith [le_abs_self T, le_max_right M 0]
  have hxm (N i) : Measurable (fun ω => scaledParticles L E σ N ω i) :=
    measurable_const.mul ((L.measurable_eigenvalue N i).sub_const E)
  have hcount (N) :
      (∫ ω, particleCount (scaledParticles L E σ N ω) (-R) R ^ q ∂μ) ≤ M := by
    convert hM N using 1
    congr 1
    funext ω
    rw [Ξ.measure_eq, finite_dirac_count]
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε / (4 * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδB : δ * B = ε / 4 := by dsimp [δ]; field_simp; ring
  obtain ⟨ψ, hψ, ha, hsψ⟩ := happrox δ hδ
  have hψc := (compactTensorSpan_continuous_observable hψ).1
  have ha' (y) : |φ y - ψ y| ≤ δ := by rw [abs_sub_comm]; exact ha y
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (vagueLawConverges_factorial_tensorSpan L E σ Ξ target hw hc hψ)
      (ε / 2) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have hs := (abs_sub_integral_factorialStatistic_le μ (scaledParticles L E σ N)
    (hxm N) φ ψ hφ hψc (-R) R δ hδ.le ha' hsφ hsψ).trans
      (mul_le_mul_of_nonneg_left (hcount N) hδ.le)
  have hs' : |(∫ ω, factorialStatistic (scaledParticles L E σ N ω) φ ∂μ) -
      (∫ ω, factorialStatistic (scaledParticles L E σ N ω) ψ ∂μ)| ≤ ε / 4 := by
    apply hs.trans
    calc
      δ * M ≤ δ * B := mul_le_mul_of_nonneg_left hMB hδ.le
      _ = ε / 4 := hδB
  have ht := target.abs_sub_factorialExpectation_le φ ψ
    (target.integrable_factorialIntegral φ hφ) (target.integrable_factorialIntegral ψ hψc)
      (-R) R δ hδ.le ha' hsφ hsψ
  have ht' : |target.factorialExpectation q φ - target.factorialExpectation q ψ| ≤ ε / 4 := by
    apply ht.trans
    calc
      δ * T ≤ δ * B := mul_le_mul_of_nonneg_left hTB hδ.le
      _ = ε / 4 := hδB
  have hm := hN₀ N hN
  have htri := dist_triangle4
    (∫ ω, factorialStatistic (scaledParticles L E σ N ω) φ ∂μ)
    (∫ ω, factorialStatistic (scaledParticles L E σ N ω) ψ ∂μ)
    (target.factorialExpectation q ψ) (target.factorialExpectation q φ)
  simp only [Real.dist_eq] at hm htri ⊢
  rw [abs_sub_comm (target.factorialExpectation q ψ)] at htri
  linarith

theorem vagueLawConverges_correlationConverges {k β Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ : ℝ) (Ξ : ScaledProcess L E σ)
    (target : TargetProcess) (hw : VagueLawConverges μ Ξ.configuration target.law)
    (hc : UniformCountMoments μ Ξ.configuration) : CorrelationConverges L E σ target := by
  intro q φ hφ hs
  exact vagueLawConverges_factorial_compact L E σ Ξ target hw hc ⟨φ, hφ⟩ hs

end PolynomialWigner
