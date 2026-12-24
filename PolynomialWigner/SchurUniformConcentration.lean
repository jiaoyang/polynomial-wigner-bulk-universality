import PolynomialWigner.SchurHighMomentConcentration
import PolynomialWigner.UniformHighMomentEvents

/-! A single overwhelming-probability event for actual Schur fluctuations
on every polynomial-size family of rows and spectral parameters. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem coefficientSquareSum_nonneg (A : Matrix ι ι ℂ) : 0 ≤ coefficientSquareSum A :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- A zero coefficient square sum forces every coefficient to vanish. -/
theorem coefficientSquareSum_eq_zero_iff (A : Matrix ι ι ℂ) : coefficientSquareSum A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hij : ‖A i j‖ ^ 2 ≤ coefficientSquareSum A :=
      (Finset.single_le_sum (fun b _ => sq_nonneg ‖A i b‖) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg ‖A a b‖)) (Finset.mem_univ i))
    rw [h] at hij
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A i j)])
  · rintro rfl
    simp [coefficientSquareSum]

theorem quadraticKernel_eq_zero_of_zero_energy (v : ℝ) (x : ι → ℂ) (A : Matrix ι ι ℂ)
    (hA : coefficientSquareSum A = 0) : quadraticKernel v x A = 0 := by
  rw [(coefficientSquareSum_eq_zero_iff A).mp hA]
  simp [quadraticKernel,Matrix.trace]

/-- Removing the normalization gives exactly the realized coefficient scale,
including the zero coefficient case. -/
theorem norm_quadraticKernel_eq_scale_normalized (n : ℕ) (hn : 0 < n) (v : ℝ)
    (x : ι → ℂ) (A : Matrix ι ι ℂ) :
    ‖quadraticKernel v x A‖ = Real.sqrt (coefficientSquareSum A) / (n : ℝ) *
      ‖normalizedQuadraticKernel n v x A‖ := by
  by_cases hA : coefficientSquareSum A = 0
  · simp [hA,quadraticKernel_eq_zero_of_zero_energy v x A hA]
  have hR : 0 < Real.sqrt (coefficientSquareSum A) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (coefficientSquareSum_nonneg A) (Ne.symm hA))
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [normalizedQuadraticKernel,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hR]
  field_simp
  ring

namespace WignerInput
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- Exact denormalization of the actual random Schur source. -/
theorem minorSelfEnergyFluctuation_norm_eq_scale {N : ℕ} (L : Pencil k d) (z : ℂ)
    (i : Fin (N+1)) (α γ : Fin (d+1)) (ω : Ω) :
    ‖W.minorSelfEnergyFluctuation L z i ω α γ‖ =
      Real.sqrt (W.minorSelfEnergyCoefficientEnergy L z i α γ ω) / ((N+1 : ℕ) : ℝ) *
        ‖W.normalizedMinorSelfEnergyFluctuation L z i α γ ω‖ := by
  rw [W.minorSelfEnergyFluctuation_entry,W.normalizedMinorSelfEnergyFluctuation_eq_kernel]
  exact norm_quadraticKernel_eq_scale_normalized (N+1) (Nat.succ_pos _) _ _ _

/-- A proved simultaneous concentration event for actual minor Schur sources.
The spectral grid, row, and internal matrix entries can all vary with N; only
the number of requested observations has to grow polynomially. -/
theorem minorSelfEnergyFluctuation_uniform_event
    (L : Pencil k d) (τ : ℕ → Type*) [∀ N, Fintype (τ N)]
    (z : (N : ℕ) → τ N → ℂ) (i : (N : ℕ) → τ N → Fin (N+1))
    (α γ : (N : ℕ) → τ N → Fin (d+1))
    (b : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hcard : ∀ᶠ N in atTop, (Fintype.card (τ N) : ℝ) ≤ K * (N : ℝ) ^ b)
    (ε D : ℝ) (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop,
      μ {ω | ∃ a : τ N,
        (N : ℝ) ^ ε * Real.sqrt (W.minorSelfEnergyCoefficientEnergy L (z N a) (i N a) (α N a) (γ N a) ω) /
          ((N+1 : ℕ) : ℝ) < ‖W.minorSelfEnergyFluctuation L (z N a) (i N a) ω (α N a) (γ N a)‖} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
  have h := uniform_high_moment_event τ
    (fun N a ω => ‖W.normalizedMinorSelfEnergyFluctuation L (z N a) (i N a) (α N a) (γ N a) ω‖)
    b K hK hcard (by
      intro q
      refine ⟨W.quadraticHighMomentConstant q,W.quadraticHighMomentConstant_nonneg q,?_⟩
      exact Filter.Eventually.of_forall (fun N a => by
        simpa only [abs_of_nonneg (norm_nonneg _),two_mul] using
          W.normalizedMinorSelfEnergyFluctuation_high_moment q L (z N a) (i N a) (α N a) (γ N a)))
    ε D hε hD
  filter_upwards [h] with N hN
  apply (measure_mono ?_).trans hN
  rintro ω ⟨a,ha⟩
  refine ⟨a,?_⟩
  rw [abs_of_nonneg (norm_nonneg _)]
  rw [W.minorSelfEnergyFluctuation_norm_eq_scale] at ha
  have he : (N : ℝ) ^ ε *
      Real.sqrt (W.minorSelfEnergyCoefficientEnergy L (z N a) (i N a) (α N a) (γ N a) ω) /
      ((N+1 : ℕ) : ℝ) =
      (Real.sqrt (W.minorSelfEnergyCoefficientEnergy L (z N a) (i N a) (α N a) (γ N a) ω) /
      ((N+1 : ℕ) : ℝ)) * (N : ℝ) ^ ε := by ring
  rw [he] at ha
  exact lt_of_mul_lt_mul_left ha (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))

end WignerInput
end PolynomialWigner
