import PolynomialWigner.EntryConditioning

/-! The first cumulant coefficients are the actual coordinate covariances. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner

@[simp] theorem bivariateCumulant_zero (m d : (ℕ × ℕ) → ℂ) :
    bivariateCumulant m d (0,0) = d (0,0) := by
  rw [bivariateCumulant]
  simp

theorem bivariateCumulant_one_zero (m d : (ℕ × ℕ) → ℂ) :
    bivariateCumulant m d (1,0) = d (1,0) - d (0,0) * m (1,0) := by
  rw [bivariateCumulant_rec]
  norm_num [cumulantRectangle,bivariateChoose,Finset.sum_range_succ]
  exact Or.inl (bivariateCumulant_zero m d)

theorem bivariateCumulant_zero_one (m d : (ℕ × ℕ) → ℂ) :
    bivariateCumulant m d (0,1) = d (0,1) - d (0,0) * m (0,1) := by
  rw [bivariateCumulant_rec]
  norm_num [cumulantRectangle,bivariateChoose,Finset.sum_range_succ]
  exact Or.inl (bivariateCumulant_zero m d)

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

theorem complexEntryCoordinate_mean_zero (c : Bool) (N : ℕ) (r : Fin k) (i j : Fin N) :
    (∫ ω, W.complexEntryCoordinate c N r i j ω ∂μ) = 0 := by
  unfold complexEntryCoordinate
  rw [integral_complex_ofReal, W.coordinate_mean_eq_zero]
  rfl

/-- Conditioning keeps every cumulant coefficient equal to the one computed
under the original ensemble law. -/
theorem entryCumulantCoefficient_eq_original (N : ℕ) (a : EntryIndex k N) (c₀ : Bool)
    (q : ℕ × ℕ) :
    W.entryCumulantCoefficient N a c₀ q =
      bivariateCumulant
        (bivariateMoment μ (W.complexEntryCoordinate false N a.1 a.2.1.1 a.2.1.2)
          (W.complexEntryCoordinate true N a.1 a.2.1.1 a.2.1.2))
        (distinguishedBivariateMoment μ (W.complexEntryCoordinate c₀ N a.1 a.2.1.1 a.2.1.2)
          (W.complexEntryCoordinate false N a.1 a.2.1.1 a.2.1.2)
          (W.complexEntryCoordinate true N a.1 a.2.1.1 a.2.1.2)) q /
            ((q.1.factorial : ℂ) * (q.2.factorial : ℂ)) := by
  unfold entryCumulantCoefficient
  congr 1
  exact bivariateCumulant_map μ (fun ω => W.entryTuple N ω a)
    (W.measurable_entry N a.1 a.2.1.1 a.2.1.2)
    (fun z => (z.re : ℂ)) (fun z => (z.im : ℂ)) (fun z => (entryCoordinate c₀ z : ℂ))
    (Complex.measurable_ofReal.comp Complex.continuous_re.measurable)
    (Complex.measurable_ofReal.comp Complex.continuous_im.measurable)
    (Complex.measurable_ofReal.comp (measurable_entryCoordinate c₀)) q

/-- The order-one cumulant vanishes by the actual Wigner centering assumption. -/
@[simp] theorem entryCumulantCoefficient_zero (N : ℕ) (a : EntryIndex k N) (c₀ : Bool) :
    W.entryCumulantCoefficient N a c₀ (0,0) = 0 := by
  rw [W.entryCumulantCoefficient_eq_original, bivariateCumulant_zero]
  simp only [distinguishedBivariateMoment,pow_zero,one_mul,mul_one]
  rw [W.complexEntryCoordinate_mean_zero]
  simp

/-- The first real-coordinate derivative has the true scalar covariance as
its coefficient, including within a dependent complex entry block. -/
theorem entryCumulantCoefficient_one_zero (N : ℕ) (a : EntryIndex k N) (c₀ : Bool) :
    W.entryCumulantCoefficient N a c₀ (1,0) =
      (∫ ω, entryCoordinate c₀ (W.entryTuple N ω a) * (W.entryTuple N ω a).re ∂μ : ℝ) := by
  rw [W.entryCumulantCoefficient_eq_original, bivariateCumulant_one_zero]
  simp only [distinguishedBivariateMoment,pow_zero,pow_one,one_mul,mul_one,
    W.complexEntryCoordinate_mean_zero,zero_mul,sub_zero,Nat.factorial_one,Nat.factorial_zero,
    Nat.cast_one,div_one]
  simp only [complexEntryCoordinate,entryCoordinate,Bool.false_eq_true,↓reduceIte]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  rfl

/-- The first imaginary-coordinate derivative has the true scalar covariance. -/
theorem entryCumulantCoefficient_zero_one (N : ℕ) (a : EntryIndex k N) (c₀ : Bool) :
    W.entryCumulantCoefficient N a c₀ (0,1) =
      (∫ ω, entryCoordinate c₀ (W.entryTuple N ω a) * (W.entryTuple N ω a).im ∂μ : ℝ) := by
  rw [W.entryCumulantCoefficient_eq_original, bivariateCumulant_zero_one]
  simp only [distinguishedBivariateMoment,pow_zero,pow_one,one_mul,mul_one,
    W.complexEntryCoordinate_mean_zero,zero_mul,sub_zero,Nat.factorial_one,Nat.factorial_zero,
    Nat.cast_one,div_one]
  simp only [complexEntryCoordinate,entryCoordinate,↓reduceIte]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  rfl

/-- In the complex class the two second-cumulant coefficients are exactly
`1/(2N)` on the matching coordinate and zero on the other coordinate. -/
theorem entryCumulantCoefficient_complex (hβ : β = .two) (N : ℕ) (hN : 0 < N)
    (a : EntryIndex k N) (ha : a.2.1.1 < a.2.1.2) (c₀ : Bool) :
    W.entryCumulantCoefficient N a c₀ (1,0) =
        (if c₀ then 0 else ((N : ℝ)⁻¹ / 2 : ℂ)) ∧
    W.entryCumulantCoefficient N a c₀ (0,1) =
        (if c₀ then ((N : ℝ)⁻¹ / 2 : ℂ) else 0) := by
  have hv := W.complex_coordinate_variances hβ N hN a.1 a.2.1.1 a.2.1.2 ha
  rw [W.entryCumulantCoefficient_one_zero,W.entryCumulantCoefficient_zero_one]
  cases c₀
  · constructor
    · simpa [entryCoordinate,entryTuple,pow_two] using congrArg Complex.ofReal hv.1
    · simpa [entryCoordinate,entryTuple] using congrArg Complex.ofReal hv.2.2
  · constructor
    · simpa [entryCoordinate,entryTuple,mul_comm] using congrArg Complex.ofReal hv.2.2
    · simpa [entryCoordinate,entryTuple,pow_two] using congrArg Complex.ofReal hv.2.1

/-- In the real class the only nonzero second cumulant is the real-real
coefficient, equal to `1/N`. -/
theorem entryCumulantCoefficient_real (hβ : β = .one) (N : ℕ) (hN : 0 < N)
    (a : EntryIndex k N) (ha : a.2.1.1 < a.2.1.2) (c₀ : Bool) :
    W.entryCumulantCoefficient N a c₀ (1,0) =
        (if c₀ then 0 else ((N : ℝ)⁻¹ : ℂ)) ∧
    W.entryCumulantCoefficient N a c₀ (0,1) = 0 := by
  have hv := W.real_coordinate_variances hβ N hN a.1 a.2.1.1 a.2.1.2 ha
  rw [W.entryCumulantCoefficient_one_zero,W.entryCumulantCoefficient_zero_one]
  cases c₀
  · constructor
    · simpa [entryCoordinate,entryTuple,pow_two] using congrArg Complex.ofReal hv.1
    · simpa [entryCoordinate,entryTuple] using congrArg Complex.ofReal hv.2.2
  · constructor
    · simpa [entryCoordinate,entryTuple,mul_comm] using congrArg Complex.ofReal hv.2.2
    · simpa [entryCoordinate,entryTuple,pow_two] using congrArg Complex.ofReal hv.2.1

/-- Diagonal blocks have only the real coefficient; its value is the actual
variance profile already used by the deterministic covariance correction. -/
theorem entryCumulantCoefficient_diagonal (N : ℕ) (hN : 0 < N)
    (r : Fin k) (i : Fin N) (c₀ : Bool) :
    W.entryCumulantCoefficient N (r,⟨(i,i),le_rfl⟩) c₀ (1,0) =
        (if c₀ then 0 else (W.diagonalVarianceProfile N r i / N : ℂ)) ∧
    W.entryCumulantCoefficient N (r,⟨(i,i),le_rfl⟩) c₀ (0,1) = 0 := by
  rw [W.entryCumulantCoefficient_one_zero,W.entryCumulantCoefficient_zero_one]
  constructor
  · cases c₀
    · simpa [entryCoordinate,entryTuple,pow_two] using
        congrArg Complex.ofReal (W.diagonal_coordinate_variance N hN r i)
    · simp [entryCoordinate,entryTuple,W.diagonal_im_eq_zero]
  · simp [entryTuple,W.diagonal_im_eq_zero]

/-- Removing the zero-order term gives precisely the centered convention
used by the article's sum starting at cumulant order two. -/
theorem centered_entry_cumulant_sum (N : ℕ) (a : EntryIndex k N) (c₀ : Bool)
    (L : ℕ) (V : (ℕ × ℕ) → ℂ) :
    (∑ q ∈ (cumulantTotalOrders L).erase (0,0), W.entryCumulantCoefficient N a c₀ q * V q) =
      ∑ q ∈ cumulantTotalOrders L, W.entryCumulantCoefficient N a c₀ q * V q := by
  apply Finset.sum_erase
  rw [W.entryCumulantCoefficient_zero,zero_mul]

end WignerInput
end PolynomialWigner
