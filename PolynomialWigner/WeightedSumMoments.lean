import PolynomialWigner.IndependentLinearHighMoments
import Mathlib.Analysis.MeanInequalitiesPow

/-! Weighted Jensen bounds for sums of nonnegative random variables. These
retain row square sums in the bilinear concentration argument. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Moment bounds at weights w_i imply the same moment bound at their sum.
No independence between the summands is needed. -/
theorem integral_pow_sum_nonneg_le (q : ℕ) (hq : 0 < q)
    (f : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (hpos : ∀ i ω, 0 ≤ f i ω)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hzero : ∀ i, w i = 0 → ∀ ω, f i ω = 0)
    (hInt : ∀ i, Integrable (fun ω => f i ω ^ q) μ)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ i, (∫ ω, f i ω ^ q ∂μ) ≤ C * w i ^ q) :
    Integrable (fun ω => (∑ i, f i ω) ^ q) μ ∧
      (∫ ω, (∑ i, f i ω) ^ q ∂μ) ≤ C * (∑ i, w i) ^ q := by
  classical
  let S := ∑ i, w i
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => hw i)
  by_cases hS0 : S = 0
  · have hw0 : ∀ i, w i = 0 := by
      intro i
      have hh : w i ≤ S := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
      exact le_antisymm (by simpa only [hS0] using hh) (hw i)
    have hf0 : ∀ i ω, f i ω = 0 := fun i => hzero i (hw0 i)
    simp [hf0,hw0,hq.ne']
  have hSp : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
  let v : ι → ℝ := fun i => w i / S
  have hv : ∀ i, 0 ≤ v i := fun i => div_nonneg (hw i) hS
  have hvs : ∑ i, v i = 1 := by simp only [v,← Finset.sum_div]; exact div_self hS0
  have hpoint (ω : Ω) : (∑ i, f i ω) ^ q ≤
      S ^ q * ∑ i, v i * (f i ω / w i) ^ q := by
    have hrepr : (∑ i, v i * (f i ω / w i)) = (∑ i, f i ω) / S := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : w i = 0
      · simp [v,hi,hzero i hi ω]
      · dsimp [v]
        field_simp
        ring
    have hj := Real.pow_arith_mean_le_arith_mean_pow Finset.univ v
      (fun i => f i ω / w i) (fun i _ => hv i) hvs
      (fun i _ => div_nonneg (hpos i ω) (hw i)) q
    rw [hrepr,div_pow] at hj
    exact (div_le_iff₀ (pow_pos hSp q)).mp hj |>.trans_eq (mul_comm _ _)
  have hrInt : Integrable (fun ω => S ^ q * ∑ i, v i * (f i ω / w i) ^ q) μ := by
    apply Integrable.const_mul
    apply integrable_finset_sum
    intro i _
    simp_rw [div_pow]
    exact ((hInt i).div_const _).const_mul _
  have hlInt : Integrable (fun ω => (∑ i, f i ω) ^ q) μ := by
    apply hrInt.mono'
    · exact ((Finset.measurable_sum _ (fun i _ => hf i)).pow_const q).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Finset.sum_nonneg (fun i _ => hpos i ω)) q)]
        exact hpoint ω)
  refine ⟨hlInt,?_⟩
  calc
    _ ≤ ∫ ω, S ^ q * ∑ i, v i * (f i ω / w i) ^ q ∂μ := integral_mono hlInt hrInt hpoint
    _ = S ^ q * ∑ i, v i * ((∫ ω, f i ω ^ q ∂μ) / w i ^ q) := by
      rw [integral_const_mul,integral_finset_sum]
      · congr 1
        apply Finset.sum_congr rfl
        intro i _
        simp_rw [integral_const_mul,div_pow,integral_div]
      · intro i _
        simp_rw [div_pow]
        exact ((hInt i).div_const _).const_mul _
    _ ≤ S ^ q * ∑ i, v i * C := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hS _)
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : w i = 0
      · simp [v,hi]
      · apply mul_le_mul_of_nonneg_left _ (hv i)
        exact (div_le_iff₀ (pow_pos (lt_of_le_of_ne (hw i) (Ne.symm hi)) q)).mpr (hbound i)
    _ = C * (∑ i, w i) ^ q := by rw [← Finset.sum_mul,hvs,one_mul,mul_comm]

end PolynomialWigner
