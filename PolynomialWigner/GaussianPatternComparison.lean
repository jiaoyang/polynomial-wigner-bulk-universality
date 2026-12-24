import PolynomialWigner.GaussianWalkLower
import PolynomialWigner.GaussianOperatorMoments

/-! Dimension comparison for bounded independent symmetric-entry matrices.
The comparison counts vertex embeddings exactly, including every even walk. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
set_option maxHeartbeats 600000
local instance gaussianPatternComparison_decidable (m : ℕ) (s : Fin (2*m+1) → Fin (2*m+1)) :
    Decidable (EvenClosedPattern m s) := Classical.propDecidable _

theorem sum_even_patterns_le_gaussian_trace (d m : ℕ) (hd : 0<d) :
    (∑s∈Finset.univ.filter (EvenClosedPattern m),
      (d.descFactorial (wordSupport s).card:ℝ))≤
      (d:ℝ)^m*(∫ω,(Matrix.trace ((goeMatrix 1 d 0 ω)^(2*m))).re ∂goeMeasure 1) := by
  classical
  let T (w : Fin (2*m+1) → Fin d) : ℂ :=
    ∫ω,if w 0=w (Fin.last (2*m)) then matrixWalkWeight (goeMatrix 1 d 0 ω) w else 0 ∂goeMeasure 1
  have ht : (∫ω,(Matrix.trace ((goeMatrix 1 d 0 ω)^(2*m))).re ∂goeMeasure 1)=∑w,(T w).re := by
    have hr := integral_re ((gaussianOrthogonalInput 1).trace_pow_integrable d (2*m) 0)
    change (∫ω,(Matrix.trace ((goeMatrix 1 d 0 ω)^(2*m))).re ∂goeMeasure 1)=
      (∫ω,Matrix.trace ((goeMatrix 1 d 0 ω)^(2*m)) ∂goeMeasure 1).re at hr
    rw [hr]
    have he : (∫ω,Matrix.trace ((goeMatrix 1 d 0 ω)^(2*m)) ∂goeMeasure 1)=∑w,T w := by
      simp_rw [matrix_trace_pow_eq_walk_sum]
      apply integral_finset_sum
      intro w _
      by_cases hc : w 0=w (Fin.last (2*m))
      · simpa only [hc,↓reduceIte] using
          (gaussianOrthogonalInput 1).matrixWalkWeight_integrable 0 w
      · simp only [hc,↓reduceIte]
        exact integrable_zero _ _ _
    rw [he,Complex.re_sum]
  have hs : (∑s∈Finset.univ.filter (EvenClosedPattern m),
      (d.descFactorial (wordSupport s).card:ℝ))*(d:ℝ)⁻¹^m≤
      ∫ω,(Matrix.trace ((goeMatrix 1 d 0 ω)^(2*m))).re ∂goeMeasure 1 := by
    rw [Finset.sum_mul,←sum_even_pattern_weights,ht]
    apply Finset.sum_le_sum
    intro w _
    have hh := evenClosedPattern_wordPattern_iff w
    have heq : (fun a b : Fin d=>LinearOrder.toDecidableEq a b)=
        (inferInstance : DecidableEq (Fin d)) := Subsingleton.elim _ _
    rw [heq] at hh
    by_cases hw : EvenClosedPattern m (wordPattern w)
    · rw [if_pos hw]
      have hc := (hh.mp hw).1
      simpa only [T,hc,↓reduceIte] using gaussianWalk_integral_even_lower (0:Fin 1) w (hh.mp hw).2
    · rw [if_neg hw]
      by_cases hc : w 0=w (Fin.last (2*m))
      · simpa only [T,hc,↓reduceIte] using gaussianWalk_integral_nonneg (0:Fin 1) w
      · simp [T,hc]
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  calc
    _ = (d:ℝ)^m*((∑s∈Finset.univ.filter (EvenClosedPattern m),
        (d.descFactorial (wordSupport s).card:ℝ))*(d:ℝ)⁻¹^m) := by
      rw [inv_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (pow_nonneg hdR.le _)

section General
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : UpperEntryIndex N → Ω → ℂ) (hX : ∀i,Measurable (X i)) (hi : iIndepFun X μ)

include hX hi

/-- One absolute Gaussian constant controls every order compatible with the
comparison dimension. No order-dependent Wigner moment constant occurs. -/
theorem norm_integral_trace_upper_gaussian_comparison (m d : ℕ) (hd : m<d)
    (b a : ℝ) (hb : 0≤b) (ha : 0≤a) (ha1 : a≤1) (hscale : (N:ℝ)*a≤(d-m:ℕ))
    (hm : ∀i p,2≤p → p≤2*m → (∫ω,‖X i ω‖^p ∂μ)≤a*b^p)
    (hInt : ∀i p,p≤2*m → Integrable (fun ω=>‖X i ω‖^p) μ)
    (hodd : ∀i p q,Odd (p+q) → (∫ω,X i ω^p*star (X i ω)^q ∂μ)=0) :
    ‖∫ω,Matrix.trace ((upperEntryMatrix (fun i=>X i ω))^(2*m)) ∂μ‖≤
      (N:ℝ)*(b^2*d*(6400*Real.exp 1))^m := by
  have hdR : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  let s := Finset.univ.filter (EvenClosedPattern m)
  have hc := sum_pattern_dimension_comparison s (fun x=>(wordSupport x).card) N d m hd
    (fun x hx=>(Finset.mem_filter.mp hx).2.vertex_count) ha hb hscale (2*m)
  have hg := sum_even_patterns_le_gaussian_trace d m (by omega)
  have ht := goeMatrix_trace_even_moment 1 d (by omega) 0 m hd.le
  calc
    _ ≤ ∑x∈s,(N.descFactorial (wordSupport x).card:ℝ)*
        (a^((wordSupport x).card-1)*b^(2*m)) :=
      norm_integral_trace_upper_le_patterns X hX hi m b a hb ha ha1 hm hInt hodd
    _ ≤ ((N:ℝ)/d*b^(2*m))*∑x∈s,(d.descFactorial (wordSupport x).card:ℝ) := hc
    _ ≤ ((N:ℝ)/d*b^(2*m))*((d:ℝ)^m*((d:ℝ)*(6400*Real.exp 1)^m)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hg.trans (mul_le_mul_of_nonneg_left ht (pow_nonneg hdR.le _))
    _ = _ := by
      rw [pow_mul, mul_pow, mul_pow]
      field_simp only [ne_of_gt hdR]
      ring
end General
end PolynomialWigner
