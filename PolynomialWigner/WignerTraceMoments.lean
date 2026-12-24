import PolynomialWigner.WignerWalkMoments
import PolynomialWigner.HermitianTraceBound

/-! Fixed-order even trace moments of the original Wigner matrices. The
constant depends on the order but is independent of matrix dimension. -/
set_option maxHeartbeats 800000
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

theorem trace_pow_integrable (N n : ℕ) (r : Fin k) :
    Integrable (fun ω => Matrix.trace ((W.X N r ω)^n)) μ := by
  simp_rw [matrix_trace_pow_eq_walk_sum]
  apply integrable_finset_sum
  intro w _
  by_cases h : w 0=w (Fin.last n)
  · simpa only [h,↓reduceIte] using W.matrixWalkWeight_integrable r w
  · simp only [h,↓reduceIte]
    exact integrable_zero _ _ _

def traceMomentConstant (m : ℕ) : ℝ :=
  (m+1:ℕ)^(2*m+1)*W.entryMomentBase (2*m)^(2*m)

theorem traceMomentConstant_nonneg (m : ℕ) : 0≤W.traceMomentConstant m := by
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (pow_nonneg (zero_le_one.trans (W.entryMomentBase_ge_one _)) _)

/-- The expected trace of every fixed even power is O(N), directly from
upper-entry independence, centering, and the original uniform moments. -/
theorem norm_integral_trace_even_pow_le (m N : ℕ) (hN : 0<N) (r : Fin k) :
    ‖∫ω, Matrix.trace ((W.X N r ω)^(2*m)) ∂μ‖≤W.traceMomentConstant m*N := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let B : ℝ := W.entryMomentBase (2*m)*(Real.sqrt N)⁻¹
  have hB : 0≤B := mul_nonneg (zero_le_one.trans (W.entryMomentBase_ge_one _))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  let good (w : Fin (2*m+1) → Fin N) : Prop := ∀e∈walkEdges w,
    2≤wordMultiplicity (fun j : Fin (2*m) => orderedEdge (w j.castSucc) (w j.succ)) e
  let T (w : Fin (2*m+1) → Fin N) : ℂ :=
    ∫ω, if w 0=w (Fin.last (2*m)) then matrixWalkWeight (W.X N r ω) w else 0 ∂μ
  have hT (w) : ‖T w‖≤B^(2*m) := by
    by_cases hc : w 0=w (Fin.last (2*m))
    · simpa only [T,hc,↓reduceIte] using W.norm_integral_matrixWalkWeight_le hN r w
    · simp only [T,hc,↓reduceIte,integral_zero,norm_zero]
      exact pow_nonneg hB _
  have hzero (w) (hw : ¬good w) : T w=0 := by
    by_cases hc : w 0=w (Fin.last (2*m))
    · simp only [T,hc,↓reduceIte]
      dsimp [good] at hw
      push_neg at hw
      obtain ⟨e,he,hlt⟩ := hw
      have hp := wordMultiplicity_pos_of_mem
        (fun j : Fin (2*m) => orderedEdge (w j.castSucc) (w j.succ)) e
        (by simpa only [walkEdges,wordSupport,Finset.mem_image,Finset.mem_univ,true_and] using he)
      exact W.integral_matrixWalkWeight_zero_of_singleton r w he (by omega)
    · simp [T,hc]
  have hexpand : (∫ω, Matrix.trace ((W.X N r ω)^(2*m)) ∂μ)=∑w,T w := by
    simp_rw [matrix_trace_pow_eq_walk_sum]
    apply integral_finset_sum
    intro w _
    by_cases hc : w 0=w (Fin.last (2*m))
    · simpa only [hc,↓reduceIte] using W.matrixWalkWeight_integrable r w
    · simp only [hc,↓reduceIte]
      exact integrable_zero _ _ _
  have hcard : ((Finset.univ.filter good).card:ℝ)≤
      (N:ℝ)^(m+1)*(m+1:ℕ)^(2*m+1) := by
    have hc : (Finset.univ.filter good).card≤N^(m+1)*(m+1)^(2*m+1) := by
      have h := card_singletonFree_walks_le (α:=Fin N) m
      simp only [Fintype.card_fin] at h
      convert h using 1
      congr 1
      ext w
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,good]
      apply forall_congr'
      intro e
      apply imp_congr_right
      intro he
      unfold wordMultiplicity
      apply Iff.of_eq
      congr 2
      ext j
      simp only [Finset.mem_filter]
    exact_mod_cast hc
  have hn : (N:ℝ)≠0 := by positivity
  have hsqrt : (Real.sqrt (N:ℝ))^2=N := Real.sq_sqrt (Nat.cast_nonneg _)
  have hscale : (N:ℝ)^(m+1)*B^(2*m)=N*W.entryMomentBase (2*m)^(2*m) := by
    dsimp [B]
    have hp : (Real.sqrt (N:ℝ))⁻¹^(2*m)=((N:ℝ)⁻¹)^m := by
      rw [pow_mul,inv_pow,hsqrt]
    rw [mul_pow,hp,pow_succ]
    field_simp
    ring
  calc
    _=‖∑w,T w‖ := congrArg norm hexpand
    _=‖∑w∈Finset.univ.filter good,T w‖ := by
      congr 1
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      exact hzero w (by simpa using hw)
    _≤∑w∈Finset.univ.filter good,‖T w‖ := norm_sum_le _ _
    _≤∑w∈Finset.univ.filter good,B^(2*m) := Finset.sum_le_sum (fun w _ => hT w)
    _=((Finset.univ.filter good).card:ℝ)*B^(2*m) := by simp
    _≤((N:ℝ)^(m+1)*(m+1:ℕ)^(2*m+1))*B^(2*m) :=
      mul_le_mul_of_nonneg_right hcard (pow_nonneg hB _)
    _=W.traceMomentConstant m*N := by
      rw [mul_right_comm _ _ (B^(2*m)),hscale]
      unfold traceMomentConstant
      ring

end WignerInput
end PolynomialWigner
