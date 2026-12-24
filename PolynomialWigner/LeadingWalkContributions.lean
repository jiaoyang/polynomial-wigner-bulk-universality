import PolynomialWigner.WignerColoredWalkMoments
import PolynomialWigner.FockPairingRecursion

/-! The actual dimension-saving decomposition of mixed Wigner moments.
Singleton edges cancel exactly. Odd words have no order-one contribution;
for even words only the maximal-vertex walks can survive. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner

/-- Every unordered edge occurs at least twice in the walk. -/
def SingletonFreeWalk {α : Type*} [LinearOrder α] {n : ℕ} (w : Fin (n+1) → α) : Prop :=
  ∀ e∈walkEdges w,
    2≤wordMultiplicity (fun j : Fin n => orderedEdge (w j.castSucc) (w j.succ)) e

noncomputable instance {α : Type*} [LinearOrder α] {n : ℕ} :
    DecidablePred (SingletonFreeWalk (α:=α) (n:=n)) := fun _ => Classical.propDecidable _

theorem singletonFreeWalk_vertex_count {α : Type*} [LinearOrder α] {n : ℕ}
    {w : Fin (n+1) → α} (hw : SingletonFreeWalk w) :
    2*(wordSupport w).card≤n+2 := by
  have he := twice_wordSupport_card_le
    (fun j : Fin n => orderedEdge (w j.castSucc) (w j.succ)) hw
  change 2*(walkEdges w).card≤n at he
  have hv := walk_vertex_card_le_edge_card_add_one w
  omega

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

theorem coloredTraceWalkIntegral_eq_zero_of_not_singletonFree {N n : ℕ}
    (c : Fin n → Fin k) (w : Fin (n+1) → Fin N) (hw : ¬SingletonFreeWalk w) :
    W.coloredTraceWalkIntegral c w=0 := by
  classical
  unfold SingletonFreeWalk at hw
  push_neg at hw
  obtain ⟨e,he,hlt⟩ := hw
  have hp := wordMultiplicity_pos_of_mem
    (fun j : Fin n => orderedEdge (w j.castSucc) (w j.succ)) e
    (by simpa only [walkEdges,wordSupport,Finset.mem_image,Finset.mem_univ,true_and] using he)
  have hlt' : wordMultiplicity (fun j : Fin n => orderedEdge (w j.castSucc) (w j.succ)) e<2 := by
    convert hlt using 1
    unfold wordMultiplicity
    congr 2
  have hc : wordMultiplicity (fun j : Fin n => orderedEdge (w j.castSucc) (w j.succ)) e=1 := by omega
  unfold coloredTraceWalkIntegral
  split_ifs
  · exact W.integral_coloredWalkWeight_zero_of_singleton c w he hc
  · rfl

/-- Exact removal of all singleton-edge contributions, with arbitrary colors. -/
theorem integral_coloredTrace_eq_singletonFree_sum {N n : ℕ} (c : Fin n → Fin k) :
    (∫ω, Matrix.trace (matrixWordProduct (fun j => W.X N (c j) ω)) ∂μ)=
      ∑ w∈Finset.univ.filter (SingletonFreeWalk (α:=Fin N)), W.coloredTraceWalkIntegral c w := by
  classical
  rw [W.integral_coloredTrace_eq_walk_sum]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro w _ hw
  exact W.coloredTraceWalkIntegral_eq_zero_of_not_singletonFree c w (by simpa using hw)

/-- The expected normalized trace of every odd mixed word is O(N^-1/2). -/
theorem norm_normalized_integral_coloredTrace_odd_le {N m : ℕ} (hN : 0<N)
    (c : Fin (2*m+1) → Fin k) :
    ‖(N:ℂ)⁻¹*(∫ω, Matrix.trace (matrixWordProduct (fun j => W.X N (c j) ω)) ∂μ)‖≤
      ((m+1:ℝ)^(2*m+2)*W.entryMomentBase (2*m+1)^(2*m+1))*(Real.sqrt N)⁻¹ := by
  classical
  have hb := W.norm_sum_coloredWalkIntegral_of_support_bound hN c
    (Finset.univ.filter (SingletonFreeWalk (α:=Fin N))) (m+1) (by
      intro w hw
      have hv := singletonFreeWalk_vertex_count (Finset.mem_filter.mp hw).2
      have hv' : 2*(wordSupport w).card≤2*m+1+2 := by
        convert hv using 1 <;> congr 2 <;> ext a <;> simp only [wordSupport,Finset.mem_image]
      omega)
  rw [← W.integral_coloredTrace_eq_singletonFree_sum] at hb
  have hn : (N:ℝ)≠0 := by positivity
  have hs : Real.sqrt (N:ℝ)≠0 := by positivity
  have hsquare : (Real.sqrt (N:ℝ))^2=N := Real.sq_sqrt (Nat.cast_nonneg _)
  have hscale : (N:ℝ)⁻¹*((N:ℝ)^(m+1)*((m+1:ℕ):ℝ)^(2*m+1+1)*
      (W.entryMomentBase (2*m+1)*(Real.sqrt N)⁻¹)^(2*m+1))=
      ((m+1:ℝ)^(2*m+2)*W.entryMomentBase (2*m+1)^(2*m+1))*(Real.sqrt N)⁻¹ := by
    rw [mul_pow,pow_succ ((Real.sqrt N)⁻¹),pow_mul,inv_pow,hsquare]
    simp only [Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq hscale

/-- Every even-word family using at most m vertices is O(N^-1) after
normalizing the trace. This applies to all nonleading surviving diagrams. -/
theorem norm_normalized_even_nonleading_sum_le {N m : ℕ} (hN : 0<N)
    (c : Fin (2*m) → Fin k) (s : Finset (Fin (2*m+1) → Fin N))
    (hs : ∀w∈s, (wordSupport w).card≤m) :
    ‖(N:ℂ)⁻¹*∑w∈s,W.coloredTraceWalkIntegral c w‖≤
      ((m:ℝ)^(2*m+1)*W.entryMomentBase (2*m)^(2*m))*(N:ℝ)⁻¹ := by
  have hb := W.norm_sum_coloredWalkIntegral_of_support_bound hN c s m hs
  have hn : (N:ℝ)≠0 := by positivity
  have hsquare : (Real.sqrt (N:ℝ))^2=N := Real.sq_sqrt (Nat.cast_nonneg _)
  have hscale : (N:ℝ)⁻¹*((N:ℝ)^m*(m:ℝ)^(2*m+1)*
      (W.entryMomentBase (2*m)*(Real.sqrt N)⁻¹)^(2*m))=
      ((m:ℝ)^(2*m+1)*W.entryMomentBase (2*m)^(2*m))*(N:ℝ)⁻¹ := by
    rw [mul_pow,pow_mul ((Real.sqrt N)⁻¹),inv_pow,hsquare]
    field_simp
    ring
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq hscale


/-- Odd mixed moments of the original Wigner matrices converge to the
corresponding moment of the concrete Fock semicircular family. -/
theorem tendsto_normalized_integral_coloredTrace_odd {m : ℕ}
    (c : Fin (2*m+1) → Fin k) :
    Tendsto (fun N : ℕ => (N:ℂ)⁻¹*
      (∫ω, Matrix.trace (matrixWordProduct (fun j => W.X N (c j) ω)) ∂μ))
      atTop (nhds (Fock.wordMoment (List.ofFn c))) := by
  have hf : Fock.wordMoment (List.ofFn c)=0 :=
    Fock.wordMoment_eq_zero_of_odd_length _ (by simp)
  rw [hf]
  have hi : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun N : ℕ => (Real.sqrt (N:ℝ))⁻¹) atTop (nhds 0) := by
    simpa only [Real.sqrt_inv,Real.sqrt_zero] using hi.sqrt
  apply squeeze_zero_norm' _ (by
    simpa only [mul_zero] using hs.const_mul
      ((m+1:ℝ)^(2*m+2)*W.entryMomentBase (2*m+1)^(2*m+1)))
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact W.norm_normalized_integral_coloredTrace_odd_le hN c

/-- Exact partition into maximal-vertex diagrams and dimension-suppressed diagrams. -/
theorem integral_coloredTrace_even_leading_decomposition {N m : ℕ}
    (c : Fin (2*m) → Fin k) :
    (∫ω, Matrix.trace (matrixWordProduct (fun j => W.X N (c j) ω)) ∂μ)=
      (∑w∈Finset.univ.filter (fun w : Fin (2*m+1) → Fin N =>
        SingletonFreeWalk w ∧ (wordSupport w).card=m+1),W.coloredTraceWalkIntegral c w)+
      (∑w∈Finset.univ.filter (fun w : Fin (2*m+1) → Fin N =>
        SingletonFreeWalk w ∧ (wordSupport w).card≤m),W.coloredTraceWalkIntegral c w) := by
  classical
  rw [W.integral_coloredTrace_eq_walk_sum]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hg : SingletonFreeWalk w
  · have hv := singletonFreeWalk_vertex_count hg
    have hv' : 2*(wordSupport w).card≤2*m+2 := by
      convert hv using 1 <;> congr 2 <;> ext a <;> simp only [wordSupport,Finset.mem_image]
    by_cases hlead : (wordSupport w).card=m+1
    · have hn : ¬(wordSupport w).card≤m := by omega
      simp [hg,hlead]
    · have hn : (wordSupport w).card≤m := by omega
      simp only [hg,hlead,hn,and_false,and_true,↓reduceIte,zero_add]
  · rw [W.coloredTraceWalkIntegral_eq_zero_of_not_singletonFree c w hg]
    simp

/-- The only uncomputed leading even-word contribution is the maximal-vertex
closed-walk sum; the error already has an explicit O(N^-1) bound. -/
theorem norm_normalized_coloredTrace_sub_leading_le {N m : ℕ} (hN : 0<N)
    (c : Fin (2*m) → Fin k) :
    ‖(N:ℂ)⁻¹*(∫ω, Matrix.trace (matrixWordProduct (fun j => W.X N (c j) ω)) ∂μ)-
      (N:ℂ)⁻¹*∑w∈Finset.univ.filter (fun w : Fin (2*m+1) → Fin N =>
        SingletonFreeWalk w ∧ (wordSupport w).card=m+1),W.coloredTraceWalkIntegral c w‖≤
      ((m:ℝ)^(2*m+1)*W.entryMomentBase (2*m)^(2*m))*(N:ℝ)⁻¹ := by
  classical
  rw [W.integral_coloredTrace_even_leading_decomposition,mul_add,add_sub_cancel_left]
  apply W.norm_normalized_even_nonleading_sum_le hN
  intro w hw
  exact (Finset.mem_filter.mp hw).2.2

end WignerInput
end PolynomialWigner
