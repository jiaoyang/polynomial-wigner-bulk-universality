import PolynomialWigner.ColoredWalkExpansion
import PolynomialWigner.WignerWalkMoments

/-! Genuine mixed-color Wigner walk expectations and dimension-saving bounds.
All factors are original upper-triangular independent coordinates, with the
correct conjugation for reversed edges. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

def coloredWalkEntryLabel {N n : ℕ} (c : Fin n → Fin k)
    (w : Fin (n+1) → Fin N) (j : Fin n) : EntryIndex k N := walkEntryLabel (c j) w j

omit [IsProbabilityMeasure μ] in
theorem coloredWalkWeight_eq_mixedWord {N n : ℕ} (c : Fin n → Fin k)
    (w : Fin (n+1) → Fin N) (ω : Ω) :
    coloredWalkWeight (fun j => W.X N (c j) ω) w=
      mixedWord (coloredWalkEntryLabel c w) (walkEntryConjugation w)
        (fun a : EntryIndex k N => W.X N a.1 ω a.2.val.1 a.2.val.2) := by
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : w j.castSucc≤w j.succ
  · simp [coloredWalkEntryLabel,walkEntryLabel,walkEntryConjugation,orderedEdge,conjugateChoice,h,
      not_lt.mpr h,min_eq_left h,max_eq_right h]
  · have hl : w j.succ<w j.castSucc := lt_of_not_ge h
    simp only [coloredWalkEntryLabel,walkEntryLabel,walkEntryConjugation,orderedEdge,conjugateChoice,
      hl,decide_true,↓reduceIte,min_eq_right hl.le,max_eq_left hl.le]
    exact W.entry_eq_star_transpose _ _ _ _ _

theorem coloredWalkEntryLabel_multiplicity_le {N n : ℕ} (c : Fin n → Fin k)
    (w : Fin (n+1) → Fin N) (j : Fin n) :
    wordMultiplicity (coloredWalkEntryLabel c w) (coloredWalkEntryLabel c w j)≤
      wordMultiplicity (fun i : Fin n => orderedEdge (w i.castSucc) (w i.succ))
        (orderedEdge (w j.castSucc) (w j.succ)) := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  exact congrArg (fun a : EntryIndex k N => a.2.val) hi

theorem coloredWalkWeight_integrable {N n : ℕ} (c : Fin n → Fin k)
    (w : Fin (n+1) → Fin N) :
    Integrable (fun ω => coloredWalkWeight (fun j => W.X N (c j) ω) w) μ := by
  simp_rw [W.coloredWalkWeight_eq_mixedWord]
  exact integrable_mixedWord
    (fun a : EntryIndex k N => fun ω => W.X N a.1 ω a.2.val.1 a.2.val.2)
    (fun a => W.measurable_entry N a.1 a.2.val.1 a.2.val.2) (W.independent_entries N)
    (fun a p _ => W.moment_integrable N a.1 a.2.val.1 a.2.val.2 p) _ _

/-- Even if colors vary, an edge used only once gives a centered independent factor. -/
theorem integral_coloredWalkWeight_zero_of_singleton {N n : ℕ} (c : Fin n → Fin k)
    (w : Fin (n+1) → Fin N) {e : Fin N × Fin N} (he : e∈walkEdges w)
    (hc : wordMultiplicity (fun j : Fin n => orderedEdge (w j.castSucc) (w j.succ)) e=1) :
    (∫ ω, coloredWalkWeight (fun j => W.X N (c j) ω) w ∂μ)=0 := by
  classical
  have he' : ∃ j : Fin n, orderedEdge (w j.castSucc) (w j.succ)=e := by
    simpa only [walkEdges,Finset.mem_image,Finset.mem_univ,true_and] using he
  obtain ⟨j,hj⟩ := he'
  have hpos := wordMultiplicity_pos_of_mem (coloredWalkEntryLabel c w)
    (coloredWalkEntryLabel c w j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hle := coloredWalkEntryLabel_multiplicity_le c w j
  rw [hj,hc] at hle
  have hcount : wordMultiplicity (coloredWalkEntryLabel c w) (coloredWalkEntryLabel c w j)=1 := by omega
  simp_rw [W.coloredWalkWeight_eq_mixedWord]
  exact integral_mixedWord_zero_of_singleton
    (fun a : EntryIndex k N => fun ω => W.X N a.1 ω a.2.val.1 a.2.val.2)
    (fun a => W.measurable_entry N a.1 a.2.val.1 a.2.val.2) (W.independent_entries N)
    (fun a => W.centered N a.1 a.2.val.1 a.2.val.2) _ _ (coloredWalkEntryLabel c w j)
    (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) hcount

theorem norm_integral_coloredWalkWeight_le {N n : ℕ} (hN : 0<N) (c : Fin n → Fin k)
    (w : Fin (n+1) → Fin N) :
    ‖∫ ω, coloredWalkWeight (fun j => W.X N (c j) ω) w ∂μ‖≤
      (W.entryMomentBase n*(Real.sqrt N)⁻¹)^n := by
  simp_rw [W.coloredWalkWeight_eq_mixedWord]
  exact norm_integral_mixedWord_le
    (fun a : EntryIndex k N => fun ω => W.X N a.1 ω a.2.val.1 a.2.val.2)
    (fun a => W.measurable_entry N a.1 a.2.val.1 a.2.val.2) (W.independent_entries N)
    _ (mul_nonneg (zero_le_one.trans (W.entryMomentBase_ge_one n))
      (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    (fun a p hp => W.entry_moment_le_base n p N hN hp a.1 a.2.val.1 a.2.val.2) _ _

/-- Contribution of an actual closed colored walk to the expected trace. -/
def coloredTraceWalkIntegral {N n : ℕ} (c : Fin n → Fin k) (w : Fin (n+1) → Fin N) : ℂ :=
  if w 0=w (Fin.last n) then ∫ ω, coloredWalkWeight (fun j => W.X N (c j) ω) w ∂μ else 0

theorem norm_coloredTraceWalkIntegral_le {N n : ℕ} (hN : 0<N) (c : Fin n → Fin k)
    (w : Fin (n+1) → Fin N) :
    ‖W.coloredTraceWalkIntegral c w‖≤(W.entryMomentBase n*(Real.sqrt N)⁻¹)^n := by
  unfold coloredTraceWalkIntegral
  split_ifs
  · exact W.norm_integral_coloredWalkWeight_le hN c w
  · simp only [norm_zero]
    exact pow_nonneg (mul_nonneg (zero_le_one.trans (W.entryMomentBase_ge_one n))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))) _

theorem coloredTrace_integrable {N n : ℕ} (c : Fin n → Fin k) :
    Integrable (fun ω => Matrix.trace (matrixWordProduct (fun j => W.X N (c j) ω))) μ := by
  simp_rw [matrixWordProduct_trace_eq_walk_sum]
  apply integrable_finset_sum
  intro w _
  by_cases h : w 0=w (Fin.last n)
  · simpa only [h,↓reduceIte] using W.coloredWalkWeight_integrable c w
  · simp only [h,↓reduceIte]
    exact integrable_zero _ _ _

theorem integral_coloredTrace_eq_walk_sum {N n : ℕ} (c : Fin n → Fin k) :
    (∫ ω, Matrix.trace (matrixWordProduct (fun j => W.X N (c j) ω)) ∂μ)=
      ∑ w : Fin (n+1) → Fin N, W.coloredTraceWalkIntegral c w := by
  simp_rw [matrixWordProduct_trace_eq_walk_sum]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro w _
    by_cases h : w 0=w (Fin.last n) <;> simp [coloredTraceWalkIntegral,h]
  · intro w _
    by_cases h : w 0=w (Fin.last n)
    · simpa only [h,↓reduceIte] using W.coloredWalkWeight_integrable c w
    · simp only [h,↓reduceIte]
      exact integrable_zero _ _ _

/-- A support bound by r vertices gives the exact N^r counting factor for
any selected family of colored walks. -/
theorem norm_sum_coloredWalkIntegral_of_support_bound {N n : ℕ} (hN : 0<N)
    (c : Fin n → Fin k) (s : Finset (Fin (n+1) → Fin N)) (r : ℕ)
    (hs : ∀ w∈s, (wordSupport w).card≤r) :
    ‖∑ w∈s, W.coloredTraceWalkIntegral c w‖≤
      ((N : ℝ)^r*(r : ℝ)^(n+1))*(W.entryMomentBase n*(Real.sqrt N)⁻¹)^n := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hcard : s.card≤N^r*r^(n+1) := by
    have hc := card_words_support_le (α := Fin N) (n+1) r
    simp only [Fintype.card_fin] at hc
    apply (Finset.card_le_card ?_).trans hc
    intro w hw
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    convert hs w hw using 1 <;> congr 1 <;> ext a <;> simp only [wordSupport,Finset.mem_image]
  have hcardR : (s.card : ℝ)≤(N : ℝ)^r*(r : ℝ)^(n+1) := by exact_mod_cast hcard
  calc
    _ ≤ ∑ w∈s, ‖W.coloredTraceWalkIntegral c w‖ := norm_sum_le _ _
    _ ≤ ∑ _w∈s, (W.entryMomentBase n*(Real.sqrt N)⁻¹)^n :=
      Finset.sum_le_sum (fun w _ => W.norm_coloredTraceWalkIntegral_le hN c w)
    _ = (s.card : ℝ)*(W.entryMomentBase n*(Real.sqrt N)⁻¹)^n := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcardR (pow_nonneg
      (mul_nonneg (zero_le_one.trans (W.entryMomentBase_ge_one n)) (inv_nonneg.mpr (Real.sqrt_nonneg _))) _)

end WignerInput
end PolynomialWigner
