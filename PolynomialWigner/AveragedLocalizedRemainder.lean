import PolynomialWigner.AveragedEntryRemainder
import PolynomialWigner.LocalizedEntryRemainder

/-! Averaged localized cumulant errors with entry-dependent majorants. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
section RealFubini
variable {ι B Ω : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace B] [MeasurableSpace Ω] {μ : Measure Ω}
theorem integrable_frozen_entry_real [IsProbabilityMeasure μ]
    (f : ι → Ω → B) (a : ι) (hf : ∀ j, Measurable (f j)) (hi : iIndepFun f μ)
    (F : (ι → B) → ℝ) (hF : Measurable F)
    (hFi : Integrable (fun ω => F (fun j => f j ω)) μ) :
    Integrable (fun p : B × (OtherEntry a → B) => F (replaceEntry a p.1 p.2))
      ((μ.map (f a)).prod (μ.map (entryRest f a))) := by
  rw [← entry_rest_product_law f a hf hi]
  apply (integrable_map_measure ((hF.comp (measurable_replaceEntry a)).aestronglyMeasurable)
    ((hf a).prodMk (measurable_entryRest f a hf)).aemeasurable).mpr
  simpa [Function.comp_def] using hFi

/-- The frozen observable is integrable for almost every configuration of the
other entries. This supplies the integrability premise of cumulant expansion. -/
theorem frozen_entry_integrable_real_ae [IsProbabilityMeasure μ]
    (f : ι → Ω → B) (a : ι) (hf : ∀ j, Measurable (f j)) (hi : iIndepFun f μ)
    (F : (ι → B) → ℝ) (hF : Measurable F)
    (hFi : Integrable (fun ω => F (fun j => f j ω)) μ) :
    ∀ᵐ y ∂μ.map (entryRest f a),
      Integrable (fun x => F (replaceEntry a x y)) (μ.map (f a)) := by
  letI := isProbabilityMeasure_map (μ := μ) (hf a).aemeasurable
  exact (integrable_frozen_entry_real f a hf hi F hF hFi).prod_left_ae

/-- Fubini's precise entry-freezing identity for the original ensemble. -/
theorem integral_freeze_entry_real [IsProbabilityMeasure μ]
    (f : ι → Ω → B) (a : ι) (hf : ∀ j, Measurable (f j)) (hi : iIndepFun f μ)
    (F : (ι → B) → ℝ) (hF : Measurable F)
    (hFi : Integrable (fun ω => F (fun j => f j ω)) μ) :
    (∫ ω, F (fun j => f j ω) ∂μ) =
      ∫ y, ∫ x, F (replaceEntry a x y) ∂μ.map (f a) ∂μ.map (entryRest f a) := by
  letI := isProbabilityMeasure_map (μ := μ) (hf a).aemeasurable
  letI := isProbabilityMeasure_map (μ := μ) (measurable_entryRest f a hf).aemeasurable
  have hmap := integral_map
    ((hf a).prodMk (measurable_entryRest f a hf)).aemeasurable
    ((hF.comp (measurable_replaceEntry a)).aestronglyMeasurable :
      AEStronglyMeasurable (fun p : B × (OtherEntry a → B) => F (replaceEntry a p.1 p.2))
        (μ.map (fun ω => (f a ω, entryRest f a ω))))
  have hprod := integral_prod_symm _ (integrable_frozen_entry_real f a hf hi F hF hFi)
  rw [← entry_rest_product_law f a hf hi] at hprod
  simpa using hmap.symm.trans hprod

end RealFubini
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)
theorem smooth_entry_cumulant_expansion_ae [IsProbabilityMeasure μ]
    (N : ℕ) (a : EntryIndex k N) (c₀ : Bool) (L : ℕ)
    (D : (ℕ × ℕ) → (EntryIndex k N → ℂ) → ℂ)
    (J : (OtherEntry a → ℂ) → BivariateSmoothJet)
    (C : (OtherEntry a → ℂ) → ℂ → ℝ)
    (hD : ∀ q ∈ cumulantRectangle (L,L), Measurable (D q))
    (hDi : ∀ q ∈ cumulantRectangle (L,L), Integrable (fun ω => D q (W.entryTuple N ω)) μ)
    (hFi : Integrable (fun ω => (entryCoordinate c₀ (W.entryTuple N ω a) : ℂ) *
      D (0,0) (W.entryTuple N ω)) μ)
    (hJ : ∀ y q x, (J y).value q x.re x.im = D q (replaceEntry a x y))
    (hC : ∀ y x p, p ∈ cumulantRectangle (L+1,L+1) →
      ∀ s t, |s| ≤ |x.re| → |t| ≤ |x.im| → ‖(J y).value p s t‖ ≤ C y x)
    (hCi : ∀ᵐ y ∂μ.map (entryRest (fun j ω => W.entryTuple N ω j) a), Integrable (C y) (μ.map (fun ω => W.entryTuple N ω a)))
    (hA : ∀ᵐ y ∂μ.map (entryRest (fun j ω => W.entryTuple N ω j) a), Integrable
      (fun x => ‖(entryCoordinate c₀ x : ℂ)‖ * bivariateTaylorError (L,L) (C y x) x.re x.im)
        (μ.map (fun ω => W.entryTuple N ω a)))
    (hB : ∀ᵐ y ∂μ.map (entryRest (fun j ω => W.entryTuple N ω j) a), ∀ q, q ∈ cumulantRectangle (L,L) → Integrable
      (fun x => bivariateTaylorError (L-q.1,L-q.2) (C y x) x.re x.im)
        (μ.map (fun ω => W.entryTuple N ω a)))
    (hRi : Integrable (W.frozenEntryErrorBudget N a c₀ L C)
      (μ.map (entryRest (fun j ω => W.entryTuple N ω j) a))) :
    ∃ R : ℂ,
      (∫ ω, (entryCoordinate c₀ (W.entryTuple N ω a) : ℂ) * D (0,0) (W.entryTuple N ω) ∂μ) =
        (∑ q ∈ cumulantTotalOrders L, W.entryCumulantCoefficient N a c₀ q *
          ∫ ω, D q (W.entryTuple N ω) ∂μ) + R ∧
      ‖R‖ ≤ ∫ y, W.frozenEntryErrorBudget N a c₀ L C y
        ∂μ.map (entryRest (fun j ω => W.entryTuple N ω j) a) := by
  let f := fun j ω => W.entryTuple N ω j
  have hf : ∀ j, Measurable (f j) :=
    fun j => W.measurable_entry N j.1 j.2.1.1 j.2.1.2
  let F := fun z : EntryIndex k N → ℂ => (entryCoordinate c₀ (z a) : ℂ) * D (0,0) z
  have hz : (0,0) ∈ cumulantRectangle (L,L) := by simp [mem_cumulantRectangle]
  have hFm : Measurable F :=
    ((Complex.measurable_ofReal.comp (measurable_entryCoordinate c₀)).comp
      (measurable_pi_apply a)).mul (hD (0,0) hz)
  have hFae := frozen_entry_integrable_ae f a hf (W.independent_entries N) F hFm hFi
  have hDae : ∀ᵐ y ∂μ.map (entryRest f a), ∀ q ∈ cumulantRectangle (L,L),
      Integrable (fun x => D q (replaceEntry a x y)) (μ.map (f a)) := by
    apply ae_all_iff.mpr
    intro q
    apply ae_all_iff.mpr
    intro hq
    exact frozen_entry_integrable_ae f a hf (W.independent_entries N)
      (D q) (hD q hq) (hDi q hq)
  have hsub : ∀ q ∈ cumulantTotalOrders L, q ∈ cumulantRectangle (L,L) := by
    intro q hq
    exact (Finset.mem_filter.mp hq).1
  apply integrate_frozen_entry_expansion (cumulantTotalOrders L)
    (W.entryCumulantCoefficient N a c₀) f a hf (W.independent_entries N) F D
    hFm (fun q hq => hD q (hsub q hq)) hFi (fun q hq => hDi q (hsub q hq))
    (W.frozenEntryErrorBudget N a c₀ L C) hRi
  filter_upwards [hFae,hDae,hCi,hA,hB] with y hfy hdy hci hay hby
  letI := isProbabilityMeasure_map (μ := μ) (hf a).aemeasurable
  have hjf : Integrable (fun x : ℂ => (entryCoordinate c₀ x : ℂ) *
      (J y).value (0,0) x.re x.im) (μ.map (f a)) := by
    simpa only [hJ,F,replaceEntry_same] using hfy
  have hjD : ∀ q ∈ cumulantRectangle (L,L),
      Integrable (fun x : ℂ => (J y).value q x.re x.im) (μ.map (f a)) := by
    intro q hq
    simpa only [hJ] using hdy q hq
  obtain ⟨R,hR,hb⟩ := bivariate_smooth_cumulant_total_order (μ.map (f a))
    (fun x => (entryCoordinate c₀ x : ℂ)) Complex.re Complex.im (J y) L (C y)
    (fun q _ => W.marginal_bivariate_coordinate_integrable q false true N a)
    (fun q _ => W.marginal_distinguished_bivariate_coordinate_integrable q c₀ false true N a)
    hjf hjD (hC y) hci hay hby
  have heq : (∫ x, F (replaceEntry a x y) ∂μ.map (f a)) -
      ∑ q ∈ cumulantTotalOrders L, W.entryCumulantCoefficient N a c₀ q *
        ∫ x, D q (replaceEntry a x y) ∂μ.map (f a) = R := by
    simp only [hJ] at hR
    change (∫ x, (entryCoordinate c₀ x : ℂ) * D (0,0) (replaceEntry a x y) ∂μ.map (f a)) =
      (∑ q ∈ cumulantTotalOrders L, W.entryCumulantCoefficient N a c₀ q *
        ∫ x, D q (replaceEntry a x y) ∂μ.map (f a)) + R at hR
    simpa only [F,replaceEntry_same] using (sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hR))
  rw [heq]
  exact hb

/-- The averaged remainder is bounded by Taylor-envelope expectations on the
original probability space. The majorant may depend on the replaced entry;
all conditional integrability requirements follow from global integrability. -/
theorem smooth_entry_cumulant_global_budget [IsProbabilityMeasure μ]
    (N : ℕ) (a : EntryIndex k N) (c₀ : Bool) (L : ℕ)
    (D : (ℕ × ℕ) → (EntryIndex k N → ℂ) → ℂ)
    (J : (OtherEntry a → ℂ) → BivariateSmoothJet)
    (C : (EntryIndex k N → ℂ) → ℝ) (hCm : Measurable C)
    (hD : ∀ q ∈ cumulantRectangle (L,L), Measurable (D q))
    (hDi : ∀ q ∈ cumulantRectangle (L,L), Integrable (fun ω => D q (W.entryTuple N ω)) μ)
    (hFi : Integrable (fun ω => (entryCoordinate c₀ (W.entryTuple N ω a) : ℂ) *
      D (0,0) (W.entryTuple N ω)) μ)
    (hJ : ∀ y q x, (J y).value q x.re x.im = D q (replaceEntry a x y))
    (hderiv : ∀ y (x : ℂ) p, p ∈ cumulantRectangle (L+1,L+1) →
      ∀ s t, |s| ≤ |x.re| → |t| ≤ |x.im| → ‖(J y).value p s t‖ ≤ C (replaceEntry a x y))
    (hCi : Integrable (fun ω => C (W.entryTuple N ω)) μ)
    (hA : Integrable (fun ω => ‖(entryCoordinate c₀ (W.entryTuple N ω a) : ℂ)‖ *
      bivariateTaylorError (L,L) (C (W.entryTuple N ω))
        (W.entryTuple N ω a).re (W.entryTuple N ω a).im) μ)
    (hB : ∀ q ∈ cumulantRectangle (L,L), Integrable (fun ω =>
      bivariateTaylorError (L-q.1,L-q.2) (C (W.entryTuple N ω))
        (W.entryTuple N ω a).re (W.entryTuple N ω a).im) μ) :
    ∃ R : ℂ,
      (∫ ω, (entryCoordinate c₀ (W.entryTuple N ω a) : ℂ) * D (0,0) (W.entryTuple N ω) ∂μ) =
        (∑ q ∈ cumulantTotalOrders L, W.entryCumulantCoefficient N a c₀ q *
          ∫ ω, D q (W.entryTuple N ω) ∂μ) + R ∧
      ‖R‖ ≤ ((∫ ω, ‖(entryCoordinate c₀ (W.entryTuple N ω a) : ℂ)‖ *
        bivariateTaylorError (L,L) (C (W.entryTuple N ω))
          (W.entryTuple N ω a).re (W.entryTuple N ω a).im ∂μ) +
        ∑ q ∈ cumulantRectangle (L,L), ‖W.entryCumulantCoefficient N a c₀ q‖ *
          ∫ ω, bivariateTaylorError (L-q.1,L-q.2) (C (W.entryTuple N ω))
            (W.entryTuple N ω a).re (W.entryTuple N ω a).im ∂μ) +
        ∑ q ∈ cumulantHigherOrders L, ‖W.entryCumulantCoefficient N a c₀ q‖ *
          ∫ ω, C (W.entryTuple N ω) ∂μ := by
  let f := fun j ω => W.entryTuple N ω j
  have hf : ∀ j, Measurable (f j) :=
    fun j => W.measurable_entry N j.1 j.2.1.1 j.2.1.2
  letI := isProbabilityMeasure_map (μ := μ) (hf a).aemeasurable
  letI := isProbabilityMeasure_map (μ := μ) (measurable_entryRest f a hf).aemeasurable
  let A := fun z : EntryIndex k N → ℂ => ‖(entryCoordinate c₀ (z a) : ℂ)‖ *
    bivariateTaylorError (L,L) (C z) (z a).re (z a).im
  let B := fun (q : ℕ × ℕ) (z : EntryIndex k N → ℂ) =>
    bivariateTaylorError (L-q.1,L-q.2) (C z) (z a).re (z a).im
  have hcm : Measurable (fun z : EntryIndex k N → ℂ => entryCoordinate c₀ (z a)) :=
    (measurable_entryCoordinate c₀).comp (measurable_pi_apply a)
  have hAm : Measurable A := by
    dsimp [A]
    unfold bivariateTaylorError
    fun_prop
  have hBm : ∀ q, Measurable (B q) := by
    intro q
    dsimp [B]
    unfold bivariateTaylorError
    fun_prop
  have hiA := integrable_frozen_entry_real f a hf (W.independent_entries N) A hAm hA
  have hiB := fun q hq => integrable_frozen_entry_real f a hf (W.independent_entries N)
    (B q) (hBm q) (hB q hq)
  have hiC := integrable_frozen_entry_real f a hf (W.independent_entries N) C hCm hCi
  have hAae := hiA.prod_left_ae
  have hBae : ∀ᵐ y ∂μ.map (entryRest f a), ∀ q ∈ cumulantRectangle (L,L),
      Integrable (fun x => B q (replaceEntry a x y)) (μ.map (f a)) := by
    apply ae_all_iff.mpr
    intro q
    apply ae_all_iff.mpr
    intro hq
    exact (hiB q hq).prod_left_ae
  have hRint : Integrable (W.frozenEntryErrorBudget N a c₀ L
      (fun y x => C (replaceEntry a x y))) (μ.map (entryRest f a)) := by
    unfold frozenEntryErrorBudget
    apply Integrable.add
    · apply Integrable.add
      · simpa only [A,replaceEntry_same] using hiA.integral_prod_right
      · apply integrable_finset_sum
        intro q hq
        simpa only [B,replaceEntry_same] using ((hiB q hq).integral_prod_right.const_mul
          ‖W.entryCumulantCoefficient N a c₀ q‖)
    · apply integrable_finset_sum
      intro q hq
      exact hiC.integral_prod_right.const_mul _
  obtain ⟨R,hR,hrem⟩ := W.smooth_entry_cumulant_expansion_ae N a c₀ L D J
    (fun y x => C (replaceEntry a x y)) hD hDi hFi hJ hderiv hiC.prod_left_ae
    (by simpa only [A,replaceEntry_same] using hAae)
    (by simpa only [B,replaceEntry_same] using hBae) hRint
  refine ⟨R,hR,?_⟩
  have hAI : (∫ y, ∫ x, A (replaceEntry a x y) ∂μ.map (f a) ∂μ.map (entryRest f a)) =
      ∫ ω, A (W.entryTuple N ω) ∂μ :=
    (integral_freeze_entry_real f a hf (W.independent_entries N) A hAm hA).symm
  have hBI (q) (hq : q ∈ cumulantRectangle (L,L)) :
      (∫ y, ∫ x, B q (replaceEntry a x y) ∂μ.map (f a) ∂μ.map (entryRest f a)) =
        ∫ ω, B q (W.entryTuple N ω) ∂μ :=
    (integral_freeze_entry_real f a hf (W.independent_entries N) (B q) (hBm q) (hB q hq)).symm
  have hCI : (∫ y, ∫ x, C (replaceEntry a x y) ∂μ.map (f a) ∂μ.map (entryRest f a)) =
      ∫ ω, C (W.entryTuple N ω) ∂μ :=
    (integral_freeze_entry_real f a hf (W.independent_entries N) C hCm hCi).symm
  apply hrem.trans_eq
  have he : W.frozenEntryErrorBudget N a c₀ L (fun y x => C (replaceEntry a x y)) =
      fun y => ((∫ x, A (replaceEntry a x y) ∂μ.map (f a)) +
      ∑ q ∈ cumulantRectangle (L,L), ‖W.entryCumulantCoefficient N a c₀ q‖ *
        ∫ x, B q (replaceEntry a x y) ∂μ.map (f a)) +
      ∑ q ∈ cumulantHigherOrders L, ‖W.entryCumulantCoefficient N a c₀ q‖ *
        ∫ x, C (replaceEntry a x y) ∂μ.map (f a) := by
    funext y
    simp only [frozenEntryErrorBudget,A,B,replaceEntry_same]
    rfl
  rw [he]
  change (∫ y, ((∫ x, A (replaceEntry a x y) ∂μ.map (f a)) +
      ∑ q ∈ cumulantRectangle (L,L), ‖W.entryCumulantCoefficient N a c₀ q‖ *
        ∫ x, B q (replaceEntry a x y) ∂μ.map (f a)) +
      ∑ q ∈ cumulantHigherOrders L, ‖W.entryCumulantCoefficient N a c₀ q‖ *
        ∫ x, C (replaceEntry a x y) ∂μ.map (f a) ∂μ.map (entryRest f a)) = _
  have hib : Integrable (fun y => ∑ q ∈ cumulantRectangle (L,L),
      ‖W.entryCumulantCoefficient N a c₀ q‖ * ∫ x, B q (replaceEntry a x y) ∂μ.map (f a))
      (μ.map (entryRest f a)) :=
    integrable_finset_sum _ (fun q hq => (hiB q hq).integral_prod_right.const_mul
      ‖W.entryCumulantCoefficient N a c₀ q‖)
  have hic : Integrable (fun y => ∑ q ∈ cumulantHigherOrders L,
      ‖W.entryCumulantCoefficient N a c₀ q‖ * ∫ x, C (replaceEntry a x y) ∂μ.map (f a))
      (μ.map (entryRest f a)) :=
    integrable_finset_sum _ (fun q _ => hiC.integral_prod_right.const_mul
      ‖W.entryCumulantCoefficient N a c₀ q‖)
  have hadd := integral_add (hiA.integral_prod_right.add hib) hic
  simp only [Pi.add_apply] at hadd
  rw [hadd]
  rw [integral_add hiA.integral_prod_right hib,
    integral_finset_sum _ (fun q hq => (hiB q hq).integral_prod_right.const_mul
      ‖W.entryCumulantCoefficient N a c₀ q‖),
    integral_finset_sum _ (fun q _ => hiC.integral_prod_right.const_mul
      ‖W.entryCumulantCoefficient N a c₀ q‖)]
  simp_rw [integral_const_mul,hCI]
  rw [hAI]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  rw [hBI q hq]

/-- The exceptional-event constant involves only the cumulant budgets, not
any dimension-dependent derivative estimate. -/
def entryExceptionalConstant (L : ℕ) : ℝ :=
  (L+2)*(1+∑ q ∈ cumulantRectangle (L,L), W.entryCumulantBudget q) +
    ∑ q ∈ cumulantHigherOrders L, W.entryCumulantBudget q

theorem entryExceptionalConstant_nonneg (L : ℕ) : 0 ≤ W.entryExceptionalConstant L := by
  unfold entryExceptionalConstant
  exact add_nonneg (mul_nonneg (by positivity)
    (add_nonneg zero_le_one (Finset.sum_nonneg (fun q _ => W.entryCumulantBudget_nonneg q))))
    (Finset.sum_nonneg (fun q _ => W.entryCumulantBudget_nonneg q))

/-- The true Wigner expectation expansion with a localized quantitative
remainder. The majorant can depend on the whole entry tuple, and only its
second weighted moments are needed outside the good event. -/
theorem averaged_entry_cumulant_localized [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 0 < N) (a : EntryIndex k N) (c₀ : Bool) (L : ℕ)
    (D : (ℕ × ℕ) → (EntryIndex k N → ℂ) → ℂ)
    (J : (OtherEntry a → ℂ) → BivariateSmoothJet)
    (C : (EntryIndex k N → ℂ) → ℝ) (G : Set Ω) (C₀ H δ : ℝ)
    (hC : ∀ z, 0 ≤ C z) (hC₀ : 0 ≤ C₀) (hδ : 0 ≤ δ)
    (hCm : Measurable C) (hG : MeasurableSet G)
    (hD : ∀ q ∈ cumulantRectangle (L,L), Measurable (D q))
    (hDi : ∀ q ∈ cumulantRectangle (L,L), Integrable (fun ω => D q (W.entryTuple N ω)) μ)
    (hFi : Integrable (fun ω => (entryCoordinate c₀ (W.entryTuple N ω a) : ℂ) *
      D (0,0) (W.entryTuple N ω)) μ)
    (hJ : ∀ y q x, (J y).value q x.re x.im = D q (replaceEntry a x y))
    (hderiv : ∀ y (x : ℂ) p, p ∈ cumulantRectangle (L+1,L+1) →
      ∀ s t, |s| ≤ |x.re| → |t| ≤ |x.im| → ‖(J y).value p s t‖ ≤ C (replaceEntry a x y))
    (hi₂ : ∀ q, q ≤ 2*L+2 → Integrable
      (fun ω => (C (W.entryTuple N ω) * ‖W.entryTuple N ω a‖ ^ q)^2) μ)
    (hm₂ : ∀ q, q ≤ 2*L+2 →
      (∫ ω, (C (W.entryTuple N ω) * ‖W.entryTuple N ω a‖ ^ q)^2 ∂μ) ≤ H)
    (hgood : ∀ ω ∈ G, C (W.entryTuple N ω) ≤ C₀)
    (hbad : μ Gᶜ ≤ ENNReal.ofReal δ) :
    ∃ R : ℂ,
      (∫ ω, (entryCoordinate c₀ (W.entryTuple N ω a) : ℂ) * D (0,0) (W.entryTuple N ω) ∂μ) =
        (∑ q ∈ cumulantTotalOrders L, W.entryCumulantCoefficient N a c₀ q *
          ∫ ω, D q (W.entryTuple N ω) ∂μ) + R ∧
      ‖R‖ ≤ C₀ * (Real.sqrt N)⁻¹ ^ (L+2) * W.entryRemainderConstant L +
        (Real.sqrt H * Real.sqrt δ) * W.entryExceptionalConstant L := by
  let C' := fun ω => C (W.entryTuple N ω)
  let X := fun ω => (W.entryTuple N ω a).re
  let Y := fun ω => (W.entryTuple N ω a).im
  let Z := fun ω => ‖W.entryTuple N ω a‖
  have hc : Measurable C' := hCm.comp (W.measurable_entryTuple N)
  have hm := W.measurable_entry N a.1 a.2.1.1 a.2.1.2
  have hx : Measurable X := Complex.continuous_re.measurable.comp hm
  have hy : Measurable Y := Complex.continuous_im.measurable.comp hm
  have hz : Measurable Z := hm.norm
  have hiZ (q : ℕ) : Integrable (fun ω => Z ω ^ q) μ :=
    W.moment_integrable N a.1 a.2.1.1 a.2.1.2 q
  have hbZ (q : ℕ) (hq : q ≤ 2*L+2) :
      (∫ ω, Z ω ^ q ∂μ) ≤ (Real.sqrt N)⁻¹ ^ q * W.entryMomentBudget L :=
    W.entry_moment_le_budget L q N hq hN a.1 a.2.1.1 a.2.1.2
  have hT (u v j : ℕ) (h : u+v+j+1 ≤ 2*L+2) :=
    integral_Taylor_error_good_bad (μ := μ) (u,v) j C' X Y Z G C₀
      (Real.sqrt N)⁻¹ (W.entryMomentBudget L) H δ (fun ω => hC _) hC₀
      (inverse_sqrt_entry_scale N hN).1 (inverse_sqrt_entry_scale N hN).2
      (W.entryMomentBudget_nonneg L) hδ hc hx hy hz hG (fun _ => norm_nonneg _)
      (fun ω => Complex.abs_re_le_norm _) (fun ω => Complex.abs_im_le_norm _)
      (fun q _ => hiZ q) (fun q hq => hbZ q (hq.trans h))
      (fun q hq => hi₂ q (hq.trans h)) (fun q hq => hm₂ q (hq.trans h)) hgood hbad
  have hiC : Integrable C' μ := by
    apply MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    simpa [C'] using hi₂ 0 (by omega)
  have hiA : Integrable (fun ω => ‖(entryCoordinate c₀ (W.entryTuple N ω a) : ℂ)‖ *
      bivariateTaylorError (L,L) (C' ω) (X ω) (Y ω)) μ := by
    apply (hT L L 1 (by omega)).1.mono'
    · apply Measurable.aestronglyMeasurable
      have hh := (measurable_entryCoordinate c₀).comp hm
      unfold bivariateTaylorError
      fun_prop
    · apply ae_of_all
      intro ω
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (bivariateTaylorError_nonneg _ _ _ _ (hC _)))]
      simpa only [pow_one] using mul_le_mul_of_nonneg_right
        (norm_entryCoordinate_le c₀ (W.entryTuple N ω a))
        (bivariateTaylorError_nonneg _ _ _ _ (hC _))
  have hiB : ∀ q ∈ cumulantRectangle (L,L), Integrable
      (fun ω => bivariateTaylorError (L-q.1,L-q.2) (C' ω) (X ω) (Y ω)) μ := by
    intro q hq
    simpa only [pow_zero,one_mul] using (hT (L-q.1) (L-q.2) 0 (by omega)).1
  obtain ⟨R,hR,hrem⟩ := W.smooth_entry_cumulant_global_budget N a c₀ L D J C hCm
    hD hDi hFi hJ hderiv hiC hiA hiB
  refine ⟨R,hR,?_⟩
  apply cumulant_remainder_good_bad_bound L C₀ (Real.sqrt N)⁻¹ (W.entryMomentBudget L)
    (Real.sqrt H*Real.sqrt δ)
    (∫ ω, ‖(entryCoordinate c₀ (W.entryTuple N ω a) : ℂ)‖ *
      bivariateTaylorError (L,L) (C' ω) (X ω) (Y ω) ∂μ)
    (∫ ω, C' ω ∂μ) ‖R‖ (W.entryCumulantCoefficient N a c₀)
    (fun q => ∫ ω, bivariateTaylorError (L-q.1,L-q.2) (C' ω) (X ω) (Y ω) ∂μ)
    W.entryCumulantBudget hC₀ (inverse_sqrt_entry_scale N hN).1
    (inverse_sqrt_entry_scale N hN).2 (W.entryMomentBudget_nonneg L) (by positivity)
    (fun q _ => W.entryCumulantBudget_nonneg q)
  · intro q hq
    apply le_trans _ (W.marginal_bivariate_coordinate_cumulant_bound q c₀ false true N hN a)
    unfold entryCumulantCoefficient
    rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    apply div_le_self (norm_nonneg _)
    have hfac (n : ℕ) : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    nlinarith [hfac q.1,hfac q.2]
  · apply (integral_mono_of_nonneg (ae_of_all _ (fun ω =>
      mul_nonneg (norm_nonneg _) (bivariateTaylorError_nonneg _ _ _ _ (hC _))))
      (hT L L 1 (by omega)).1 (ae_of_all _ (fun ω => ?_))).trans
    · simpa using (hT L L 1 (by omega)).2
    · simpa only [pow_one] using mul_le_mul_of_nonneg_right
        (norm_entryCoordinate_le c₀ (W.entryTuple N ω a))
        (bivariateTaylorError_nonneg _ _ _ _ (hC _))
  · intro q hq
    simpa only [pow_zero,one_mul,Nat.add_zero,Nat.cast_add,Nat.cast_ofNat] using
      (hT (L-q.1) (L-q.2) 0 (by omega)).2
  · simpa only [pow_zero,mul_one,integral_const,measureReal_univ_eq_one,one_smul] using
      integral_weight_le_good_moment_add_tail C' Z 0 G C₀ H δ hc hz hG (fun ω => hC _)
        (fun _ => norm_nonneg _) hC₀ hδ (hiZ 0) (hi₂ 0 (by omega)) hgood (hm₂ 0 (by omega)) hbad
  · exact hrem

end WignerInput
end PolynomialWigner
