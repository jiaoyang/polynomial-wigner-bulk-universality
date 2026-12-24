import PolynomialWigner.BivariateEntryCumulant
import PolynomialWigner.BivariateTaylor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Freezing one independent Wigner entry

The independent variables are the complex upper-triangular entries. The real
and imaginary parts of a single entry are kept together. Independence gives an
actual product-law decomposition, and Fubini turns a frozen-entry calculation
into an identity for the original ensemble.
-/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner

section IndependentEntries
variable {ι B Ω : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace B] [MeasurableSpace Ω] {μ : Measure Ω}

/-- All entry labels except the entry being differentiated. -/
abbrev OtherEntry (a : ι) := ↥(Finset.univ.erase a)

/-- The frozen coordinates, retaining their original joint law. -/
def entryRest (f : ι → Ω → B) (a : ι) (ω : Ω) : OtherEntry a → B :=
  fun j => f j ω

/-- Insert one entry into a frozen configuration. -/
def replaceEntry (a : ι) (x : B) (y : OtherEntry a → B) : ι → B :=
  fun j => if h : j = a then x else y ⟨j, by simp [h]⟩

@[simp] theorem replaceEntry_same (a : ι) (x : B) (y : OtherEntry a → B) :
    replaceEntry a x y a = x := by simp [replaceEntry]

@[simp] theorem replaceEntry_other (a : ι) (x : B) (y : OtherEntry a → B)
    (j : OtherEntry a) : replaceEntry a x y j = y j := by
  have h : (j : ι) ≠ a := (Finset.mem_erase.mp j.property).1
  simp [replaceEntry, h]

@[simp] theorem replaceEntry_original (f : ι → Ω → B) (a : ι) (ω : Ω) :
    replaceEntry a (f a ω) (entryRest f a ω) = fun j => f j ω := by
  funext j
  by_cases h : j = a <;> simp [replaceEntry, entryRest, h]

@[measurability] theorem measurable_entryRest (f : ι → Ω → B) (a : ι)
    (hf : ∀ j, Measurable (f j)) : Measurable (entryRest f a) :=
  measurable_pi_lambda _ (fun j => hf j)

@[measurability] theorem measurable_replaceEntry (a : ι) :
    Measurable (fun p : B × (OtherEntry a → B) => replaceEntry a p.1 p.2) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = a
  · simpa [replaceEntry, h] using (measurable_fst : Measurable (Prod.fst : B × (OtherEntry a → B) → B))
  · simpa [replaceEntry, h] using
      ((measurable_pi_apply (⟨j, by simp [h]⟩ : OtherEntry a)).comp measurable_snd)

/-- The distinguished entry is independent of the entire frozen configuration. -/
theorem independent_entry_rest (f : ι → Ω → B) (a : ι)
    (hf : ∀ j, Measurable (f j)) (hi : iIndepFun f μ) :
    IndepFun (f a) (entryRest f a) μ := by
  have hdis : Disjoint ({a} : Finset ι) (Finset.univ.erase a) := by simp
  have h := hi.indepFun_finset {a} (Finset.univ.erase a) hdis hf
  have he := h.comp (measurable_pi_apply (⟨a, by simp⟩ : ↥({a} : Finset ι))) measurable_id
  simpa [Function.comp_def, entryRest] using he

/-- The joint law is a product; no independence of coordinates within `B` is used. -/
theorem entry_rest_product_law [IsProbabilityMeasure μ] (f : ι → Ω → B) (a : ι)
    (hf : ∀ j, Measurable (f j)) (hi : iIndepFun f μ) :
    μ.map (fun ω => (f a ω, entryRest f a ω)) =
      (μ.map (f a)).prod (μ.map (entryRest f a)) := by
  exact (indepFun_iff_map_prod_eq_prod_map_map (hf a).aemeasurable
    (measurable_entryRest f a hf).aemeasurable).mp (independent_entry_rest f a hf hi)

/-- The full finite joint law is the product of the actual entry marginals. -/
theorem independent_entry_tuple_law [IsProbabilityMeasure μ]
    (f : ι → Ω → B) (hf : ∀ j, Measurable (f j)) (hi : iIndepFun f μ) :
    μ.map (fun ω j => f j ω) = Measure.pi (fun j => μ.map (f j)) :=
  (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hf j).aemeasurable)).mp hi

/-- Ensemble integrability transfers to the actual entry/rest product law. -/
theorem integrable_frozen_entry [IsProbabilityMeasure μ]
    (f : ι → Ω → B) (a : ι) (hf : ∀ j, Measurable (f j)) (hi : iIndepFun f μ)
    (F : (ι → B) → ℂ) (hF : Measurable F)
    (hFi : Integrable (fun ω => F (fun j => f j ω)) μ) :
    Integrable (fun p : B × (OtherEntry a → B) => F (replaceEntry a p.1 p.2))
      ((μ.map (f a)).prod (μ.map (entryRest f a))) := by
  rw [← entry_rest_product_law f a hf hi]
  apply (integrable_map_measure ((hF.comp (measurable_replaceEntry a)).aestronglyMeasurable)
    ((hf a).prodMk (measurable_entryRest f a hf)).aemeasurable).mpr
  simpa [Function.comp_def] using hFi

/-- The frozen observable is integrable for almost every configuration of the
other entries. This supplies the integrability premise of cumulant expansion. -/
theorem frozen_entry_integrable_ae [IsProbabilityMeasure μ]
    (f : ι → Ω → B) (a : ι) (hf : ∀ j, Measurable (f j)) (hi : iIndepFun f μ)
    (F : (ι → B) → ℂ) (hF : Measurable F)
    (hFi : Integrable (fun ω => F (fun j => f j ω)) μ) :
    ∀ᵐ y ∂μ.map (entryRest f a),
      Integrable (fun x => F (replaceEntry a x y)) (μ.map (f a)) := by
  letI := isProbabilityMeasure_map (μ := μ) (hf a).aemeasurable
  exact (integrable_frozen_entry f a hf hi F hF hFi).prod_left_ae

/-- Fubini's precise entry-freezing identity for the original ensemble. -/
theorem integral_freeze_entry [IsProbabilityMeasure μ]
    (f : ι → Ω → B) (a : ι) (hf : ∀ j, Measurable (f j)) (hi : iIndepFun f μ)
    (F : (ι → B) → ℂ) (hF : Measurable F)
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
  have hprod := integral_prod_symm _ (integrable_frozen_entry f a hf hi F hF hFi)
  rw [← entry_rest_product_law f a hf hi] at hprod
  simpa using hmap.symm.trans hprod

/-- Integrating a finite frozen-entry expansion needs no measurable selection
of its error: the error is the difference of the target and the finite sum.
The result applies in particular to the smooth correlated-block expansion. -/
theorem integrate_frozen_entry_expansion [IsProbabilityMeasure μ]
    {J : Type*} (t : Finset J) (K : J → ℂ)
    (f : ι → Ω → B) (a : ι) (hf : ∀ j, Measurable (f j)) (hi : iIndepFun f μ)
    (F : (ι → B) → ℂ) (D : J → (ι → B) → ℂ)
    (hF : Measurable F) (hD : ∀ j ∈ t, Measurable (D j))
    (hFi : Integrable (fun ω => F (fun j => f j ω)) μ)
    (hDi : ∀ j ∈ t, Integrable (fun ω => D j (fun i => f i ω)) μ)
    (Rbound : (OtherEntry a → B) → ℝ)
    (hRi : Integrable Rbound (μ.map (entryRest f a)))
    (hlocal : ∀ᵐ y ∂μ.map (entryRest f a),
      ‖(∫ x, F (replaceEntry a x y) ∂μ.map (f a)) -
        ∑ j ∈ t, K j * ∫ x, D j (replaceEntry a x y) ∂μ.map (f a)‖ ≤ Rbound y) :
    ∃ R : ℂ,
      (∫ ω, F (fun j => f j ω) ∂μ) =
        (∑ j ∈ t, K j * ∫ ω, D j (fun i => f i ω) ∂μ) + R ∧
      ‖R‖ ≤ ∫ y, Rbound y ∂μ.map (entryRest f a) := by
  letI := isProbabilityMeasure_map (μ := μ) (hf a).aemeasurable
  letI := isProbabilityMeasure_map (μ := μ) (measurable_entryRest f a hf).aemeasurable
  let A := fun y => ∫ x, F (replaceEntry a x y) ∂μ.map (f a)
  let V := fun j y => ∫ x, D j (replaceEntry a x y) ∂μ.map (f a)
  have hAi : Integrable A (μ.map (entryRest f a)) :=
    (integrable_frozen_entry f a hf hi F hF hFi).integral_prod_right
  have hVi : ∀ j ∈ t, Integrable (V j) (μ.map (entryRest f a)) := by
    intro j hj
    exact (integrable_frozen_entry f a hf hi (D j) (hD j hj) (hDi j hj)).integral_prod_right
  refine ⟨∫ y, A y - ∑ j ∈ t, K j * V j y ∂μ.map (entryRest f a), ?_, ?_⟩
  · rw [integral_sub hAi (integrable_finset_sum t (fun j hj => (hVi j hj).const_mul (K j)))]
    rw [integral_finset_sum t (fun j hj => (hVi j hj).const_mul (K j))]
    simp_rw [integral_const_mul]
    have hA : (∫ y, A y ∂μ.map (entryRest f a)) = ∫ ω, F (fun j => f j ω) ∂μ :=
      (integral_freeze_entry f a hf hi F hF hFi).symm
    have hV : ∀ j ∈ t, (∫ y, V j y ∂μ.map (entryRest f a)) =
        ∫ ω, D j (fun i => f i ω) ∂μ := by
      intro j hj
      exact (integral_freeze_entry f a hf hi (D j) (hD j hj) (hDi j hj)).symm
    rw [hA]
    have hs : (∑ j ∈ t, K j * ∫ y, V j y ∂μ.map (entryRest f a)) =
        ∑ j ∈ t, K j * ∫ ω, D j (fun i => f i ω) ∂μ :=
      Finset.sum_congr rfl (fun j hj => congrArg (fun z => K j * z) (hV j hj))
    rw [hs]
    ring
  · exact norm_integral_le_of_norm_le hRi hlocal

end IndependentEntries

section PushforwardCumulants
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  (μ : Measure A) (f : A → B) (hf : Measurable f)
  (X Y h₀ : B → ℂ) (hX : Measurable X) (hY : Measurable Y) (hh : Measurable h₀)

include hf hX hY in
/-- Joint moments depend only on the joint law, including dependent coordinates. -/
theorem bivariateMoment_map (p : ℕ × ℕ) :
    bivariateMoment (μ.map f) X Y p = bivariateMoment μ (X ∘ f) (Y ∘ f) p := by
  exact integral_map hf.aemeasurable ((hX.pow_const p.1).mul (hY.pow_const p.2)).aestronglyMeasurable

include hf hX hY hh in
theorem distinguishedBivariateMoment_map (p : ℕ × ℕ) :
    distinguishedBivariateMoment (μ.map f) h₀ X Y p =
      distinguishedBivariateMoment μ (h₀ ∘ f) (X ∘ f) (Y ∘ f) p := by
  exact integral_map hf.aemeasurable
    (hh.mul ((hX.pow_const p.1).mul (hY.pow_const p.2))).aestronglyMeasurable

include hf hX hY hh in
/-- The cumulants computed in a frozen marginal are exactly the original
ensemble entry cumulants; freezing does not introduce new coefficients. -/
theorem bivariateCumulant_map (p : ℕ × ℕ) :
    bivariateCumulant (bivariateMoment (μ.map f) X Y)
      (distinguishedBivariateMoment (μ.map f) h₀ X Y) p =
    bivariateCumulant (bivariateMoment μ (X ∘ f) (Y ∘ f))
      (distinguishedBivariateMoment μ (h₀ ∘ f) (X ∘ f) (Y ∘ f)) p := by
  have hm := funext (bivariateMoment_map μ f hf X Y hX hY)
  have hd := funext (distinguishedBivariateMoment_map μ f hf X Y h₀ hX hY hh)
  rw [hm,hd]
end PushforwardCumulants

local instance {N : ℕ} : MeasurableSpace (Matrix (Fin N) (Fin N) ℂ) :=
  inferInstanceAs (MeasurableSpace (Fin N → Fin N → ℂ))

/-- Recover the whole Hermitian matrix tuple from its independent upper entries.
Diagonal entries retain their given value. -/
def matricesFromEntries {k N : ℕ} (z : EntryIndex k N → ℂ) :
    Fin k → Matrix (Fin N) (Fin N) ℂ :=
  fun r i j => if h : i ≤ j then z (r, ⟨(i,j),h⟩)
    else star (z (r, ⟨(j,i),le_of_not_ge h⟩))

@[measurability] theorem measurable_matricesFromEntries {k N : ℕ} :
    Measurable (matricesFromEntries : (EntryIndex k N → ℂ) →
      Fin k → Matrix (Fin N) (Fin N) ℂ) := by
  apply measurable_pi_lambda
  intro r
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  by_cases h : i ≤ j
  · simpa [matricesFromEntries,h] using
      (measurable_pi_apply ((r, ⟨(i,j),h⟩) : EntryIndex k N) :
        Measurable (fun z : EntryIndex k N → ℂ => z (r, ⟨(i,j),h⟩)))
  · simpa [matricesFromEntries,h] using
      (Complex.continuous_conj.measurable.comp
        (measurable_pi_apply ((r, ⟨(j,i),le_of_not_ge h⟩) : EntryIndex k N)) :
        Measurable (fun z : EntryIndex k N → ℂ => star (z (r, ⟨(j,i),le_of_not_ge h⟩))))

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The independent complex coordinates of the actual Wigner input. -/
def entryTuple (N : ℕ) (ω : Ω) : EntryIndex k N → ℂ :=
  fun a => W.X N a.1 ω a.2.1.1 a.2.1.2

@[measurability] theorem measurable_entryTuple (N : ℕ) : Measurable (W.entryTuple N) :=
  measurable_pi_lambda _ (fun a => W.measurable_entry N a.1 a.2.1.1 a.2.1.2)

/-- Hermitian symmetry proves that no matrix entries are lost by freezing only
upper-triangular complex coordinates. -/
@[simp] theorem matricesFromEntries_entryTuple (N : ℕ) (ω : Ω) :
    matricesFromEntries (W.entryTuple N ω) = fun r => W.X N r ω := by
  funext r i j
  by_cases h : i ≤ j
  · simp [matricesFromEntries,entryTuple,h]
  · have hh := congrFun (congrFun (W.hermitian N r ω) i) j
    simpa [matricesFromEntries,entryTuple,h,Matrix.conjTranspose_apply] using hh

/-- The law of all independent entries is their finite product law. -/
theorem entryTuple_law [IsProbabilityMeasure μ] (N : ℕ) :
    μ.map (W.entryTuple N) = Measure.pi
      (fun a : EntryIndex k N => μ.map (fun ω => W.entryTuple N ω a)) := by
  exact independent_entry_tuple_law _
    (fun a => W.measurable_entry N a.1 a.2.1.1 a.2.1.2) (W.independent_entries N)

/-- Joint coordinate cumulants in the single-entry marginal retain the exact
`N^{-(|p|+1)/2}` estimate proved for the original Wigner ensemble. -/
theorem marginal_bivariate_coordinate_cumulant_bound
    (p : ℕ × ℕ) (c₀ c d : Bool) (N : ℕ) (hN : 0 < N) (a : EntryIndex k N) :
    ‖bivariateCumulant
      (bivariateMoment (μ.map (fun ω => W.entryTuple N ω a))
        (fun z => (entryCoordinate c z : ℂ)) (fun z => (entryCoordinate d z : ℂ)))
      (distinguishedBivariateMoment (μ.map (fun ω => W.entryTuple N ω a))
        (fun z => (entryCoordinate c₀ z : ℂ))
        (fun z => (entryCoordinate c z : ℂ)) (fun z => (entryCoordinate d z : ℂ))) p‖ ≤
      (Real.sqrt N)⁻¹ ^ (p.1+p.2+1) *
        bivariateCumulantMajorant (fun q => W.entryMomentConstant (q.1+q.2))
          (fun q => W.entryMomentConstant (q.1+q.2+1)) p := by
  have hm := bivariateCumulant_map μ (fun ω => W.entryTuple N ω a)
    (W.measurable_entry N a.1 a.2.1.1 a.2.1.2)
    (fun z => (entryCoordinate c z : ℂ)) (fun z => (entryCoordinate d z : ℂ))
    (fun z => (entryCoordinate c₀ z : ℂ))
    (Complex.measurable_ofReal.comp (measurable_entryCoordinate c))
    (Complex.measurable_ofReal.comp (measurable_entryCoordinate d))
    (Complex.measurable_ofReal.comp (measurable_entryCoordinate c₀)) p
  exact (congrArg norm hm).le.trans
    (W.bivariate_coordinate_cumulant_bound p c₀ c d N hN a.1 a.2.1.1 a.2.1.2)

/-- Mixed moments needed by the frozen smooth expansion are automatically
integrable under each actual entry marginal. -/
theorem marginal_bivariate_coordinate_integrable
    (p : ℕ × ℕ) (c d : Bool) (N : ℕ) (a : EntryIndex k N) :
    Integrable (fun z => (entryCoordinate c z : ℂ) ^ p.1 *
      (entryCoordinate d z : ℂ) ^ p.2) (μ.map (fun ω => W.entryTuple N ω a)) := by
  apply (integrable_map_measure
    (((Complex.measurable_ofReal.comp (measurable_entryCoordinate c)).pow_const p.1).mul
      ((Complex.measurable_ofReal.comp (measurable_entryCoordinate d)).pow_const p.2)).aestronglyMeasurable
    (W.measurable_entry N a.1 a.2.1.1 a.2.1.2).aemeasurable).mpr
  exact W.bivariate_coordinate_integrable p c d N a.1 a.2.1.1 a.2.1.2

theorem marginal_distinguished_bivariate_coordinate_integrable
    (p : ℕ × ℕ) (c₀ c d : Bool) (N : ℕ) (a : EntryIndex k N) :
    Integrable (fun z => (entryCoordinate c₀ z : ℂ) *
      ((entryCoordinate c z : ℂ) ^ p.1 * (entryCoordinate d z : ℂ) ^ p.2))
        (μ.map (fun ω => W.entryTuple N ω a)) := by
  apply (integrable_map_measure
    ((Complex.measurable_ofReal.comp (measurable_entryCoordinate c₀)).mul
      (((Complex.measurable_ofReal.comp (measurable_entryCoordinate c)).pow_const p.1).mul
        ((Complex.measurable_ofReal.comp (measurable_entryCoordinate d)).pow_const p.2))).aestronglyMeasurable
    (W.measurable_entry N a.1 a.2.1.1 a.2.1.2).aemeasurable).mpr
  exact W.distinguished_bivariate_coordinate_integrable p c₀ c d N a.1 a.2.1.1 a.2.1.2

/-- Actual Wigner expectations can be computed with one complex entry free
and all other entries frozen. This is the conditioning step in Lemma 3.8. -/
theorem integral_freeze_entryTuple [IsProbabilityMeasure μ] (N : ℕ) (a : EntryIndex k N)
    (F : (EntryIndex k N → ℂ) → ℂ) (hF : Measurable F)
    (hFi : Integrable (fun ω => F (W.entryTuple N ω)) μ) :
    (∫ ω, F (W.entryTuple N ω) ∂μ) =
      ∫ y, ∫ x, F (replaceEntry a x y)
        ∂μ.map (fun ω => W.entryTuple N ω a)
        ∂μ.map (entryRest (fun j ω => W.entryTuple N ω j) a) := by
  exact integral_freeze_entry _ a
    (fun j => W.measurable_entry N j.1 j.2.1.1 j.2.1.2)
    (W.independent_entries N) F hF hFi

/-- The same identity applies to observables of the full matrices, including
resolvents, by the proved Hermitian reconstruction identity. -/
theorem integral_freeze_matrixObservable [IsProbabilityMeasure μ]
    (N : ℕ) (a : EntryIndex k N)
    (F : (Fin k → Matrix (Fin N) (Fin N) ℂ) → ℂ) (hF : Measurable F)
    (hFi : Integrable (fun ω => F (fun r => W.X N r ω)) μ) :
    (∫ ω, F (fun r => W.X N r ω) ∂μ) =
      ∫ y, ∫ x, F (matricesFromEntries (replaceEntry a x y))
        ∂μ.map (fun ω => W.entryTuple N ω a)
        ∂μ.map (entryRest (fun j ω => W.entryTuple N ω j) a) := by
  have h := W.integral_freeze_entryTuple N a (F ∘ matricesFromEntries)
    (hF.comp measurable_matricesFromEntries) (by simpa [Function.comp_def] using hFi)
  simpa [Function.comp_def] using h

/-- The cumulant coefficient of the real/imaginary block under its actual
single-entry marginal, including the two coordinate factorials. -/
def entryCumulantCoefficient (N : ℕ) (a : EntryIndex k N) (c₀ : Bool) (q : ℕ × ℕ) : ℂ :=
  bivariateCumulant
    (bivariateMoment (μ.map (fun ω => W.entryTuple N ω a))
      (fun z => (z.re : ℂ)) (fun z => (z.im : ℂ)))
    (distinguishedBivariateMoment (μ.map (fun ω => W.entryTuple N ω a))
      (fun z => (entryCoordinate c₀ z : ℂ))
      (fun z => (z.re : ℂ)) (fun z => (z.im : ℂ))) q /
        ((q.1.factorial : ℂ) * (q.2.factorial : ℂ))

/-- The explicit local error budget after freezing the other entries. -/
def frozenEntryErrorBudget (N : ℕ) (a : EntryIndex k N) (c₀ : Bool) (L : ℕ)
    (C : (OtherEntry a → ℂ) → ℂ → ℝ) (y : OtherEntry a → ℂ) : ℝ :=
  ((∫ x, ‖(entryCoordinate c₀ x : ℂ)‖ * bivariateTaylorError (L,L) (C y x) x.re x.im
      ∂μ.map (fun ω => W.entryTuple N ω a)) +
    ∑ q ∈ cumulantRectangle (L,L), ‖W.entryCumulantCoefficient N a c₀ q‖ *
      ∫ x, bivariateTaylorError (L-q.1,L-q.2) (C y x) x.re x.im
        ∂μ.map (fun ω => W.entryTuple N ω a)) +
    ∑ q ∈ cumulantHigherOrders L, ‖W.entryCumulantCoefficient N a c₀ q‖ *
      ∫ x, C y x ∂μ.map (fun ω => W.entryTuple N ω a)

/-- Smooth cumulant expansion for an observable of the actual Wigner ensemble.
The derivatives are certified by `BivariateSmoothJet` after freezing other
entries. Independence, all mixed coordinate moments, and Fubini are proved
from `WignerInput`; the remaining premises concern the smooth observable and
its Taylor majorant. No independence of real and imaginary coordinates is
needed. -/
theorem smooth_entry_cumulant_expansion [IsProbabilityMeasure μ]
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
    (hCi : ∀ y, Integrable (C y) (μ.map (fun ω => W.entryTuple N ω a)))
    (hA : ∀ y, Integrable
      (fun x => ‖(entryCoordinate c₀ x : ℂ)‖ * bivariateTaylorError (L,L) (C y x) x.re x.im)
        (μ.map (fun ω => W.entryTuple N ω a)))
    (hB : ∀ y q, q ∈ cumulantRectangle (L,L) → Integrable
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
  filter_upwards [hFae,hDae] with y hfy hdy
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
    hjf hjD (hC y) (hCi y) (hA y) (hB y)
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

end WignerInput
end PolynomialWigner
