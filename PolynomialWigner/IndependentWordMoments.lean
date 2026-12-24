import PolynomialWigner.WeightedMomentCombinatorics

/-! Integrable mixed words, exact regrouping, and uniform mixed-word moment
bounds from the original independent entry moments. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type*} [DecidableEq ι]

/-- Apply conjugation precisely at the marked positions of a mixed word. -/
def conjugateChoice (b : Bool) (z : ℂ) : ℂ := if b then star z else z

@[simp] theorem norm_conjugateChoice (b : Bool) (z : ℂ) : ‖conjugateChoice b z‖ = ‖z‖ := by
  cases b <;> simp [conjugateChoice]

@[simp] theorem conjugateChoice_mul (b : Bool) (z w : ℂ) :
    conjugateChoice b (z*w) = conjugateChoice b z * conjugateChoice b w := by
  cases b <;> simp [conjugateChoice, star_mul, mul_comm]

def mixedWord {n : ℕ} (f : Fin n → ι) (ε : Fin n → Bool) (X : ι → ℂ) : ℂ :=
  ∏ j, conjugateChoice (ε j) (X (f j))

def nonstarMultiplicity {n : ℕ} (f : Fin n → ι) (ε : Fin n → Bool) (i : ι) : ℕ :=
  ((Finset.univ.filter (fun j => f j = i)).filter (fun j => ε j = false)).card

def starMultiplicity {n : ℕ} (f : Fin n → ι) (ε : Fin n → Bool) (i : ι) : ℕ :=
  ((Finset.univ.filter (fun j => f j = i)).filter (fun j => ε j = true)).card

theorem mixed_multiplicity_sum {n : ℕ} (f : Fin n → ι) (ε : Fin n → Bool) (i : ι) :
    nonstarMultiplicity f ε i + starMultiplicity f ε i = wordMultiplicity f i := by
  have he : ((Finset.univ.filter (fun j => f j = i)).filter (fun j => ε j = false)) =
      ((Finset.univ.filter (fun j => f j = i)).filter (fun j => ¬ ε j = true)) := by
    ext j
    cases ε j <;> simp
  rw [nonstarMultiplicity, starMultiplicity, he, add_comm]
  exact Finset.filter_card_add_filter_neg_card_eq_card _

/-- Regroup a mixed word by its independent entry labels. -/
theorem mixedWord_eq_monomial {n : ℕ} (f : Fin n → ι) (ε : Fin n → Bool) (X : ι → ℂ) :
    mixedWord f ε X = ∏ i ∈ wordSupport f,
      (X i ^ nonstarMultiplicity f ε i * star (X i) ^ starMultiplicity f ε i) := by
  have h := Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n))) (t := wordSupport f) (g := f)
    (fun j _ => Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    (fun j => conjugateChoice (ε j) (X (f j)))
  rw [mixedWord, ← h]
  apply Finset.prod_congr rfl
  intro i _
  have he : (∏ j ∈ Finset.univ.filter (fun j => f j = i), conjugateChoice (ε j) (X (f j))) =
      ∏ j ∈ Finset.univ.filter (fun j => f j = i), conjugateChoice (ε j) (X i) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  rw [he]
  simp only [conjugateChoice, Finset.prod_ite, Finset.prod_const]
  have he' : ((Finset.univ.filter (fun j => f j = i)).filter (fun j => ¬ ε j = true)) =
      ((Finset.univ.filter (fun j => f j = i)).filter (fun j => ε j = false)) := by
    ext j
    cases ε j <;> simp
  rw [he']
  exact mul_comm _ _

/-- Integrability of an independent finite complex product. -/
theorem integrable_finset_prod_complex_of_independent
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hInt : ∀ i, Integrable (X i) μ) (s : Finset ι) :
    Integrable (fun ω => ∏ i ∈ s, X i ω) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    have hd := (hi.indepFun_finset_prod_of_not_mem hX his).symm
    have hdi : Integrable (∏ j ∈ s, X j) μ := by
      convert ih using 1
      funext ω
      simp only [Finset.prod_apply]
    have hm := hd.integrable_mul (hInt i) hdi
    convert hm using 1
    funext ω
    simp only [Pi.mul_apply, Finset.prod_apply]

/-- Mixed powers inherit integrability from the moment of their total degree. -/
theorem integrable_complex_mixed_power {X : Ω → ℂ} (hX : Measurable X) (p q : ℕ)
    (hm : Integrable (fun ω => ‖X ω‖ ^ (p+q)) μ) :
    Integrable (fun ω => X ω ^ p * star (X ω) ^ q) μ := by
  apply hm.mono'
  · exact ((hX.pow_const p).mul
      (((continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp hX).pow_const q)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun ω => by simp [norm_mul, norm_pow, ← pow_add])

/-- A mixed word vanishes in expectation whenever one label appears once. -/
theorem integral_mixedWord_zero_of_singleton {n : ℕ}
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (f : Fin n → ι) (ε : Fin n → Bool) (j : ι) (hj : j ∈ wordSupport f)
    (hcount : wordMultiplicity f j = 1) :
    (∫ ω, mixedWord f ε (fun i => X i ω) ∂μ) = 0 := by
  simp_rw [mixedWord_eq_monomial]
  exact integral_mixed_monomial_eq_zero_of_singleton X hX hi hzero
    (wordSupport f) (nonstarMultiplicity f ε) (starMultiplicity f ε) j hj
    ((mixed_multiplicity_sum f ε j).trans hcount)

/-- Every multiplicity is bounded by the length of the word. -/
theorem wordMultiplicity_le_length {n : ℕ} (f : Fin n → ι) (i : ι) :
    wordMultiplicity f i ≤ n := by
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem wordMultiplicity_pos_of_mem {n : ℕ} (f : Fin n → ι) (i : ι)
    (hi : i ∈ wordSupport f) : 0 < wordMultiplicity f i := by
  obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hi
  exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hji⟩⟩

/-- The ordinary norm moments supply integrability for every mixed word. -/
theorem integrable_mixedWord {n : ℕ}
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hm : ∀ i r, r ≤ n → Integrable (fun ω => ‖X i ω‖ ^ r) μ)
    (f : Fin n → ι) (ε : Fin n → Bool) :
    Integrable (fun ω => mixedWord f ε (fun i => X i ω)) μ := by
  simp_rw [mixedWord_eq_monomial]
  apply integrable_finset_prod_complex_of_independent _
    (fun i => ((hX i).pow_const _).mul
      (((continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp (hX i)).pow_const _))
    (independent_mixed_powers X hi _ _)
  intro i
  apply integrable_complex_mixed_power (hX i)
  apply hm
  rw [mixed_multiplicity_sum]
  exact wordMultiplicity_le_length f i

/-- Independence distributes a moment bound over all occurrences of each label. -/
theorem norm_integral_mixedWord_le {n : ℕ}
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ i r, r ≤ n → (∫ ω, ‖X i ω‖ ^ r ∂μ) ≤ B ^ r)
    (f : Fin n → ι) (ε : Fin n → Bool) :
    ‖∫ ω, mixedWord f ε (fun i => X i ω) ∂μ‖ ≤ B ^ n := by
  simp_rw [mixedWord_eq_monomial]
  rw [integral_mixed_monomial X hX hi]
  rw [norm_prod]
  calc
    _ ≤ ∏ i ∈ wordSupport f, B ^ wordMultiplicity f i := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      calc
        _ ≤ ∫ ω, ‖X i ω ^ nonstarMultiplicity f ε i *
            star (X i ω) ^ starMultiplicity f ε i‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ ω, ‖X i ω‖ ^ wordMultiplicity f i ∂μ := by
          congr 1
          funext ω
          simp only [norm_mul,norm_pow,norm_star,← pow_add,mixed_multiplicity_sum]
        _ ≤ _ := hm i _ (wordMultiplicity_le_length f i)
    _ = B ^ n := by rw [Finset.prod_pow_eq_pow_sum, sum_wordMultiplicity]

@[simp] theorem norm_mixedWord {n : ℕ} (f : Fin n → ι) (ε : Fin n → Bool) (a : ι → ℂ) :
    ‖mixedWord f ε a‖ = ∏ j, ‖a (f j)‖ := by simp [mixedWord,norm_prod]

theorem mixedWord_mul {n : ℕ} (f : Fin n → ι) (ε : Fin n → Bool) (a b : ι → ℂ) :
    mixedWord f ε (fun i => a i * b i) = mixedWord f ε a * mixedWord f ε b := by
  simp [mixedWord,Finset.prod_mul_distrib]

/-- The sum of the absolute expectations of all mixed words is controlled
by the coefficient square sum, uniformly in the number of independent entries. -/
theorem sum_norm_integral_weighted_mixedWord_le [Fintype ι] {n : ℕ}
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ i r, r ≤ n → (∫ ω, ‖X i ω‖ ^ r ∂μ) ≤ B ^ r)
    (a : ι → ℂ) (ha : ∑ i, ‖a i‖ ^ 2 ≤ 1) (ε : Fin n → Bool) :
    (∑ f : Fin n → ι, ‖∫ ω, mixedWord f ε (fun i => a i * X i ω) ∂μ‖) ≤
      B ^ n * ((n ^ n : ℕ) : ℝ) * Real.exp 1 := by
  let good : Finset (Fin n → ι) := Finset.univ.filter
    (fun f => ∀ i ∈ wordSupport f, 2 ≤ wordMultiplicity f i)
  have hbad (f : Fin n → ι) (hf : f ∉ good) :
      (∫ ω, mixedWord f ε (fun i => a i * X i ω) ∂μ) = 0 := by
    have hn : ¬ ∀ i ∈ wordSupport f, 2 ≤ wordMultiplicity f i := by
      simpa [good] using hf
    push_neg at hn
    obtain ⟨i,his,hic⟩ := hn
    have hone : wordMultiplicity f i = 1 := by
      have := wordMultiplicity_pos_of_mem f i his
      omega
    simp_rw [mixedWord_mul]
    rw [integral_const_mul,
      integral_mixedWord_zero_of_singleton X hX hi hzero f ε i his hone,mul_zero]
  have he : (∑ f : Fin n → ι, ‖∫ ω, mixedWord f ε (fun i => a i * X i ω) ∂μ‖) =
      ∑ f ∈ good, ‖∫ ω, mixedWord f ε (fun i => a i * X i ω) ∂μ‖ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro f _ hf
    rw [hbad f hf,norm_zero]
  rw [he]
  calc
    _ ≤ ∑ f ∈ good, B ^ n * ∏ j, ‖a (f j)‖ := by
      apply Finset.sum_le_sum
      intro f _
      simp_rw [mixedWord_mul]
      rw [integral_const_mul,norm_mul,norm_mixedWord,mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_integral_mixedWord_le X hX hi B hB hm f ε)
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    _ = B ^ n * (∑ f ∈ good, ∏ j, ‖a (f j)‖) := (Finset.mul_sum _ _ _).symm
    _ ≤ B ^ n * (((n ^ n : ℕ) : ℝ) * Real.exp 1) :=
      mul_le_mul_of_nonneg_left
        (sum_singletonFree_word_weight_le n (fun i => ‖a i‖) (fun _ => norm_nonneg _) ha)
        (pow_nonneg hB _)
    _ = _ := by ring

end PolynomialWigner
