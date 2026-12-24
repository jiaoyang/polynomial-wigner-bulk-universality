import PolynomialWigner.QuadraticDecoupling

/-! All-order off-diagonal quadratic concentration: finite cut averaging,
independence of disjoint entry subfamilies, and the bilinear moment bound. -/
noncomputable section
open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def partitionSet (s : ι → Bool) : Finset ι := Finset.univ.filter (fun i => s i = true)

theorem partitionSum_eq_bilinear (A : ι → ι → ℂ) (x : ι → ℂ) (s : ι → Bool) :
    partitionSum (fun i j => A i j * (x i * star (x j))) s =
      bilinearForm (fun (i : partitionSet s) (j : ↥((partitionSet s)ᶜ)) => A i j)
        (fun i => x i) (fun j => star (x j)) := by
  have hc : (partitionSet s)ᶜ = Finset.univ.filter (fun i => s i = false) := by
    ext i
    cases s i <;> simp [partitionSet]
  simp only [bilinearForm,Finset.sum_mul]
  have he : (∑ i : partitionSet s, ∑ j : ↥((partitionSet s)ᶜ),
      A i j * star (x j) * x i) = ∑ i ∈ partitionSet s, ∑ j ∈ (partitionSet s)ᶜ,
      A i j * star (x j) * x i := by
    calc
      _ = ∑ i : partitionSet s, ∑ j ∈ (partitionSet s)ᶜ, A i j * star (x j) * x i := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_coe_sort ((partitionSet s)ᶜ) (fun j => A i j * star (x j) * x i)
      _ = _ := Finset.sum_coe_sort (partitionSet s)
        (fun i => ∑ j ∈ (partitionSet s)ᶜ, A i j * star (x j) * x i)
  rw [he,hc]
  simp only [partitionSet,Finset.sum_filter,partitionSum,partitionPair]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : s i = true
  · simp only [hi,true_and,if_true]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  · simp [hi]

theorem partition_coefficient_square_sum_le (A : ι → ι → ℂ) (s : ι → Bool) :
    (∑ i : partitionSet s, ∑ j : ↥((partitionSet s)ᶜ), ‖A i j‖ ^ 2) ≤
      ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  have he : (∑ i : partitionSet s, ∑ j : ↥((partitionSet s)ᶜ), ‖A i j‖ ^ 2) =
      ∑ i ∈ partitionSet s, ∑ j ∈ (partitionSet s)ᶜ, ‖A i j‖ ^ 2 := by
    calc
      _ = ∑ i : partitionSet s, ∑ j ∈ (partitionSet s)ᶜ, ‖A i j‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_coe_sort ((partitionSet s)ᶜ) (fun j => ‖A i j‖ ^ 2)
      _ = _ := Finset.sum_coe_sort (partitionSet s) (fun i => ∑ j ∈ (partitionSet s)ᶜ, ‖A i j‖ ^ 2)
  rw [he]
  calc
    _ ≤ ∑ i ∈ partitionSet s, ∑ j, ‖A i j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Each cut is a genuinely decoupled bilinear form in the original variables. -/
theorem partitionQuadratic_high_moment (q : ℕ) (hq : 0 < q)
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hInt : ∀ i r, r ≤ q+q → Integrable (fun ω => ‖X i ω‖ ^ r) μ)
    (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ i r, r ≤ q+q → (∫ ω, ‖X i ω‖ ^ r ∂μ) ≤ B ^ r)
    (A : ι → ι → ℂ) (s : ι → Bool) :
    Integrable (fun ω => ‖partitionSum (fun i j => A i j * (X i ω * star (X j ω))) s‖ ^ (q+q)) μ ∧
      (∫ ω, ‖partitionSum (fun i j => A i j * (X i ω * star (X j ω))) s‖ ^ (q+q) ∂μ) ≤
        (B ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1) ^ 2 *
          (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ q := by
  let S := partitionSet s
  let T := Sᶜ
  have hXY := hi.indepFun_finset S T disjoint_compl_right hX
  have hYm (i : T) : Measurable (fun ω => star (X i ω)) :=
    (continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp (hX i)
  have hYi : iIndepFun (fun (i : T) ω => star (X i ω)) μ :=
    (hi.precomp Subtype.val_injective).comp (fun _ => star)
      (fun _ => continuous_star.measurable)
  have hY0 (i : T) : (∫ ω, star (X i ω) ∂μ) = 0 := by
    change (∫ ω, conj (X i ω) ∂μ) = 0
    rw [integral_conj,hzero,map_zero]
  have hXY' : IndepFun (fun ω (i : S) => X i ω) (fun ω (j : T) => star (X j ω)) μ := by
    have h := hXY.comp measurable_id
      (measurable_pi_lambda _ (fun j => (continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp
        (measurable_pi_apply j)))
    exact h
  have h := independent_bilinear_high_moment q hq
    (fun (i : S) ω => X i ω) (fun i => hX i) (hi.precomp Subtype.val_injective)
    (fun i => hzero i) (fun i r hr => hInt i r hr) B hB (fun i r hr => hm i r hr)
    (fun (j : T) ω => star (X j ω)) hYm hYi hY0
    (fun j r hr => by simpa only [norm_star] using hInt j r hr) B hB
    (fun j r hr => by simpa only [norm_star] using hm j r hr) hXY'
    (fun i j => A i j)
  simp_rw [partitionSum_eq_bilinear]
  refine ⟨h.1,h.2.trans ?_⟩
  rw [← pow_two]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      (partition_coefficient_square_sum_le A s) q) (sq_nonneg _)

/-- The full off-diagonal quadratic form has dimension-independent even
moments at its Hilbert--Schmidt coefficient scale. -/
theorem offDiagonalQuadratic_high_moment (q : ℕ) (hq : 0 < q)
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hInt : ∀ i r, r ≤ q+q → Integrable (fun ω => ‖X i ω‖ ^ r) μ)
    (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ i r, r ≤ q+q → (∫ ω, ‖X i ω‖ ^ r ∂μ) ≤ B ^ r)
    (A : ι → ι → ℂ) :
    Integrable (fun ω => ‖offDiagonalSum (fun i j => A i j * (X i ω * star (X j ω)))‖ ^ (q+q)) μ ∧
      (∫ ω, ‖offDiagonalSum (fun i j => A i j * (X i ω * star (X j ω)))‖ ^ (q+q) ∂μ) ≤
        4 ^ (q+q) * (B ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1) ^ 2 *
          (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ q := by
  let c : ℝ := (Fintype.card (ι → Bool) : ℝ)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hsum : (∑ _s : ι → Bool, c) = 1 := by
    have hn : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [c,hn]
  let Q (ω : Ω) := offDiagonalSum (fun i j => A i j * (X i ω * star (X j ω)))
  let F (s : ι → Bool) (ω : Ω) := ‖partitionSum (fun i j => A i j * (X i ω * star (X j ω))) s‖ ^ (q+q)
  have hcut (s : ι → Bool) := partitionQuadratic_high_moment q hq X hX hi hzero hInt B hB hm A s
  have hrInt : Integrable (fun ω => 4 ^ (q+q) * ∑ s, c * F s ω) μ := by
    apply Integrable.const_mul
    exact integrable_finset_sum _ (fun s _ => (hcut s).1.const_mul c)
  have hpoint (ω : Ω) : ‖Q ω‖ ^ (q+q) ≤ 4 ^ (q+q) * ∑ s, c * F s ω :=
    norm_offDiagonalSum_pow_le_partition_average _ _
  have hQm : Measurable Q := by
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    by_cases hij : i = j
    · simp only [Q,offDiagonalSum,if_pos hij]
      exact measurable_const
    · simp only [if_neg hij]
      exact (((hX i).mul ((continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp (hX j))).const_mul _)
  have hQInt : Integrable (fun ω => ‖Q ω‖ ^ (q+q)) μ := by
    apply hrInt.mono' (hQm.norm.pow_const _).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact hpoint ω)
  refine ⟨hQInt,?_⟩
  calc
    _ ≤ ∫ ω, 4 ^ (q+q) * ∑ s, c * F s ω ∂μ := integral_mono hQInt hrInt hpoint
    _ = 4 ^ (q+q) * ∑ s, c * ∫ ω, F s ω ∂μ := by
      rw [integral_const_mul,integral_finset_sum _ (fun s _ => (hcut s).1.const_mul c)]
      simp_rw [integral_const_mul]
      rfl
    _ ≤ 4 ^ (q+q) * ∑ _s : ι → Bool, c *
        ((B ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1) ^ 2 *
          (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ q) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hcut s).2 hc)
    _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]; ring

end PolynomialWigner
