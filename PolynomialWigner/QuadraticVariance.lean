import PolynomialWigner.IndependentQuadraticVariance
import PolynomialWigner.DiagonalQuadraticVariance

/-! Quantitative L² concentration of full complex quadratic forms, assembled
from the exact independent-entry cancellations. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Partition ordered pairs into the diagonal and the two oriented triangles. -/
def pairTriangleEquiv : (ι × ι) ≃ (ι ⊕ (UpperPair ι ⊕ UpperPair ι)) where
  toFun a := if h : a.1 = a.2 then Sum.inl a.1 else
    if h' : a.1 < a.2 then Sum.inr (Sum.inl ⟨a,h'⟩)
    else Sum.inr (Sum.inr ⟨(a.2,a.1), lt_of_le_of_ne (le_of_not_gt h') (Ne.symm h)⟩)
  invFun a := match a with
    | Sum.inl i => (i,i)
    | Sum.inr (Sum.inl a) => a.1
    | Sum.inr (Sum.inr a) => (a.1.2,a.1.1)
  left_inv := by
    rintro ⟨i,j⟩
    dsimp only
    split_ifs with h h'
    · subst j; rfl
    · rfl
    · rfl
  right_inv := by
    intro a
    rcases a with i | (a | a)
    · simp
    · simp [ne_of_lt a.2, a.2]
    · simp [ne_of_gt a.2, not_lt_of_ge (le_of_lt a.2)]

/-- Exact finite-sum partition of a full matrix. -/
theorem sum_pairs_eq_diagonal_triangles {R : Type*} [AddCommMonoid R] (f : ι → ι → R) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) +
      (∑ a : UpperPair ι, f a.1.1 a.1.2) + (∑ a : UpperPair ι, f a.1.2 a.1.1) := by
  have h := Fintype.sum_equiv (pairTriangleEquiv (ι := ι))
    (fun a : ι × ι => f a.1 a.2)
    (fun a => match a with
      | Sum.inl i => f i i
      | Sum.inr (Sum.inl b) => f b.1.1 b.1.2
      | Sum.inr (Sum.inr b) => f b.1.2 b.1.1)
  have hh := h (fun a => by
    rcases a with ⟨i,j⟩
    simp only [pairTriangleEquiv, Equiv.coe_fn_mk, Prod.fst, Prod.snd]
    split_ifs with hij hlt
    · subst j; rfl
    · rfl
    · rfl)
  simpa only [Fintype.sum_prod_type, Fintype.sum_sum_type, add_assoc] using hh

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A three-term L² inequality with an absolute constant. -/
theorem integral_sq_norm_add_three_le (f g h : Ω → ℂ)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf₂ : Integrable (fun ω => ‖f ω‖ ^ 2) μ)
    (hg₂ : Integrable (fun ω => ‖g ω‖ ^ 2) μ)
    (hh₂ : Integrable (fun ω => ‖h ω‖ ^ 2) μ) :
    (∫ ω, ‖f ω + g ω + h ω‖ ^ 2 ∂μ) ≤
      3 * ((∫ ω, ‖f ω‖ ^ 2 ∂μ) + (∫ ω, ‖g ω‖ ^ 2 ∂μ) + ∫ ω, ‖h ω‖ ^ 2 ∂μ) := by
  have hm : MemLp (fun ω => f ω + g ω + h ω) 2 μ :=
    (((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hf₂).add
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr hg₂)).add
      ((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mpr hh₂)
  have hsum := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  calc
    _ ≤ ∫ ω, 3 * (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2 + ‖h ω‖ ^ 2) ∂μ := by
      apply integral_mono hsum (((hf₂.add hg₂).add hh₂).const_mul 3)
      intro ω
      dsimp only [Pi.add_apply]
      have hn := (norm_add_le (f ω+g ω) (h ω)).trans
        (add_le_add_right (norm_add_le (f ω) (g ω)) _)
      have hpos := norm_nonneg (f ω+g ω+h ω)
      have hpos' := norm_nonneg (f ω)
      have hpos'' := norm_nonneg (g ω)
      have hpos''' := norm_nonneg (h ω)
      have hsq := sq_le_sq₀ hpos (by positivity : 0 ≤ ‖f ω‖+‖g ω‖+‖h ω‖)
      have h1 := sq_nonneg (‖f ω‖-‖g ω‖)
      have h2 := sq_nonneg (‖f ω‖-‖h ω‖)
      have h3 := sq_nonneg (‖g ω‖-‖h ω‖)
      nlinarith [hsq.mpr hn]
    _ = _ := by
      have hfg : Integrable (fun ω => ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) μ := hf₂.add hg₂
      rw [integral_const_mul, integral_add hfg hh₂, integral_add hf₂ hg₂]

/-- The actual centered quadratic form with variance-weighted trace removed. -/
def centeredQuadraticForm (X : ι → Ω → ℂ) (A : Matrix ι ι ℂ) (ω : Ω) : ℂ :=
  (∑ i, ∑ j, A i j * (X i ω * star (X j ω))) -
    ∑ i, A i i * ((∫ ω', ‖X i ω'‖ ^ 2 ∂μ : ℝ) : ℂ)

theorem centeredQuadraticForm_decomposition (X : ι → Ω → ℂ) (A : Matrix ι ι ℂ) (ω : Ω) :
    centeredQuadraticForm (μ := μ) X A ω =
      (∑ i, A i i * diagonalFluctuation (μ := μ) X i ω) +
      (∑ a : UpperPair ι, A a.1.1 a.1.2 * upperPairVariable X a ω) +
      star (∑ a : UpperPair ι, star (A a.1.2 a.1.1) * upperPairVariable X a ω) := by
  unfold centeredQuadraticForm
  rw [sum_pairs_eq_diagonal_triangles]
  simp only [diagonalFluctuation, upperPairVariable, map_sum, star_mul, star_star,
    Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, star_sum]
  have hd (i : ι) : X i ω * star (X i ω) = ((‖X i ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm]; exact Complex.mul_conj _
  simp_rw [hd]
  have hl : (∑ a : UpperPair ι, A a.1.2 a.1.1 * (X a.1.2 ω * star (X a.1.1 ω))) =
      ∑ a : UpperPair ι, X a.1.2 ω * star (X a.1.1 ω) * A a.1.2 a.1.1 := by
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hl]
  abel

/-- Full quadratic-form variance, including arbitrary non-circular entries
and arbitrary complex coefficient matrices. Only the original second and
fourth moments appear; every cancellation was proved from independence. -/
theorem integral_sq_centeredQuadraticForm_le
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i))
    (h₂ : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 2) μ)
    (h₄ : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 4) μ)
    (hi : iIndepFun X μ) (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (A : Matrix ι ι ℂ) :
    (∫ ω, ‖centeredQuadraticForm (μ := μ) X A ω‖ ^ 2 ∂μ) ≤
      3 * ((∑ i, ‖A i i‖ ^ 2 * ∫ ω, ‖X i ω‖ ^ 4 ∂μ) +
        (∑ b : UpperPair ι, ‖A b.1.1 b.1.2‖ ^ 2 *
          ((∫ ω, ‖X b.1.1 ω‖ ^ 2 ∂μ) * ∫ ω, ‖X b.1.2 ω‖ ^ 2 ∂μ)) +
        (∑ b : UpperPair ι, ‖A b.1.2 b.1.1‖ ^ 2 *
          ((∫ ω, ‖X b.1.1 ω‖ ^ 2 ∂μ) * ∫ ω, ‖X b.1.2 ω‖ ^ 2 ∂μ))) := by
  let D : Ω → ℂ := fun ω => ∑ i, A i i * diagonalFluctuation (μ := μ) X i ω
  let U : Ω → ℂ := fun ω => ∑ b : UpperPair ι, A b.1.1 b.1.2 * upperPairVariable X b ω
  let V : Ω → ℂ := fun ω => ∑ b : UpperPair ι, star (A b.1.2 b.1.1) * upperPairVariable X b ω
  have hYm (b : UpperPair ι) : Measurable (upperPairVariable X b) :=
    (hX b.1.1).mul ((continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp (hX b.1.2))
  have hY₂ := upperPairVariable_integrable_sq X hX h₂ hi
  have hDm : Measurable D := Finset.measurable_sum _
    (fun i _ => (diagonalFluctuation_measurable X hX i).const_mul _)
  have hUm : Measurable U := Finset.measurable_sum _ (fun b _ => (hYm b).const_mul _)
  have hVm : Measurable V := Finset.measurable_sum _ (fun b _ => (hYm b).const_mul _)
  have hD₂ : Integrable (fun ω => ‖D ω‖ ^ 2) μ :=
    integrable_sq_norm_sum _ (diagonalFluctuation_measurable X hX)
      (diagonalFluctuation_integrable_sq X h₂ h₄) (fun i => A i i)
  have hU₂ : Integrable (fun ω => ‖U ω‖ ^ 2) μ :=
    integrable_sq_norm_sum _ hYm hY₂ (fun b => A b.1.1 b.1.2)
  have hV₂ : Integrable (fun ω => ‖V ω‖ ^ 2) μ :=
    integrable_sq_norm_sum _ hYm hY₂ (fun b => star (A b.1.2 b.1.1))
  have hh := integral_sq_norm_add_three_le D U (fun ω => star (V ω)) hDm hUm
    ((continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp hVm)
    hD₂ hU₂ (by simpa only [norm_star] using hV₂)
  have he (ω : Ω) : centeredQuadraticForm (μ := μ) X A ω = D ω + U ω + star (V ω) :=
    centeredQuadraticForm_decomposition X A ω
  simp_rw [← he] at hh
  simp only [norm_star] at hh
  have hd := integral_sq_norm_diagonal_quadratic_form_le X hX h₂ h₄ hi (fun i => A i i)
  have hu := integral_sq_norm_upper_quadratic_form X hX h₂ hi hzero (fun b => A b.1.1 b.1.2)
  have hv := integral_sq_norm_upper_quadratic_form X hX h₂ hi hzero (fun b => star (A b.1.2 b.1.1))
  change (∫ ω, ‖D ω‖ ^ 2 ∂μ) ≤ _ at hd
  change (∫ ω, ‖U ω‖ ^ 2 ∂μ) = _ at hu
  change (∫ ω, ‖V ω‖ ^ 2 ∂μ) = _ at hv
  simp only [norm_star] at hv
  rw [hu,hv] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (add_le_add_right hd _) _) (by norm_num))

/-- All terms of the full centered quadratic form are square-integrable
under the actual fourth-moment assumption. -/
theorem centeredQuadraticForm_integrable_sq
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i))
    (h₄ : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 4) μ) (A : Matrix ι ι ℂ) :
    Integrable (fun ω => ‖centeredQuadraticForm (μ := μ) X A ω‖ ^ 2) μ := by
  have hn (i : ι) : MemLp (fun ω => ‖X i ω‖ ^ 2) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm ((hX i).norm.pow_const 2).aestronglyMeasurable).mpr
    simpa only [Real.norm_eq_abs, sq_abs, ← pow_mul] using h₄ i
  have hp (i j : ι) : MemLp (fun ω => X i ω * star (X j ω)) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm
      (((hX i).mul ((continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp
        (hX j))).aestronglyMeasurable)).mpr
    simpa only [norm_mul, norm_star, mul_pow, Function.comp_apply, Pi.mul_apply] using (hn i).integrable_mul (hn j)
  have hs (i : ι) : MemLp (fun ω => ∑ j, A i j * (X i ω * star (X j ω))) 2 μ :=
    memLp_finset_sum _ (fun j _ => (hp i j).const_mul (A i j))
  have hsum := memLp_finset_sum Finset.univ (fun i _ => hs i)
  have hc : MemLp (fun _ : Ω => ∑ i, A i i * ((∫ ω', ‖X i ω'‖ ^ 2 ∂μ : ℝ) : ℂ)) 2 μ :=
    memLp_const _
  exact (memLp_two_iff_integrable_sq_norm (hsum.sub hc).aestronglyMeasurable).mp (hsum.sub hc)

/-- A dimension-free Hilbert--Schmidt variance bound when all variances
are equal. The constant depends only on the normalized fourth moment. -/
theorem integral_sq_centeredQuadraticForm_uniform_le
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i))
    (h₂ : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 2) μ)
    (h₄ : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 4) μ)
    (hi : iIndepFun X μ) (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (v C : ℝ) (hC : 1 ≤ C)
    (hv : ∀ i, (∫ ω, ‖X i ω‖ ^ 2 ∂μ) = v)
    (hfour : ∀ i, (∫ ω, ‖X i ω‖ ^ 4 ∂μ) ≤ C * v ^ 2)
    (A : Matrix ι ι ℂ) :
    (∫ ω, ‖centeredQuadraticForm (μ := μ) X A ω‖ ^ 2 ∂μ) ≤
      3 * C * v ^ 2 * ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  have hh := integral_sq_centeredQuadraticForm_le X hX h₂ h₄ hi hzero A
  simp_rw [hv, ← pow_two] at hh
  have hd : (∑ i, ‖A i i‖ ^ 2 * ∫ ω, ‖X i ω‖ ^ 4 ∂μ) ≤
      C * v ^ 2 * ∑ i, ‖A i i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hfour i) (sq_nonneg ‖A i i‖))
  have hvv : v ^ 2 ≤ C * v ^ 2 := by nlinarith [sq_nonneg v]
  have ht (f : UpperPair ι → ℂ) : (∑ b, ‖f b‖ ^ 2 * v ^ 2) ≤
      C * v ^ 2 * ∑ b, ‖f b‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun b _ => by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hvv (sq_nonneg ‖f b‖))
  calc
    _ ≤ 3 * (C * v ^ 2 * (∑ i, ‖A i i‖ ^ 2) +
        C * v ^ 2 * (∑ b : UpperPair ι, ‖A b.1.1 b.1.2‖ ^ 2) +
        C * v ^ 2 * (∑ b : UpperPair ι, ‖A b.1.2 b.1.1‖ ^ 2)) :=
      hh.trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hd (ht _)) (ht _)) (by norm_num))
    _ = _ := by
      rw [sum_pairs_eq_diagonal_triangles]
      ring

/-- Chebyshev concentration of the full quadratic form at the correct
variance scale. Higher moments are needed to upgrade this to ≺. -/
theorem centeredQuadraticForm_variance_tail
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i))
    (h₂ : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 2) μ)
    (h₄ : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 4) μ)
    (hi : iIndepFun X μ) (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (v C : ℝ) (hC : 1 ≤ C)
    (hv : ∀ i, (∫ ω, ‖X i ω‖ ^ 2 ∂μ) = v)
    (hfour : ∀ i, (∫ ω, ‖X i ω‖ ^ 4 ∂μ) ≤ C * v ^ 2)
    (A : Matrix ι ι ℂ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖centeredQuadraticForm (μ := μ) X A ω‖} ≤
      (3 * C * v ^ 2 * ∑ i, ∑ j, ‖A i j‖ ^ 2) / t ^ 2 := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => ‖centeredQuadraticForm (μ := μ) X A ω‖ ^ 2)
    (ae_of_all μ (fun _ => sq_nonneg _)) (centeredQuadraticForm_integrable_sq X hX h₄ A) (t ^ 2)
  have he : {ω | t ^ 2 ≤ ‖centeredQuadraticForm (μ := μ) X A ω‖ ^ 2} =
      {ω | t ≤ ‖centeredQuadraticForm (μ := μ) X A ω‖} := by
    ext ω
    exact sq_le_sq₀ ht.le (norm_nonneg _)
  rw [he] at hm
  exact (le_div_iff₀ (sq_pos_of_pos ht)).mpr (by
    rw [mul_comm]
    exact hm.trans (integral_sq_centeredQuadraticForm_uniform_le X hX h₂ h₄ hi hzero v C hC hv hfour A))

end PolynomialWigner
