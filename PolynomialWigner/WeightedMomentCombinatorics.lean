import PolynomialWigner.IndependentMixedMoments
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Weighted finite combinatorics for all-order independent moment bounds.
The estimates retain coefficient square sums rather than replacing them by
an entry count times the largest coefficient. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {ι : Type*} [DecidableEq ι]

/-- Elementary symmetric sums of nonnegative weights are bounded by the
corresponding power sum. The constant does not depend on the number of weights. -/
theorem sum_powersetCard_prod_le_sum_pow (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (s : Finset ι) (r : ℕ) :
    (∑ t ∈ s.powersetCard r, ∏ i ∈ t, b i) ≤ (∑ i ∈ s, b i) ^ r := by
  induction s using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp
  | @insert x s hxs ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hnot (t : Finset ι) {n : ℕ} (ht : t ∈ s.powersetCard n) : x ∉ t :=
        fun hx => hxs ((Finset.mem_powersetCard.mp ht).1 hx)
      have hd : Disjoint (s.powersetCard (r+1)) ((s.powersetCard r).image (insert x)) := by
        apply Finset.disjoint_left.mpr
        intro t ht hu
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hu
        exact hnot _ ht (Finset.mem_insert_self _ _)
      have he : (∑ t ∈ (s.powersetCard r).image (insert x), ∏ i ∈ t, b i) =
          b x * ∑ t ∈ s.powersetCard r, ∏ i ∈ t, b i := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          rw [Finset.prod_insert (hnot t ht)]
        · intro t ht u hu h
          have hh := congrArg (fun v : Finset ι => v.erase x) h
          simpa [Finset.erase_insert, hnot t ht, hnot u hu] using hh
      rw [Finset.powersetCard_succ_insert hxs, Finset.sum_union hd, he,
        Finset.sum_insert hxs]
      have hs : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg (fun i _ => hb i)
      calc
        _ ≤ (∑ i ∈ s, b i) ^ (r+1) + b x * (∑ i ∈ s, b i) ^ r :=
          add_le_add (ih (r+1)) (mul_le_mul_of_nonneg_left (ih r) (hb x))
        _ = (∑ i ∈ s, b i) ^ r * (b x + ∑ i ∈ s, b i) := by rw [pow_succ]; ring
        _ ≤ (b x + ∑ i ∈ s, b i) ^ r * (b x + ∑ i ∈ s, b i) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hs (le_add_of_nonneg_left (hb x)) r) (add_nonneg (hb x) hs)
        _ = _ := (pow_succ _ _).symm

/-- Fiber multiplicity of an index in a finite word. -/
def wordMultiplicity {n : ℕ} (f : Fin n → ι) (i : ι) : ℕ :=
  (Finset.univ.filter (fun j => f j = i)).card

def wordSupport {n : ℕ} (f : Fin n → ι) : Finset ι := Finset.univ.image f

/-- Products along a word regroup into powers indexed by its support. -/
theorem prod_word_eq_prod_support_pow {n : ℕ} (f : Fin n → ι) (b : ι → ℝ) :
    (∏ j, b (f j)) = ∏ i ∈ wordSupport f, b i ^ wordMultiplicity f i := by
  symm
  have h := Finset.prod_fiberwise_of_maps_to'
    (s := (Finset.univ : Finset (Fin n))) (t := wordSupport f)
    (g := f) (fun j _ => Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) b
  simpa only [wordMultiplicity, Finset.prod_const] using h

/-- The sum of support multiplicities is the length of the word. -/
theorem sum_wordMultiplicity {n : ℕ} (f : Fin n → ι) :
    (∑ i ∈ wordSupport f, wordMultiplicity f i) = n := by
  have h := Finset.sum_fiberwise_of_maps_to'
    (s := (Finset.univ : Finset (Fin n))) (t := wordSupport f)
    (g := f) (fun j _ => Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) (fun _ => (1 : ℕ))
  simpa only [wordMultiplicity, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_fin] using h

/-- A word with no singleton labels has at most half as many distinct labels. -/
theorem twice_wordSupport_card_le {n : ℕ} (f : Fin n → ι)
    (hno : ∀ i ∈ wordSupport f, 2 ≤ wordMultiplicity f i) :
    2 * (wordSupport f).card ≤ n := by
  have h := Finset.sum_le_sum hno
  rw [sum_wordMultiplicity] at h
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using h

/-- Support fibers contain at most |s|^n words. -/
theorem card_wordSupport_fiber_le [Fintype ι] (n : ℕ) (s : Finset ι) :
    (Finset.univ.filter (fun f : Fin n → ι => wordSupport f = s)).card ≤ s.card ^ n := by
  let T := Finset.univ.filter (fun f : Fin n → ι => wordSupport f = s)
  let g : ↥T → (Fin n → ↥s) := fun f j => ⟨f.1 j, by
    have hs := (Finset.mem_filter.mp f.2).2
    rw [← hs]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  have hg : Function.Injective g := by
    intro f h he
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (congrFun he j)
  have hc := Fintype.card_le_of_injective g hg
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, T] using hc

/-- A support fiber has at most n^n words, uniformly in the ambient index set. -/
theorem card_wordSupport_fiber_uniform [Fintype ι] (n : ℕ) (s : Finset ι) :
    (Finset.univ.filter (fun f : Fin n → ι => wordSupport f = s)).card ≤ n ^ n := by
  by_cases hs : s.card ≤ n
  · exact (card_wordSupport_fiber_le n s).trans (Nat.pow_le_pow_left hs n)
  · have he : Finset.univ.filter (fun f : Fin n → ι => wordSupport f = s) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro f hf
      have hcard : (wordSupport f).card ≤ n := by
        simpa only [wordSupport, Finset.card_univ, Fintype.card_fin] using
          (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := f))
      rw [(Finset.mem_filter.mp hf).2] at hcard
      exact hs hcard
    simp [he]

/-- With coefficients in the unit interval, every repeated index pays at
least two coefficient factors. -/
theorem prod_word_le_prod_support_sq {n : ℕ} (f : Fin n → ι) (b : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hb₁ : ∀ i, b i ≤ 1)
    (hno : ∀ i ∈ wordSupport f, 2 ≤ wordMultiplicity f i) :
    (∏ j, b (f j)) ≤ ∏ i ∈ wordSupport f, b i ^ 2 := by
  rw [prod_word_eq_prod_support_pow]
  apply Finset.prod_le_prod
  · intro i _
    exact pow_nonneg (hb i) _
  · intro i hi
    exact pow_le_pow_of_le_one (hb i) (hb₁ i) (hno i hi)

/-- Summing over every support costs only an exponential of the square sum,
not an ambient-dimension factor. -/
theorem sum_powerset_prod_sq_le_exp [Fintype ι] (b : ι → ℝ) :
    (∑ s ∈ (Finset.univ : Finset ι).powerset, ∏ i ∈ s, b i ^ 2) ≤
      Real.exp (∑ i, b i ^ 2) := by
  rw [← Finset.prod_one_add]
  calc
    _ ≤ ∏ i, Real.exp (b i ^ 2) := by
      apply Finset.prod_le_prod
      · intro i _
        positivity
      · intro i _
        simpa only [add_comm] using Real.add_one_le_exp (b i ^ 2)
    _ = _ := (Real.exp_sum Finset.univ (fun i => b i ^ 2)).symm

/-- The weighted singleton-free word count is uniform in dimension. This
is the combinatorial source of the ℓ² scale in high-moment concentration. -/
theorem sum_singletonFree_word_weight_le [Fintype ι] (n : ℕ) (b : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hb₂ : (∑ i, b i ^ 2) ≤ 1) :
    (∑ f ∈ Finset.univ.filter (fun f : Fin n → ι =>
        ∀ i ∈ wordSupport f, 2 ≤ wordMultiplicity f i), ∏ j, b (f j)) ≤
      (n ^ n : ℕ) * Real.exp 1 := by
  let G := Finset.univ.filter (fun f : Fin n → ι =>
    ∀ i ∈ wordSupport f, 2 ≤ wordMultiplicity f i)
  have hb₁ (i : ι) : b i ≤ 1 := by
    have hh : b i ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (b j)) (Finset.mem_univ i)).trans hb₂
    nlinarith [hb i]
  have hf : ∀ f ∈ G, wordSupport f ∈ (Finset.univ : Finset ι).powerset := by
    intro f _
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  rw [← Finset.sum_fiberwise_of_maps_to hf (fun f => ∏ j, b (f j))]
  calc
    _ ≤ ∑ s ∈ (Finset.univ : Finset ι).powerset, (n ^ n : ℕ) * ∏ i ∈ s, b i ^ 2 := by
      apply Finset.sum_le_sum
      intro s _
      have hp : 0 ≤ ∏ i ∈ s, b i ^ 2 := Finset.prod_nonneg (fun i _ => sq_nonneg _)
      have hc : (G.filter (fun f => wordSupport f = s)).card ≤ n ^ n := by
        apply (Finset.card_le_card ?_).trans (card_wordSupport_fiber_uniform n s)
        intro f hf
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hf).2⟩
      calc
        _ ≤ ∑ _f ∈ G.filter (fun f => wordSupport f = s), ∏ i ∈ s, b i ^ 2 := by
          apply Finset.sum_le_sum
          intro f hf
          have hgood := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hs := (Finset.mem_filter.mp hf).2
          simpa only [hs] using prod_word_le_prod_support_sq f b hb hb₁ hgood
        _ = ((G.filter (fun f => wordSupport f = s)).card : ℝ) * ∏ i ∈ s, b i ^ 2 := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp
    _ = (n ^ n : ℕ) * ∑ s ∈ (Finset.univ : Finset ι).powerset, ∏ i ∈ s, b i ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ (n ^ n : ℕ) * Real.exp (∑ i, b i ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_powerset_prod_sq_le_exp b) (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb₂) (Nat.cast_nonneg _)

end PolynomialWigner
