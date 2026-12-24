import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Joint cumulants by the distinguished-block recursion

The labels in a finite set represent occurrences, not coordinate values. Thus
several labels can denote the same coordinate, and no independence of the
coordinates of one entry block is required. This is the moment--cumulant
recursion obtained by grouping set partitions according to the block containing
the distinguished occurrence. It is defined recursively from moments, rather
than supplied as an identity hypothesis.
-/

noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

section Algebra
variable {ι : Type*} [DecidableEq ι]

/-- Joint cumulant of a distinguished variable and the labeled factors in `s`.
`m s` is the ordinary product moment, and `d s` is the product moment with the
distinguished variable inserted. -/
def jointCumulant (m d : Finset ι → ℂ) (s : Finset ι) : ℂ :=
  d s - ∑ t ∈ s.powerset,
    if _h : t ⊂ s then jointCumulant m d t * m (s \ t) else 0
termination_by s.card
decreasing_by exact Finset.card_lt_card _h

@[simp] theorem jointCumulant_empty (m d : Finset ι → ℂ) :
    jointCumulant m d ∅ = d ∅ := by
  rw [jointCumulant]
  simp

/-- The exact distinguished-block moment--cumulant identity. It holds for any
number of factors and allows all repetitions of the underlying coordinates. -/
theorem jointCumulant_expansion (m d : Finset ι → ℂ) (hm : m ∅ = 1)
    (s : Finset ι) :
    d s = ∑ t ∈ s.powerset, jointCumulant m d t * m (s \ t) := by
  have hs : s ∈ s.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  have hsplit := Finset.sum_erase_add (s := s.powerset)
    (f := fun t => jointCumulant m d t * m (s \ t)) hs
  have heq : (∑ t ∈ s.powerset,
      if _h : t ⊂ s then jointCumulant m d t * m (s \ t) else 0) =
      ∑ t ∈ s.powerset.erase s, jointCumulant m d t * m (s \ t) := by
    rw [← Finset.sum_erase_add (s := s.powerset) (a := s)
      (f := fun t => if _h : t ⊂ s then jointCumulant m d t * m (s \ t) else 0) hs]
    have hn : ¬s ⊂ s := by simp [Finset.ssubset_iff_subset_ne]
    simp only [hn, ↓reduceDIte, add_zero]
    apply Finset.sum_congr rfl
    intro t ht
    have hts : t ⊂ s := lt_of_le_of_ne
      (Finset.mem_powerset.mp (Finset.mem_of_mem_erase ht)) (Finset.ne_of_mem_erase ht)
    simp only [hts, ↓reduceDIte]
  have hr := jointCumulant.eq_1 m d s
  rw [heq] at hr
  simp only [Finset.sdiff_self, hm, mul_one] at hsplit
  linear_combination hsplit - hr

/-- For a centered distinguished variable the order-one term vanishes, which
is why the entry-block expansion starts with a second cumulant. -/
theorem jointCumulant_expansion_centered (m d : Finset ι → ℂ) (hm : m ∅ = 1)
    (hd : d ∅ = 0) (s : Finset ι) :
    d s = ∑ t ∈ s.powerset.erase ∅, jointCumulant m d t * m (s \ t) := by
  rw [jointCumulant_expansion m d hm]
  have hs : (∅ : Finset ι) ∈ s.powerset := by simp
  rw [← Finset.sum_erase_add (s := s.powerset) (a := ∅)
    (f := fun t => jointCumulant m d t * m (s \ t)) hs]
  simp [hd]

/-- Second joint cumulants are covariances, with no independence assumption. -/
theorem jointCumulant_singleton (m d : Finset ι → ℂ) (i : ι) :
    jointCumulant m d {i} = d {i} - d ∅ * m {i} := by
  have hp : ({i} : Finset ι).powerset = {∅, {i}} := by
    ext t
    simp [Finset.subset_singleton_iff]
  have hn : (∅ : Finset ι) ≠ {i} := (Finset.singleton_ne_empty i).symm
  rw [jointCumulant, hp]
  rw [Finset.sum_insert (by simpa using hn)]
  simp [Finset.ssubset_iff_subset_ne, hn]

/-- Cumulants have total degree equal to their order under a common scaling of
all entry coordinates. -/
theorem jointCumulant_homogeneous (m d : Finset ι → ℂ) (a : ℂ) (s : Finset ι) :
    jointCumulant (fun t => a ^ t.card * m t)
      (fun t => a ^ (t.card + 1) * d t) s =
      a ^ (s.card + 1) * jointCumulant m d s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [jointCumulant, jointCumulant, mul_sub, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hts : t ⊂ s
    · simp only [hts, ↓reduceDIte, ih t hts]
      have hc : t.card + (s \ t).card = s.card := by
        rw [add_comm]
        exact Finset.card_sdiff_add_card_eq_card hts.1
      calc
        (a ^ (t.card + 1) * jointCumulant m d t) * (a ^ (s \ t).card * m (s \ t)) =
            a ^ (t.card + (s \ t).card + 1) * (jointCumulant m d t * m (s \ t)) := by
          rw [show t.card + (s \ t).card + 1 = (t.card + 1) + (s \ t).card by omega,
            pow_add]
          ring
        _ = _ := by rw [hc]
    · simp [hts]

/-- A positive recursive polynomial in moment bounds which controls the joint
cumulant. For fixed order it involves only finitely many moment constants. -/
def jointCumulantMajorant (M D : Finset ι → ℝ) (s : Finset ι) : ℝ :=
  D s + ∑ t ∈ s.powerset,
    if _h : t ⊂ s then jointCumulantMajorant M D t * M (s \ t) else 0
termination_by s.card
decreasing_by exact Finset.card_lt_card _h

/-- Every joint cumulant is bounded by a finite polynomial in the absolute
moments of no higher total order. -/
theorem norm_jointCumulant_le (m d : Finset ι → ℂ) (M D : Finset ι → ℝ)
    (hm : ∀ t, ‖m t‖ ≤ M t) (hd : ∀ t, ‖d t‖ ≤ D t) (s : Finset ι) :
    ‖jointCumulant m d s‖ ≤ jointCumulantMajorant M D s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [jointCumulant, jointCumulantMajorant]
    apply (norm_sub_le _ _).trans
    apply add_le_add (hd s)
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro t ht
    by_cases hts : t ⊂ s
    · simp only [hts, ↓reduceDIte, norm_mul]
      exact mul_le_mul (ih t hts) (hm (s \ t)) (norm_nonneg _)
        ((norm_nonneg _).trans (ih t hts))
    · simp [hts]

/-- Quantitative joint-cumulant bound at a common entry scale `r`. Taking
`r = N⁻¹ᐟ²` gives the `N^{-(ℓ+1)/2}` bound in Lemma 3.8. The constant is
an explicitly defined finite polynomial in the input moment constants. -/
theorem norm_jointCumulant_le_scaled (m d : Finset ι → ℂ) (M D : Finset ι → ℝ)
    (r : ℝ) (hm : ∀ t, ‖m t‖ ≤ r ^ t.card * M t)
    (hd : ∀ t, ‖d t‖ ≤ r ^ (t.card + 1) * D t) (s : Finset ι) :
    ‖jointCumulant m d s‖ ≤ r ^ (s.card + 1) * jointCumulantMajorant M D s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [jointCumulant, jointCumulantMajorant, mul_add, Finset.mul_sum]
    apply (norm_sub_le _ _).trans
    apply add_le_add (hd s)
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro t ht
    by_cases hts : t ⊂ s
    · simp only [hts, ↓reduceDIte, norm_mul]
      have hc : t.card + (s \ t).card = s.card := by
        rw [add_comm]
        exact Finset.card_sdiff_add_card_eq_card hts.1
      calc
        ‖jointCumulant m d t‖ * ‖m (s \ t)‖ ≤
            (r ^ (t.card + 1) * jointCumulantMajorant M D t) *
              (r ^ (s \ t).card * M (s \ t)) :=
          mul_le_mul (ih t hts) (hm (s \ t)) (norm_nonneg _)
            ((norm_nonneg _).trans (ih t hts))
        _ = r ^ (t.card + (s \ t).card + 1) *
              (jointCumulantMajorant M D t * M (s \ t)) := by
          rw [show t.card + (s \ t).card + 1 = (t.card + 1) + (s \ t).card by omega,
            pow_add]
          ring
        _ = _ := by rw [hc]
    · simp [hts]

end Algebra

section RandomVariables
variable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
variable (μ : Measure Ω) (h₀ : Ω → ℂ) (h : ι → Ω → ℂ)

/-- A labeled product moment; labels allow repeated coordinates. -/
def blockMoment (s : Finset ι) : ℂ := ∫ ω, ∏ i ∈ s, h i ω ∂μ

/-- A product moment with one distinguished occurrence. -/
def distinguishedBlockMoment (s : Finset ι) : ℂ :=
  ∫ ω, h₀ ω * ∏ i ∈ s, h i ω ∂μ

/-- The joint cumulant of a finite entry block, constructed from its moments. -/
def entryBlockCumulant (s : Finset ι) : ℂ :=
  jointCumulant (blockMoment μ h) (distinguishedBlockMoment μ h₀ h) s

omit [DecidableEq ι] in
@[simp] theorem blockMoment_empty [IsProbabilityMeasure μ] : blockMoment μ h ∅ = 1 := by
  simp [blockMoment]

omit [DecidableEq ι] in
@[simp] theorem distinguishedBlockMoment_empty :
    distinguishedBlockMoment μ h₀ h ∅ = ∫ ω, h₀ ω ∂μ := by
  simp [distinguishedBlockMoment]

/-- The exact all-orders monomial case of the entry-block cumulant expansion,
including dependent scalar coordinates of a single complex entry. -/
theorem entryBlockCumulant_monomial [IsProbabilityMeasure μ] (s : Finset ι) :
    (∫ ω, h₀ ω * ∏ i ∈ s, h i ω ∂μ) =
      ∑ t ∈ s.powerset, entryBlockCumulant μ h₀ h t *
        (∫ ω, ∏ i ∈ s \ t, h i ω ∂μ) := by
  exact jointCumulant_expansion (blockMoment μ h) (distinguishedBlockMoment μ h₀ h)
    (blockMoment_empty μ h) s

/-- For a centered entry the same exact monomial identity starts at order two. -/
theorem entryBlockCumulant_monomial_centered [IsProbabilityMeasure μ]
    (hc : (∫ ω, h₀ ω ∂μ) = 0) (s : Finset ι) :
    (∫ ω, h₀ ω * ∏ i ∈ s, h i ω ∂μ) =
      ∑ t ∈ s.powerset.erase ∅, entryBlockCumulant μ h₀ h t *
        (∫ ω, ∏ i ∈ s \ t, h i ω ∂μ) := by
  exact jointCumulant_expansion_centered (blockMoment μ h) (distinguishedBlockMoment μ h₀ h)
    (blockMoment_empty μ h)
    (by simpa using hc) s

/-- Exact zero-remainder expansion for any finite linear combination of
monomials. Integrability is required only for the terms actually integrated. -/
theorem entryBlockCumulant_polynomial [IsProbabilityMeasure μ]
    {J : Type*} (q : Finset J) (c : J → ℂ) (s : J → Finset ι)
    (hi : ∀ j ∈ q, Integrable (fun ω => h₀ ω * ∏ i ∈ s j, h i ω) μ) :
    (∫ ω, h₀ ω * ∑ j ∈ q, c j * ∏ i ∈ s j, h i ω ∂μ) =
      ∑ j ∈ q, c j * ∑ t ∈ (s j).powerset, entryBlockCumulant μ h₀ h t *
        (∫ ω, ∏ i ∈ s j \ t, h i ω ∂μ) := by
  simp_rw [Finset.mul_sum, show ∀ j ω, h₀ ω * (c j * ∏ i ∈ s j, h i ω) =
    c j * (h₀ ω * ∏ i ∈ s j, h i ω) by intros; ring]
  rw [integral_finset_sum _ (fun j hj => (hi j hj).const_mul (c j))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_const_mul, entryBlockCumulant_monomial, Finset.mul_sum]

omit [DecidableEq ι] in
/-- Common scaling of the block coordinates scales every product moment by
its total degree. -/
theorem blockMoment_scale (a : ℂ) (s : Finset ι) :
    blockMoment μ (fun i ω => a * h i ω) s = a ^ s.card * blockMoment μ h s := by
  simp [blockMoment, Finset.prod_mul_distrib, integral_const_mul]

omit [DecidableEq ι] in
/-- Distinguished product moments have one additional degree. -/
theorem distinguishedBlockMoment_scale (a : ℂ) (s : Finset ι) :
    distinguishedBlockMoment μ (fun ω => a * h₀ ω) (fun i ω => a * h i ω) s =
      a ^ (s.card + 1) * distinguishedBlockMoment μ h₀ h s := by
  simp only [distinguishedBlockMoment, Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [show ∀ ω, (a * h₀ ω) * (a ^ s.card * ∏ i ∈ s, h i ω) =
    a ^ (s.card + 1) * (h₀ ω * ∏ i ∈ s, h i ω) by intros; rw [pow_succ]; ring]
  exact integral_const_mul _ _

/-- Joint cumulants of the actual block distribution obey exact homogeneity. -/
theorem entryBlockCumulant_scale (a : ℂ) (s : Finset ι) :
    entryBlockCumulant μ (fun ω => a * h₀ ω) (fun i ω => a * h i ω) s =
      a ^ (s.card + 1) * entryBlockCumulant μ h₀ h s := by
  unfold entryBlockCumulant
  simp_rw [show blockMoment μ (fun i ω => a * h i ω) =
    (fun t => a ^ t.card * blockMoment μ h t) by funext t; exact blockMoment_scale μ h a t]
  simp_rw [show distinguishedBlockMoment μ (fun ω => a * h₀ ω) (fun i ω => a * h i ω) =
    (fun t => a ^ (t.card + 1) * distinguishedBlockMoment μ h₀ h t) by
      funext t; exact distinguishedBlockMoment_scale μ h₀ h a t]
  exact jointCumulant_homogeneous _ _ _ _

end RandomVariables

end PolynomialWigner
