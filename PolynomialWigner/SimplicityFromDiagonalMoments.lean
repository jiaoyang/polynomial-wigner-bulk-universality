import PolynomialWigner.DiagonalCountingMeasure

/-! A genuine equality between first and diagonal second moment measures
rules out multiple atoms. Integer multiplicities and the countable covering
by compact tests are handled explicitly. -/
noncomputable section
open scoped BigOperators Topology CompactlySupported
open MeasureTheory Filter
namespace PolynomialWigner

def multiplicityExcess (ξ : LocalCountingMeasure) (f : ℝ →C_c ℝ) : ℝ :=
  (∫x,f x*(ξ.measure {x}).toReal ∂ξ.measure) - ∫x,f x ∂ξ.measure

theorem multiplicityExcess_eq_sum (ξ : LocalCountingMeasure) (f : ℝ →C_c ℝ) :
    multiplicityExcess ξ f =
      ∑x∈(ξ.finite_atoms_inter_compact f.hasCompactSupport).toFinset,
        ((ξ.atomMultiplicity x : ℝ)^2-(ξ.atomMultiplicity x : ℝ))*f x := by
  classical
  unfold multiplicityExcess
  rw [ξ.integral_multiplicity_eq_sum_sq,
    ξ.integral_compact_eq_sum_atoms f.hasCompactSupport _ (by
      intro x hx
      exact Classical.byContradiction (fun h => hx (subset_tsupport f h)))]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [ξ.measure_singleton_eq_multiplicity]
  simp only [ENNReal.toReal_natCast]
  ring

lemma natCast_sq_sub_nonneg (n : ℕ) : 0 ≤ (n:ℝ)^2-(n:ℝ) := by
  have hn : n ≤ n*n := Nat.le_mul_self n
  have hh : (n:ℝ) ≤ (n:ℝ)*(n:ℝ) := by exact_mod_cast hn
  nlinarith

theorem multiplicityExcess_nonneg (ξ : LocalCountingMeasure) (f : ℝ →C_c ℝ)
    (hf : ∀x,0 ≤ f x) : 0 ≤ multiplicityExcess ξ f := by
  rw [multiplicityExcess_eq_sum]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (natCast_sq_sub_nonneg _) (hf x))

theorem LocalCountingMeasure.singleton_le_one_of_excess_zero
    (ξ : LocalCountingMeasure) (f : ℝ →C_c ℝ) (hf : ∀x,0 ≤ f x)
    (he : multiplicityExcess ξ f=0) {x : ℝ} (hx : 0 < f x) :
    ξ.measure {x} ≤ 1 := by
  classical
  by_cases hx0 : ξ.measure {x}=0
  · rw [hx0]
    exact zero_le _
  have hmem : x ∈ (ξ.finite_atoms_inter_compact f.hasCompactSupport).toFinset := by
    apply (ξ.finite_atoms_inter_compact f.hasCompactSupport).mem_toFinset.mpr
    exact ⟨hx0,subset_tsupport f hx.ne'⟩
  rw [multiplicityExcess_eq_sum] at he
  have hterm := Finset.single_le_sum
    (fun y (_ : y ∈ (ξ.finite_atoms_inter_compact f.hasCompactSupport).toFinset) =>
      mul_nonneg (natCast_sq_sub_nonneg (ξ.atomMultiplicity y)) (hf y)) hmem
  rw [he] at hterm
  have hsq : (ξ.atomMultiplicity x : ℝ)^2-(ξ.atomMultiplicity x : ℝ) ≤ 0 :=
    nonpos_of_mul_nonpos_left hterm hx
  have hn : (ξ.atomMultiplicity x : ℝ) ≤ 1 := by
    by_contra! hh
    have hp := mul_pos (by linarith : 0 < (ξ.atomMultiplicity x : ℝ))
      (by linarith : 0 < (ξ.atomMultiplicity x : ℝ)-1)
    nlinarith
  have hn' : ξ.atomMultiplicity x ≤ 1 := by exact_mod_cast hn
  rw [ξ.measure_singleton_eq_multiplicity]
  exact_mod_cast hn'

/-- Matching first and squared-multiplicity expectations for a countable
positive covering family forces almost every configuration to be simple. -/
theorem ae_simple_of_diagonal_moment_equalities
    (ν : Measure AnchoredCountingState) (f : ℕ → ℝ →C_c ℝ)
    (hf : ∀n x,0 ≤ f n x) (hcover : ∀x,∃n,0 < f n x)
    (hfirst : ∀n,Integrable (fun s : AnchoredCountingState => ∫x,f n x ∂s.val.1.measure) ν)
    (hsecond : ∀n,Integrable (fun s : AnchoredCountingState =>
      ∫x,f n x*(s.val.1.measure {x}).toReal ∂s.val.1.measure) ν)
    (heq : ∀n,(∫s,∫x,f n x*(s.val.1.measure {x}).toReal ∂s.val.1.measure ∂ν) =
      ∫s,∫x,f n x ∂s.val.1.measure ∂ν) :
    ∀ᵐs∂ν,∀x : ℝ,s.val.1.measure {x} ≤ 1 := by
  have hz (n : ℕ) : ∀ᵐs∂ν,multiplicityExcess s.val.1 (f n)=0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall (fun s : AnchoredCountingState => multiplicityExcess_nonneg s.val.1 (f n) (hf n)))
      ((hsecond n).sub (hfirst n))).mp
    change (∫s,(∫x,f n x*(s.val.1.measure {x}).toReal ∂s.val.1.measure)-
      (∫x,f n x ∂s.val.1.measure) ∂ν)=0
    rw [integral_sub (hsecond n) (hfirst n),heq,sub_self]
  filter_upwards [ae_all_iff.mpr hz] with s hs
  intro x
  obtain ⟨n,hn⟩ := hcover x
  exact (_root_.PolynomialWigner.LocalCountingMeasure.singleton_le_one_of_excess_zero s.val.1) (f n) (hf n) (hs n) hn

theorem ae_simple_of_compact_diagonal_moments
    (ν : Measure AnchoredCountingState)
    (hfirst : ∀f : ℝ →C_c ℝ,Integrable
      (fun s : AnchoredCountingState => ∫x,f x ∂s.val.1.measure) ν)
    (hsecond : ∀f : ℝ →C_c ℝ,(∀x,0 ≤ f x) → Integrable
      (fun s : AnchoredCountingState => ∫x,f x*(s.val.1.measure {x}).toReal ∂s.val.1.measure) ν)
    (heq : ∀f : ℝ →C_c ℝ,(∀x,0 ≤ f x) →
      (∫s,∫x,f x*(s.val.1.measure {x}).toReal ∂s.val.1.measure ∂ν) =
        ∫s,∫x,f x ∂s.val.1.measure ∂ν) :
    ∀ᵐs∂ν,∀x : ℝ,s.val.1.measure {x} ≤ 1 := by
  apply ae_simple_of_diagonal_moment_equalities ν (fun n => compactIntervalCutoff (n:ℝ))
    (fun n x => (intervalCutoff_mem_Icc (n:ℝ) x).1)
  · intro x
    obtain ⟨n,hn⟩ := exists_nat_ge |x|
    refine ⟨n,?_⟩
    change 0 < intervalCutoff (n:ℝ) x
    rw [intervalCutoff_eq_one (abs_le.mp hn)]
    norm_num
  · intro n
    exact hfirst _
  · intro n
    exact hsecond _ (fun x => (intervalCutoff_mem_Icc (n:ℝ) x).1)
  · intro n
    exact heq _ (fun x => (intervalCutoff_mem_Icc (n:ℝ) x).1)

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  LocalCountingMeasure.singleton_le_one_of_excess_zero)
end BourgadeHuang
