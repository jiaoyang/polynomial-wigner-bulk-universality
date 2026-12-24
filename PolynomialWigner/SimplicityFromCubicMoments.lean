import PolynomialWigner.SimplicityFromDiagonalMoments
import PolynomialWigner.DiagonalCubicCountingMeasure

/-! The first mixed orthogonal loop detects exactly m(m-1)(m+2).
Its nonnegative cubic multiplicity excess vanishes only for simple atoms. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology CompactlySupported
namespace PolynomialWigner

 def cubicMultiplicityExcess (ξ : LocalCountingMeasure) (f : ℝ →C_c ℝ) : ℝ :=
  (∫x,f x*(ξ.measure {x}).toReal^2 ∂ξ.measure)+
    (∫x,f x*(ξ.measure {x}).toReal ∂ξ.measure)-2*(∫x,f x ∂ξ.measure)

 theorem cubicMultiplicityExcess_eq_sum (ξ : LocalCountingMeasure) (f : ℝ →C_c ℝ) :
    cubicMultiplicityExcess ξ f=
      ∑x∈(ξ.finite_atoms_inter_compact f.hasCompactSupport).toFinset,
        ((ξ.atomMultiplicity x:ℝ)^3+(ξ.atomMultiplicity x:ℝ)^2-2*(ξ.atomMultiplicity x:ℝ))*f x := by
  classical
  unfold cubicMultiplicityExcess
  rw [ξ.integral_multiplicity_sq_eq_sum_cube,ξ.integral_multiplicity_eq_sum_sq,
    ξ.integral_compact_eq_sum_atoms f.hasCompactSupport _ (by
      intro x hx
      exact Classical.byContradiction (fun h=>hx (subset_tsupport f h)))]
  rw [←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [ξ.measure_singleton_eq_multiplicity]
  simp only [ENNReal.toReal_natCast]
  ring

 theorem natCast_cubic_excess_nonneg (n : ℕ) :
    0≤(n:ℝ)^3+(n:ℝ)^2-2*(n:ℝ) := by
  have h := mul_nonneg (natCast_sq_sub_nonneg n) (by positivity : 0≤(n:ℝ)+2)
  nlinarith

 theorem cubicMultiplicityExcess_nonneg (ξ : LocalCountingMeasure) (f : ℝ →C_c ℝ)
    (hf : ∀x,0≤f x) : 0≤cubicMultiplicityExcess ξ f := by
  rw [cubicMultiplicityExcess_eq_sum]
  exact Finset.sum_nonneg (fun x _=>mul_nonneg (natCast_cubic_excess_nonneg _) (hf x))

 theorem LocalCountingMeasure.singleton_le_one_of_cubic_excess_zero
    (ξ : LocalCountingMeasure) (f : ℝ →C_c ℝ) (hf : ∀x,0≤f x)
    (he : cubicMultiplicityExcess ξ f=0) {x : ℝ} (hx : 0<f x) :
    ξ.measure {x}≤1 := by
  classical
  by_cases hx0 : ξ.measure {x}=0
  · rw [hx0]
    exact zero_le _
  have hmem : x∈(ξ.finite_atoms_inter_compact f.hasCompactSupport).toFinset := by
    apply (ξ.finite_atoms_inter_compact f.hasCompactSupport).mem_toFinset.mpr
    exact ⟨hx0,subset_tsupport f hx.ne'⟩
  rw [cubicMultiplicityExcess_eq_sum] at he
  have ht := Finset.single_le_sum
    (fun y (_ : y∈(ξ.finite_atoms_inter_compact f.hasCompactSupport).toFinset)=>
      mul_nonneg (natCast_cubic_excess_nonneg (ξ.atomMultiplicity y)) (hf y)) hmem
  rw [he] at ht
  have hp : (ξ.atomMultiplicity x:ℝ)^3+(ξ.atomMultiplicity x:ℝ)^2-
      2*(ξ.atomMultiplicity x:ℝ)≤0 := nonpos_of_mul_nonpos_left ht hx
  have hn : (ξ.atomMultiplicity x:ℝ)≤1 := by
    by_contra! hh
    have hpos := mul_pos (mul_pos (by linarith : 0<(ξ.atomMultiplicity x:ℝ))
      (by linarith : 0<(ξ.atomMultiplicity x:ℝ)-1))
      (by positivity : 0<(ξ.atomMultiplicity x:ℝ)+2)
    nlinarith
  have hn' : ξ.atomMultiplicity x≤1 := by exact_mod_cast hn
  rw [ξ.measure_singleton_eq_multiplicity]
  exact_mod_cast hn'

/-- Zero expected cubic excess on compact nonnegative tests forces almost
sure simplicity, by a countable positive covering family. -/
 theorem ae_simple_of_compact_cubic_excess
    (ν : Measure AnchoredCountingState)
    (hi : ∀f : ℝ →C_c ℝ,(∀x,0≤f x) →
      Integrable (fun s:AnchoredCountingState=>cubicMultiplicityExcess s.val.1 f) ν)
    (he : ∀f : ℝ →C_c ℝ,(∀x,0≤f x) →
      (∫s,cubicMultiplicityExcess s.val.1 f ∂ν)=0) :
    ∀ᵐs∂ν,∀x:ℝ,s.val.1.measure {x}≤1 := by
  have hz (n : ℕ) : ∀ᵐs∂ν,cubicMultiplicityExcess s.val.1 (compactIntervalCutoff (n:ℝ))=0 := by
    have hf := fun x=>(intervalCutoff_mem_Icc (n:ℝ) x).1
    apply (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall (fun s:AnchoredCountingState=>cubicMultiplicityExcess_nonneg s.val.1 _ hf))
      (hi _ hf)).mp
    exact he _ hf
  filter_upwards [ae_all_iff.mpr hz] with s hs
  intro x
  obtain ⟨n,hn⟩ := exists_nat_ge |x|
  apply LocalCountingMeasure.singleton_le_one_of_cubic_excess_zero s.val.1 (compactIntervalCutoff (n:ℝ))
    (fun y=>(intervalCutoff_mem_Icc (n:ℝ) y).1) (hs n)
  change 0 < intervalCutoff (n:ℝ) x
  rw [intervalCutoff_eq_one (abs_le.mp hn)]
  norm_num

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  LocalCountingMeasure.singleton_le_one_of_cubic_excess_zero)
end BourgadeHuang
