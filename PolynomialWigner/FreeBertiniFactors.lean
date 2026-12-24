import PolynomialWigner.FreePolynomialFactorization

/-! Concrete factor identities needed in free Bertini's theorem.  Distinct
scalar levels have no common nonconstant one-sided factor, and factor swapping
produces the exact intertwiner used in the proof.  The general finiteness and
centralizer theorems are not assumed or asserted here. -/
noncomputable section
namespace PolynomialWigner
variable {k : ℕ}

/-- A nonzero scalar product forces both free-polynomial factors to be units,
by the proved degree formula. -/
theorem isUnit_factors_of_mul_eq_scalar (a b : NCPolynomial k) (c : ℂ)
    (hc : c ≠ 0) (he : a*b=algebraMap ℂ (NCPolynomial k) c) : IsUnit a ∧ IsUnit b := by
  have hcz : algebraMap ℂ (NCPolynomial k) c ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℂ (NCPolynomial k))).mpr hc
  have ha : a ≠ 0 := by intro hz; apply hcz; rw [← he,hz,zero_mul]
  have hb : b ≠ 0 := by intro hz; apply hcz; rw [← he,hz,mul_zero]
  have hd := freeDegree_mul a b ha hb
  rw [he,freeDegree_scalar] at hd
  have hunit (f : NCPolynomial k) (hf : f ≠ 0) (hdeg : freeDegree f=0) : IsUnit f := by
    obtain ⟨d,hd⟩ := (freeDegree_eq_zero_iff f).mp hdeg
    apply (isUnit_freePolynomial_iff f).mpr
    refine ⟨d,?_,hd⟩
    intro hz
    exact hf (by simpa [hz] using hd)
  exact ⟨hunit a ha (by omega),hunit b hb (by omega)⟩

/-- No two different scalar levels have a common nonconstant left factor. -/
theorem common_left_factor_distinct_levels_isUnit (p d a b : NCPolynomial k)
    (z w : ℂ) (hzw : z ≠ w)
    (ha : p-algebraMap ℂ (NCPolynomial k) z=d*a)
    (hb : p-algebraMap ℂ (NCPolynomial k) w=d*b) : IsUnit d := by
  apply (isUnit_factors_of_mul_eq_scalar d (a-b) (w-z) (sub_ne_zero.mpr hzw.symm) ?_).1
  rw [mul_sub,← ha,← hb,map_sub]
  abel

/-- The right-factor counterpart is independent of commutativity. -/
theorem common_right_factor_distinct_levels_isUnit (p d a b : NCPolynomial k)
    (z w : ℂ) (hzw : z ≠ w)
    (ha : p-algebraMap ℂ (NCPolynomial k) z=a*d)
    (hb : p-algebraMap ℂ (NCPolynomial k) w=b*d) : IsUnit d := by
  apply (isUnit_factors_of_mul_eq_scalar (a-b) d (w-z) (sub_ne_zero.mpr hzw.symm) ?_).2
  rw [sub_mul,← ha,← hb,map_sub]
  abel

/-- Swapping the two actual factors produces the exact short intertwiner
from the proof of free Bertini. -/
theorem scalar_level_factor_intertwine (p a b : NCPolynomial k) (z : ℂ)
    (h : p-algebraMap ℂ (NCPolynomial k) z=a*b) :
    p*a = a*(b*a+algebraMap ℂ (NCPolynomial k) z) := by
  have he : p=a*b+algebraMap ℂ (NCPolynomial k) z := sub_eq_iff_eq_add.mp h
  rw [he,add_mul,mul_add,mul_assoc,Algebra.commutes]

/-- At distinct levels even scalar-associated left factors are impossible.
This is the final contradiction in the free Bertini argument. -/
theorem left_factors_distinct_levels_not_smul (p a b a' b' : NCPolynomial k)
    (z w : ℂ) (hzw : z ≠ w) (ha : Nonconstant a)
    (h : p-algebraMap ℂ (NCPolynomial k) z=a*b)
    (h' : p-algebraMap ℂ (NCPolynomial k) w=a'*b') :
    ∀ c : ℂ, a' ≠ c • a := by
  intro c he
  apply ha.not_isUnit
  apply common_left_factor_distinct_levels_isUnit p a b (c • b') z w hzw h
  rw [h',he,smul_mul_assoc,mul_smul_comm]

theorem freeCoefficients_sub_scalar_nonempty (p : NCPolynomial k) (z : ℂ)
    (w : List (Fin k)) (hw : w ≠ []) :
    freeCoefficients (p-algebraMap ℂ (NCPolynomial k) z) w = freeCoefficients p w := by
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid (p-algebraMap ℂ (NCPolynomial k) z)) w = _
  rw [map_sub,Finsupp.sub_apply]
  change freeCoefficients p w-freeCoefficients (algebraMap ℂ (NCPolynomial k) z) w = _
  rw [freeCoefficients_algebraMap]
  simp [Finsupp.single_apply,hw,Ne.symm hw]

/-- Scalar shifts preserve the actual free degree, including scalar and zero
polynomials. -/
theorem freeDegree_sub_scalar (p : NCPolynomial k) (z : ℂ) :
    freeDegree (p-algebraMap ℂ (NCPolynomial k) z) = freeDegree p := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro w hw
    by_cases he : w=[]
    · simp [he]
    · apply length_le_freeDegree_of_mem_support
      apply Finsupp.mem_support_iff.mpr
      have hh := Finsupp.mem_support_iff.mp hw
      rwa [freeCoefficients_sub_scalar_nonempty p z w he] at hh
  · apply Finset.sup_le
    intro w hw
    by_cases he : w=[]
    · simp [he]
    · apply length_le_freeDegree_of_mem_support
      apply Finsupp.mem_support_iff.mpr
      rw [freeCoefficients_sub_scalar_nonempty p z w he]
      exact Finsupp.mem_support_iff.mp hw

/-- Both factors at a reducible level have strictly smaller degree than the
original polynomial, uniformly in the level parameter. -/
theorem scalar_level_factor_degrees (p a b : NCPolynomial k) (z : ℂ)
    (ha : Nonconstant a) (hb : Nonconstant b)
    (h : p-algebraMap ℂ (NCPolynomial k) z=a*b) :
    freeDegree a < freeDegree p ∧ freeDegree b < freeDegree p := by
  have hd := freeDegree_mul a b ha.ne_zero hb.ne_zero
  rw [← h,freeDegree_sub_scalar] at hd
  have hda := (nonconstant_iff_freeDegree_pos a).mp ha
  have hdb := (nonconstant_iff_freeDegree_pos b).mp hb
  constructor <;> omega

/-- At a nonzero level, the original polynomial and the left factor have no
nonunit common left divisor. -/
theorem scalar_level_factor_left_coprime (p a b : NCPolynomial k) (z : ℂ)
    (hz : z ≠ 0) (h : p-algebraMap ℂ (NCPolynomial k) z=a*b)
    (d u v : NCPolynomial k) (hp : p=d*u) (ha : a=d*v) : IsUnit d := by
  apply common_left_factor_distinct_levels_isUnit p d u (v*b) 0 z (Ne.symm hz)
  · simpa using hp
  · rw [h,ha,mul_assoc]

/-- The corresponding right coprimality for the swapped polynomial. -/
theorem scalar_level_factor_right_coprime (a b : NCPolynomial k) (z : ℂ)
    (hz : z ≠ 0) (d u v : NCPolynomial k)
    (hp : b*a+algebraMap ℂ (NCPolynomial k) z=u*d) (ha : a=v*d) : IsUnit d := by
  apply common_right_factor_distinct_levels_isUnit (b*a+algebraMap ℂ (NCPolynomial k) z)
    d u (b*v) 0 z (Ne.symm hz)
  · simpa using hp
  · simp only [add_sub_cancel_right,ha,mul_assoc]

end PolynomialWigner
