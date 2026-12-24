import PolynomialWigner.GaussianEvenMoments
import PolynomialWigner.GaussianOrthogonalInput
import PolynomialWigner.UpperWalkMoments

/-! Every even Gaussian walk contributes at least the variance scale.
The proof uses actual Gaussian moments and independence of upper entries. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
set_option maxHeartbeats 600000

local instance gaussianWalkLower_decidable (m : ℕ) (s : Fin (2*m+1) → Fin (2*m+1)) :
    Decidable (EvenClosedPattern m s) := Classical.propDecidable _

theorem upperEntryMatrix_eq_of_hermitian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.conjTranspose=A) :
    upperEntryMatrix (fun a=>A a.val.1 a.val.2)=A := by
  ext i j
  by_cases h : j < i
  · have he := congrFun (congrFun hA i) j
    simpa only [upperEntryMatrix,orderedEdge,min_eq_right h.le,max_eq_left h.le,
      h,decide_true,conjugateChoice,↓reduceIte,Matrix.conjTranspose_apply] using he
  · have hij : i ≤ j := le_of_not_gt h
    simp only [upperEntryMatrix,orderedEdge,min_eq_left hij,max_eq_right hij,
      h,decide_false,conjugateChoice,Bool.false_eq_true,↓reduceIte]

def gaussianUpperEntry {k N : ℕ} (r : Fin k) (a : UpperEntryIndex N) (ω : GOESpace k) : ℂ :=
  goeMatrix k N r ω a.val.1 a.val.2

theorem gaussianUpperEntry_independent {k N : ℕ} (r : Fin k) :
    iIndepFun (gaussianUpperEntry (N := N) r) (goeMeasure k) := by
  exact (goeMatrix_independent k N).precomp
    (g := fun a : UpperEntryIndex N=>(r,a)) (fun a b h=>Prod.mk.inj h |>.2)

theorem gaussianUpperEntry_measurable {k N : ℕ} (r : Fin k) (a : UpperEntryIndex N) :
    Measurable (gaussianUpperEntry r a) := goeMatrix_measurable r _ _

theorem gaussianUpperEntry_mixed_moment {k N : ℕ} (r : Fin k) (a : UpperEntryIndex N)
    (p q : ℕ) :
    (∫ω,gaussianUpperEntry r a ω^p*star (gaussianUpperEntry r a ω)^q ∂goeMeasure k)=
      ((goeEntryScale a.val.1 a.val.2)^(p+q) *
        (∫x : ℝ,x^(p+q) ∂gaussianReal 0 1):ℝ) := by
  have he (ω : GOESpace k) :
      gaussianUpperEntry r a ω^p*star (gaussianUpperEntry r a ω)^q=
        ((goeEntryScale a.val.1 a.val.2)^(p+q) *
          ω (gaussianEntryIndex r a.val.1 a.val.2)^(p+q):ℝ) := by
    simp only [gaussianUpperEntry,goeMatrix,Complex.star_def,Complex.conj_ofReal,
      Complex.ofReal_mul,Complex.ofReal_pow,pow_add,mul_pow,map_mul,Complex.conj_ofReal]
    ring
  simp_rw [he]
  rw [integral_complex_ofReal,integral_const_mul]
  congr 2
  exact gaussianProduct_integral (gaussianEntryIndex r a.val.1 a.val.2)
    (fun x : ℝ=>x^(p+q)) ((continuous_id.pow (p+q)).stronglyMeasurable)

theorem goeEntryScale_ge_inv_sqrt {N : ℕ} (i j : Fin N) :
    (Real.sqrt (N:ℝ))⁻¹≤goeEntryScale i j := by
  have h : (1:ℝ)≤goeDiagonalFactor i j := by
    unfold goeDiagonalFactor
    split_ifs
    · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2), Real.sqrt_nonneg (2:ℝ)]
    · exact le_rfl
  simpa only [one_div] using div_le_div_of_nonneg_right h (Real.sqrt_nonneg (N:ℝ))

theorem gaussianUpperEntry_moment_nonneg {k N : ℕ} (r : Fin k)
    (a : UpperEntryIndex N) (p : ℕ) :
    0≤goeEntryScale a.val.1 a.val.2^p*(∫x : ℝ,x^p ∂gaussianReal 0 1) :=
  mul_nonneg (pow_nonneg (goeEntryScale_nonneg _ _) _) (standardGaussian_moment_nonneg p)

theorem gaussianUpperEntry_even_moment_lower {k N : ℕ} (r : Fin k)
    (a : UpperEntryIndex N) (p : ℕ) (hp : Even p) :
    (Real.sqrt (N:ℝ))⁻¹^p≤
      goeEntryScale a.val.1 a.val.2^p*(∫x : ℝ,x^p ∂gaussianReal 0 1) := by
  have hmoment : 1≤∫x : ℝ,x^p ∂gaussianReal 0 1 := by
    obtain ⟨l,hl⟩ := hp
    have hp' : p=2*l := by omega
    rw [hp']
    exact standardGaussian_even_moment_ge_one l
  calc
    _ ≤ goeEntryScale a.val.1 a.val.2^p :=
      pow_le_pow_left₀ (by positivity) (goeEntryScale_ge_inv_sqrt _ _) _
    _ ≤ _ := le_mul_of_one_le_right (pow_nonneg (goeEntryScale_nonneg _ _) _) hmoment

theorem gaussianWalk_integral_eq_product {k N n : ℕ} (r : Fin k)
    (w : Fin (n+1) → Fin N) :
    (∫ω,matrixWalkWeight (goeMatrix k N r ω) w ∂goeMeasure k)=
      ((∏a∈wordSupport (upperWalkLabel w),
        goeEntryScale a.val.1 a.val.2^wordMultiplicity (upperWalkLabel w) a *
        (∫x : ℝ,x^wordMultiplicity (upperWalkLabel w) a ∂gaussianReal 0 1)):ℝ) := by
  have he (ω : GOESpace k) : goeMatrix k N r ω=
      upperEntryMatrix (fun a=>gaussianUpperEntry r a ω) :=
    (upperEntryMatrix_eq_of_hermitian _ (goeMatrix_hermitian r ω)).symm
  simp_rw [he,matrixWalkWeight_upperEntryMatrix,mixedWord_eq_monomial]
  rw [integral_mixed_monomial _ (gaussianUpperEntry_measurable r)
    (gaussianUpperEntry_independent r)]
  simp_rw [gaussianUpperEntry_mixed_moment,mixed_multiplicity_sum]
  simp only [Complex.ofReal_prod]

theorem gaussianWalk_integral_nonneg {k N n : ℕ} (r : Fin k)
    (w : Fin (n+1) → Fin N) :
    0≤(∫ω,matrixWalkWeight (goeMatrix k N r ω) w ∂goeMeasure k).re := by
  rw [gaussianWalk_integral_eq_product,Complex.ofReal_re]
  exact Finset.prod_nonneg (fun a _=>gaussianUpperEntry_moment_nonneg r a _)

theorem gaussianWalk_integral_even_lower {k N m : ℕ} (r : Fin k)
    (w : Fin (2*m+1) → Fin N) (hw : EvenWalk w) :
    (N:ℝ)⁻¹^m≤(∫ω,matrixWalkWeight (goeMatrix k N r ω) w ∂goeMeasure k).re := by
  rw [gaussianWalk_integral_eq_product,Complex.ofReal_re]
  have he : (N:ℝ)⁻¹^m=(Real.sqrt (N:ℝ))⁻¹^(2*m) := by
    simp only [pow_mul,inv_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
  have hp : (∏ a∈wordSupport (upperWalkLabel w),
      (Real.sqrt (N:ℝ))⁻¹^wordMultiplicity (upperWalkLabel w) a)=
      (Real.sqrt (N:ℝ))⁻¹^(2*m) := by
    rw [Finset.prod_pow_eq_pow_sum,sum_wordMultiplicity]
  rw [he,←hp]
  apply Finset.prod_le_prod (fun a _=>pow_nonneg (by positivity) _)
  intro a ha
  apply gaussianUpperEntry_even_moment_lower r
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  rw [upperWalkLabel_multiplicity]
  have hh := hw i
  have hd : (fun a b : Fin N=>LinearOrder.toDecidableEq a b)=
      (inferInstance : DecidableEq (Fin N)) := Subsingleton.elim _ _
  rw [hd] at hh
  exact hh

end PolynomialWigner
