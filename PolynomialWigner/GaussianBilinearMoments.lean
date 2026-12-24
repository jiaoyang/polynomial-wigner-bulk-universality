import PolynomialWigner.GaussianLinearMoments
import PolynomialWigner.GaussianOrthogonalInput
import PolynomialWigner.ActualCoordinateCovariance
import PolynomialWigner.QuadraticVariance

/-! The bilinear forms of the actual GOE have variance at most `2/N` on
Euclidean unit vectors, and dimension-uniform high moments. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 800000

theorem sum_upper_pair_symmetrization {n : Type*} [Fintype n] [LinearOrder n] [DecidableEq n]
    {R : Type*} [AddCommMonoid R] (f : n→n→R) :
    (∑a : {ij:n×n // ij.1 ≤ ij.2},if a.1.1=a.1.2 then f a.1.1 a.1.1
      else f a.1.1 a.1.2+f a.1.2 a.1.1)=∑i,∑j,f i j := by
  have hh (g:n→n→R) : (∑a:UpperPair n,g a.1.1 a.1.2)=
      ∑i,∑j,if i<j then g i j else 0 := by
    rw [←Finset.sum_subtype (Finset.univ.filter (fun a:n×n=>a.1<a.2)) (by simp)
      (fun a=>g a.1 a.2)]
    simp only [Finset.sum_filter,Fintype.sum_prod_type]
  rw [sum_upper_triangular (fun i j=>f i j+f j i) (fun i=>f i i),
    sum_pairs_eq_diagonal_triangles f]
  have he (i j:n) : (if i<j then f i j+f j i else 0)=
      (if i<j then f i j else 0)+(if i<j then f j i else 0) := by
    split_ifs <;> simp
  rw [hh f,hh (fun i j=>f j i)]
  simp only [he,Finset.sum_add_distrib]
  simp only [add_assoc,add_left_comm,add_comm]

def goeUpperEmbedding {k N : ℕ} (r : Fin k) :
    {ij:Fin N×Fin N // ij.1 ≤ ij.2}↪GaussianEntryIndex k where
  toFun a := ⟨N,r,a⟩
  inj' := by
    intro a b h
    exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

def goeBilinearCoefficient {N : ℕ} (x y : Fin N→ℝ)
    (a : {ij:Fin N×Fin N // ij.1 ≤ ij.2}) : ℝ :=
  (if a.1.1=a.1.2 then Real.sqrt 2*x a.1.1*y a.1.1
   else x a.1.1*y a.1.2+x a.1.2*y a.1.1)/Real.sqrt N

def goeBilinearForm {k N : ℕ} (r : Fin k) (x y : Fin N→ℝ) (ω : GOESpace k) : ℝ :=
  ∑i,∑j,x i*(goeMatrix k N r ω i j).re*y j

theorem goeBilinearForm_eq_coordinates {k N : ℕ} (r : Fin k) (x y : Fin N→ℝ) (ω : GOESpace k) :
    goeBilinearForm r x y ω=∑a,goeBilinearCoefficient x y a*ω (goeUpperEmbedding r a) := by
  unfold goeBilinearForm
  rw [←sum_upper_pair_symmetrization]
  apply Finset.sum_congr rfl
  rintro ⟨⟨i,j⟩,hij⟩ _
  have hscale : goeEntryScale j i=goeEntryScale i j := by
    simp [goeEntryScale,goeDiagonalFactor,eq_comm]
  simp only [goeMatrix,Complex.ofReal_re]
  rw [gaussianEntryIndex_swap r j i,hscale]
  by_cases he : i=j
  · subst j
    simp [goeBilinearCoefficient,goeEntryScale,goeDiagonalFactor,goeUpperEmbedding,
      gaussianEntryIndex]
    ring
  · simp [goeBilinearCoefficient,goeEntryScale,goeDiagonalFactor,goeUpperEmbedding,
      gaussianEntryIndex,min_eq_left hij,max_eq_right hij,he]
    ring

theorem goeBilinearCoefficient_variance {N : ℕ} (hN : 0<N) (x y : Fin N→ℝ) :
    (∑a,goeBilinearCoefficient x y a^2) ≤ 
      (2/(N:ℝ))*(∑i,x i^2)*(∑j,y j^2) := by
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hpoint (a : {ij:Fin N×Fin N // ij.1 ≤ ij.2}) :
      goeBilinearCoefficient x y a^2 ≤ (2/(N:ℝ))*
        (if a.1.1=a.1.2 then x a.1.1^2*y a.1.1^2
        else x a.1.1^2*y a.1.2^2+x a.1.2^2*y a.1.1^2) := by
    unfold goeBilinearCoefficient
    rw [div_pow,Real.sq_sqrt hNr.le]
    split_ifs with h
    · rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      exact le_of_eq (by ring)
    · apply (div_le_iff₀ hNr).mpr
      have he : 2/(N:ℝ)*(x a.1.1^2*y a.1.2^2+x a.1.2^2*y a.1.1^2)*N=
          2*(x a.1.1^2*y a.1.2^2+x a.1.2^2*y a.1.1^2) := by field_simp <;> ring
      rw [he]
      nlinarith [sq_nonneg (x a.1.1*y a.1.2-x a.1.2*y a.1.1)]
  calc
    _  ≤  ∑a,(2/(N:ℝ))*(if a.1.1=a.1.2 then x a.1.1^2*y a.1.1^2
        else x a.1.1^2*y a.1.2^2+x a.1.2^2*y a.1.1^2) :=
      Finset.sum_le_sum (fun a _=>hpoint a)
    _ = (2/(N:ℝ))*(∑i,∑j,x i^2*y j^2) := by
      rw [←Finset.mul_sum]
      exact congrArg (fun a : ℝ=>(2/(N:ℝ))*a)
        (sum_upper_pair_symmetrization (fun i j=>x i^2*y j^2))
    _ = _ := by simp only [←Finset.mul_sum,←Finset.sum_mul]; ring

theorem goeBilinearForm_dimension_moment {k N : ℕ} (hN : 0<N) (r : Fin k)
    (x y : Fin N→ℝ) (hx : (∑i,x i^2) ≤ 1) (hy : (∑i,y i^2) ≤ 1) :
    (∫ω,|goeBilinearForm r x y ω|^(2*N) ∂goeMeasure k) ≤ (8*Real.exp 1)^N := by
  simp_rw [goeBilinearForm_eq_coordinates]
  apply gaussian_subfamily_dimension_moment (goeUpperEmbedding r) Finset.univ
    (goeBilinearCoefficient x y) N hN
  calc
    _  ≤  (2/(N:ℝ))*(∑i,x i^2)*(∑j,y j^2) := goeBilinearCoefficient_variance hN x y
    _  ≤  (2/(N:ℝ))*1*1 := mul_le_mul
      (mul_le_mul_of_nonneg_left hx (by positivity)) hy
      (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (by positivity)
    _ = _ := by ring

theorem goeBilinearForm_integrable_abs_pow {k N : ℕ} (r : Fin k)
    (x y : Fin N→ℝ) (q : ℕ) :
    Integrable (fun ω=>|goeBilinearForm r x y ω|^q) (goeMeasure k) := by
  simp_rw [goeBilinearForm_eq_coordinates]
  exact gaussian_subfamily_integrable_abs_pow (goeUpperEmbedding r) Finset.univ _ q

end PolynomialWigner
