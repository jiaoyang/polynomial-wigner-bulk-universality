import PolynomialWigner.GaussianBilinearMoments
import PolynomialWigner.BilinearHalfNet
import PolynomialWigner.GaussianMomentLowering
import PolynomialWigner.WignerTraceMoments
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! A dimension-independent Gaussian operator moment bound from two actual
finite half-nets and the Gaussian coordinate exponential moments. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.L2OpNorm InnerProductSpace
namespace PolynomialWigner
set_option maxHeartbeats 1000000
local instance gaussianOperatorRealMatrixMeasurableSpace (N : ℕ) :
    MeasurableSpace (Matrix (Fin N) (Fin N) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin N→Fin N→ℝ))
local instance gaussianOperatorRealMatrixBorelSpace (N : ℕ) :
    BorelSpace (Matrix (Fin N) (Fin N) ℝ) :=
  inferInstanceAs (BorelSpace (Fin N→Fin N→ℝ))

abbrev goeRealMatrix (k N : ℕ) (r : Fin k) (ω : GOESpace k) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j=>(goeMatrix k N r ω i j).re

def realMatrixBilinear {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N)→L[ℝ] EuclideanSpace ℝ (Fin N)→L[ℝ] ℝ :=
  (innerSL ℝ).comp ((Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin N)) A)

theorem realMatrixBilinear_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    realMatrixBilinear A x y=∑i,∑j,y i*A i j*x j := by
  change ⟪((Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin N)) A x),y⟫_ℝ=_
  rw [PiLp.inner_apply]
  have hT (i:Fin N) : ((Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin N)) A x) i=∑j,A i j*x j := rfl
  simp only [RCLike.inner_apply,hT,starRingEnd_apply,star_trivial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem realMatrix_norm_le_bilinear_norm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ‖A‖≤‖realMatrixBilinear A‖ := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound ((Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin N)) A)
    (norm_nonneg (realMatrixBilinear A))
  intro x
  have h := (realMatrixBilinear A).le_opNorm x
  simpa only [realMatrixBilinear,ContinuousLinearMap.comp_apply,innerSL_apply_norm] using h

theorem goeRealMatrix_measurable {k N : ℕ} (r : Fin k) :
    Measurable (goeRealMatrix k N r) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact Complex.continuous_re.measurable.comp (goeMatrix_measurable r i j)

theorem euclidean_sum_sq_le_one {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (hx : ‖x‖≤1) :
    (∑i,x i^2)≤1 := by
  have h := sq_le_sq₀ (norm_nonneg x) (show (0:ℝ)≤1 by norm_num) |>.mpr hx
  simpa only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,one_pow] using h

theorem goeRealMatrix_dimension_moment (k N : ℕ) (hN : 0<N) (r : Fin k) :
    Integrable (fun ω=>‖goeRealMatrix k N r ω‖^(2*N)) (goeMeasure k) ∧
      (∫ω,‖goeRealMatrix k N r ω‖^(2*N) ∂goeMeasure k)≤(3200*Real.exp 1)^N := by
  classical
  obtain ⟨s,hcard,hs,hsnet⟩ := exists_finite_half_net (EuclideanSpace ℝ (Fin N))
  have hcardR : (s.card:ℝ)≤5^N := by exact_mod_cast (by simpa using hcard : s.card≤5^N)
  let H := fun ω : GOESpace k=>(4:ℝ)^(2*N)*(∑x∈s,∑y∈s,|goeBilinearForm r y x ω|^(2*N))
  have hpoint (ω : GOESpace k) : ‖goeRealMatrix k N r ω‖^(2*N)≤H ω := by
    have hn := pow_le_pow_left₀ (norm_nonneg (goeRealMatrix k N r ω))
      (realMatrix_norm_le_bilinear_norm _) (2*N)
    have h := bilinear_norm_pow_le_half_net_sum (realMatrixBilinear (goeRealMatrix k N r ω))
      s s hsnet hsnet (2*N)
    apply hn.trans
    simpa only [H,realMatrixBilinear_apply,goeBilinearForm,Real.norm_eq_abs] using h
  have hHi : Integrable H (goeMeasure k) := by
    apply Integrable.const_mul
    apply integrable_finset_sum
    intro x hx
    apply integrable_finset_sum
    intro y hy
    exact goeBilinearForm_integrable_abs_pow r y x (2*N)
  have hI : Integrable (fun ω=>‖goeRealMatrix k N r ω‖^(2*N)) (goeMeasure k) :=
    hHi.mono' ((goeRealMatrix_measurable r).norm.pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hpoint ω))
  refine ⟨hI,(integral_mono hI hHi hpoint).trans ?_⟩
  have he : (∫ω,H ω ∂goeMeasure k)=(4:ℝ)^(2*N)*
      (∑x∈s,∑y∈s,∫ω,|goeBilinearForm r y x ω|^(2*N) ∂goeMeasure k) := by
    dsimp [H]
    rw [integral_const_mul,integral_finset_sum]
    · congr 1
      apply Finset.sum_congr rfl
      intro x hx
      exact integral_finset_sum _ (fun y _=>goeBilinearForm_integrable_abs_pow r y x (2*N))
    · intro x hx
      exact integrable_finset_sum _ (fun y _=>goeBilinearForm_integrable_abs_pow r y x (2*N))
  rw [he]
  calc
    _ ≤ (4:ℝ)^(2*N)*(∑x∈s,∑y∈s,(8*Real.exp 1)^N) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      exact goeBilinearForm_dimension_moment hN r y x
        (euclidean_sum_sq_le_one y (hs y hy)) (euclidean_sum_sq_le_one x (hs x hx))
    _ = (4:ℝ)^(2*N)*((s.card:ℝ)^2*(8*Real.exp 1)^N) := by simp; ring
    _ ≤ (4:ℝ)^(2*N)*((5^N)^2*(8*Real.exp 1)^N) := by gcongr
    _ = _ := by
      rw [pow_mul (4:ℝ) 2 N,pow_right_comm (5:ℝ) N 2,←mul_pow,←mul_pow]
      congr 1
      norm_num
      ring


/-- The fixed Gaussian operator constant controls all even moments up to the
matrix dimension, not merely each separately fixed order. -/
theorem goeRealMatrix_even_moment (k N : ℕ) (hN : 0<N) (r : Fin k)
    (m : ℕ) (hm : m≤N) :
    Integrable (fun ω=>‖goeRealMatrix k N r ω‖^(2*m)) (goeMeasure k) ∧
      (∫ω,‖goeRealMatrix k N r ω‖^(2*m) ∂goeMeasure k)≤(6400*Real.exp 1)^m := by
  obtain ⟨hi,hb⟩ := goeRealMatrix_dimension_moment k N hN r
  have h := integral_lower_even_power_bound (fun ω=>‖goeRealMatrix k N r ω‖)
    (goeRealMatrix_measurable r).norm (fun _=>norm_nonneg _) (3200*Real.exp 1)
    (by positivity) N m hm hi hb
  convert h using 1 <;> congr 1 <;> ring

theorem realMatrix_entry_norm_le_opNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) : |A i j|≤‖A‖ := by
  let T := (Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin N)) A
  have hc := PiLp.norm_apply_le (T (EuclideanSpace.single j 1)) i
  have he : (T (EuclideanSpace.single j 1)) i=A i j := by
    change (∑l,A i l*(EuclideanSpace.single j (1:ℝ)) l)=_
    simp [EuclideanSpace.single_apply]
  rw [he] at hc
  have ht := T.le_opNorm (EuclideanSpace.single j 1)
  simpa only [EuclideanSpace.norm_single,norm_one,mul_one,Real.norm_eq_abs,
    ←Matrix.cstar_norm_def] using hc.trans ht

theorem goeMatrix_trace_even_pow_le_real_opNorm (k N : ℕ) (hN : 0<N) (r : Fin k)
    (ω : GOESpace k) (m : ℕ) :
    (Matrix.trace ((goeMatrix k N r ω)^(2*m))).re≤
      (N:ℝ)*‖goeRealMatrix k N r ω‖^(2*m) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let A := goeRealMatrix k N r ω
  have he : goeMatrix k N r ω=Complex.ofRealHom.mapMatrix A := by
    apply Matrix.ext
    intro i j
    simp [A,goeRealMatrix,goeMatrix,RingHom.mapMatrix_apply,Matrix.map_apply]
  rw [he,←map_pow]
  simp only [Matrix.trace,Matrix.diag_apply,Complex.re_sum,RingHom.mapMatrix_apply,
    Matrix.map_apply,Complex.ofRealHom,Complex.ofReal_re]
  calc
    _ ≤ ∑i:Fin N,‖A‖^(2*m) := by
      apply Finset.sum_le_sum
      intro i _
      exact (le_abs_self ((A^(2*m)) i i)).trans
        ((realMatrix_entry_norm_le_opNorm (A^(2*m)) i i).trans (norm_pow_le A _))
    _ = _ := by simp [A]

/-- Gaussian trace moments with one absolute constant and simultaneous
orders `m≤N`, needed by the Wigner walk comparison. -/
theorem goeMatrix_trace_even_moment (k N : ℕ) (hN : 0<N) (r : Fin k)
    (m : ℕ) (hm : m≤N) :
    (∫ω,(Matrix.trace ((goeMatrix k N r ω)^(2*m))).re ∂goeMeasure k)≤
      (N:ℝ)*(6400*Real.exp 1)^m := by
  obtain ⟨hi,hb⟩ := goeRealMatrix_even_moment k N hN r m hm
  have ht := ((gaussianOrthogonalInput k).trace_pow_integrable N (2*m) r).re
  calc
    _ ≤ ∫ω,(N:ℝ)*‖goeRealMatrix k N r ω‖^(2*m) ∂goeMeasure k :=
      integral_mono ht (hi.const_mul _) (fun ω=>goeMatrix_trace_even_pow_le_real_opNorm k N hN r ω m)
    _ = (N:ℝ)*(∫ω,‖goeRealMatrix k N r ω‖^(2*m) ∂goeMeasure k) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

theorem exists_goe_trace_even_moment_constant : ∃C:ℝ,0<C ∧
    ∀k N:ℕ,0<N→∀r:Fin k,∀m:ℕ,m≤N→
      (∫ω,(Matrix.trace ((goeMatrix k N r ω)^(2*m))).re ∂goeMeasure k)≤(N:ℝ)*C^m :=
  ⟨6400*Real.exp 1,by positivity,goeMatrix_trace_even_moment⟩

end PolynomialWigner
