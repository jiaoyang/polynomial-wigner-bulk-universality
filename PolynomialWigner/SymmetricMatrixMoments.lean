import PolynomialWigner.IndependentCopies
import PolynomialWigner.HermitianTraceBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Jensen symmetrization and the pointwise Hermitian trace comparison in
the actual Euclidean operator norm. -/
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix.L2OpNorm
namespace PolynomialWigner

theorem integrable_bounded_norm_pow {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω→E} (hf : Measurable f)
    {B : ℝ} (hB : 0≤B) (hb : ∀x,‖f x‖≤B) (q : ℕ) :
    Integrable (fun x=>‖f x‖^q) μ := by
  apply (integrable_const (B^q)).mono' (hf.norm.pow_const q).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb x) _

theorem integral_norm_pow_le_symmetrized {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω→E} (hf : Measurable f)
    {B : ℝ} (hB : 0≤B) (hb : ∀x,‖f x‖≤B) (hzero : ∫x,f x ∂μ=0) (q : ℕ) :
    (∫x,‖f x‖^q ∂μ)≤∫x : Ω×Ω,‖f x.1-f x.2‖^q ∂μ.prod μ := by
  have hi : Integrable f μ := (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)
  have hs : Integrable (fun x : Ω×Ω=>‖f x.1-f x.2‖^q) (μ.prod μ) :=
    integrable_bounded_norm_pow ((hf.comp measurable_fst).sub (hf.comp measurable_snd))
      (by positivity : 0≤2*B)
      (fun x=>(norm_sub_le _ _).trans (by dsimp only [Function.comp_def]; linarith [hb x.1,hb x.2])) q
  rw [integral_prod _ hs]
  apply integral_mono (integrable_bounded_norm_pow hf hB hb q) hs.integral_prod_left
  intro x
  have hix : Integrable (fun y=>f x-f y) μ := (integrable_const _).sub hi
  have hixq := integrable_bounded_norm_pow (μ := μ) (f := fun y => f x-f y) (measurable_const.sub hf)
    (by positivity : 0≤2*B) (fun y=>(norm_sub_le _ _).trans (by linarith [hb x,hb y])) q
  have h := norm_integral_nat_pow_le μ q hix hixq
  simpa only [integral_sub (integrable_const _) hi,integral_const,
    measureReal_univ_eq_one,one_smul,hzero,sub_zero] using h

theorem hermitian_opNorm_even_pow_le_trace {N : ℕ} (hN : 0<N)
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (m : ℕ) :
    ‖A‖^(2*m)≤(Matrix.trace (A^(2*m))).re := by
  by_cases hm : m=0
  · simp only [hm,mul_zero,pow_zero,Matrix.trace_one,Complex.natCast_re]
    simpa using (show (1:ℝ)≤N by exact_mod_cast hN)
  · have hT := hermitian_trace_even_pow_nonneg A hA m
    let R : ℝ := (Matrix.trace (A^(2*m))).re^((2*m:ℕ):ℝ)⁻¹
    have hR : 0≤R := Real.rpow_nonneg hT _
    have hpow : R^(2*m)=(Matrix.trace (A^(2*m))).re :=
      Real.rpow_inv_natCast_pow hT (by omega)
    have hb := l2ActionBound_of_trace_even_pow_le A hA (Nat.pos_of_ne_zero hm) hR hpow.ge
    exact (pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_of_l2ActionBound A hR hb) _).trans_eq hpow

end PolynomialWigner
