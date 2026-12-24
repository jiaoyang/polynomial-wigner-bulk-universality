import PolynomialWigner.WignerOperatorNorm
import PolynomialWigner.MinimalSchurL2

/-! Fixed free polynomials and actual minimal Schur coefficients inherit
Euclidean operator stochastic domination from the original Wigner inputs.
The cutoff exponent is chosen after the desired stochastic-domination loss. -/
noncomputable section
open scoped BigOperators ENNReal Matrix.L2OpNorm
open MeasureTheory Filter
namespace PolynomialWigner
set_option maxHeartbeats 1000000

section PolynomialBlock
variable {k : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

def polynomialBlockDegree (P : Matrix ι κ (NCPolynomial k)) : ℕ :=
  ∑i,∑j,freePolynomialDegree (P i j)

theorem polynomialBlockL2Constant_le_power (P : Matrix ι κ (NCPolynomial k))
    {R : ℝ} (hR : 1≤R) :
    polynomialBlockL2Constant P R≤polynomialBlockL2Constant P 1*R^polynomialBlockDegree P := by
  have hdeg (i : ι) (j : κ) : freePolynomialDegree (P i j)≤polynomialBlockDegree P := by
    exact (Finset.single_le_sum (f:=fun j=>freePolynomialDegree (P i j))
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun i=>∑j,freePolynomialDegree (P i j))
        (fun _ _=>Nat.zero_le _) (Finset.mem_univ i))
  have hR0 := zero_le_one.trans hR
  unfold polynomialBlockL2Constant
  have hs : (Fintype.card κ:ℝ)*(∑i,∑j,(freeCoefficientNormSum (P i j)*R^freePolynomialDegree (P i j))^2)≤
      ((Fintype.card κ:ℝ)*(∑i,∑j,freeCoefficientNormSum (P i j)^2))*(R^polynomialBlockDegree P)^2 := by
    rw [mul_assoc,Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg hR0 _) (pow_le_pow_right₀ hR (hdeg i j)) 2) (sq_nonneg _)
  apply (Real.sqrt_le_sqrt hs).trans_eq
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (pow_nonneg hR0 _)]
  simp only [one_pow,mul_one]

end PolynomialBlock

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- Any fixed polynomial dependence on the simultaneous input operator cutoff
has stochastic size one. The constants and degree must be uniform in N. -/
theorem polynomialGrowth_stochasticallyDominated (A : ℕ → Ω → ℝ)
    (C : ℝ) (d : ℕ)
    (hA : ∀N, 0<N → ∀R : ℝ, 1≤R → ∀ω,
      (∀r,‖W.X N r ω‖≤R) → |A N ω|≤C*R^d) :
    StochasticallyDominated μ A (fun _=>1) := by
  classical
  refine ⟨Eventually.of_forall (fun _=>zero_lt_one),?_⟩
  intro ε D hε hD
  let δ : ℝ := ε/(2*(d+1))
  have hδ : 0<δ := div_pos hε (by positivity)
  have hδd : δ*d≤ε/2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0<2*((d:ℝ)+1) by positivity)).mpr
    nlinarith
  have hCevent : ∀ᶠ N : ℕ in atTop, C≤(N:ℝ)^(ε/2) :=
    ((tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop C)
  filter_upwards [W.eventually_uniform_l2ActionBound_probability δ D hδ hD,hCevent,
    eventually_ge_atTop 1] with N htail hCN hN
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hnpos : (0:ℝ)<N := zero_lt_one.trans_le hn1
  apply le_trans (measure_mono ?_) htail
  intro ω hω
  by_contra hn
  have hb (r : Fin k) : L2ActionBound (W.X N r ω) ((N:ℝ)^δ) := by
    by_contra hr
    exact hn ⟨r,hr⟩
  have ha := hA N (by omega) ((N:ℝ)^δ) (Real.one_le_rpow hn1 hδ.le) ω
    (fun r=>opNorm_le_of_l2ActionBound _ (Real.rpow_nonneg hnpos.le _) (hb r))
  have hbound : |A N ω|≤(N:ℝ)^ε := by
    calc
      _≤C*((N:ℝ)^δ)^d := ha
      _≤(N:ℝ)^(ε/2)*((N:ℝ)^δ)^d :=
        mul_le_mul_of_nonneg_right hCN (pow_nonneg (Real.rpow_nonneg hnpos.le _) _)
      _=(N:ℝ)^(ε/2+δ*d) := by rw [←Real.rpow_mul_natCast hnpos.le,←Real.rpow_add hnpos]
      _≤(N:ℝ)^ε := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  exact (not_lt_of_ge hbound) (by simpa only [mul_one] using hω)

/-- Every fixed noncommutative polynomial of the original inputs has
Euclidean operator norm stochastically dominated by one. -/
theorem evalMatrix_operatorNorm_stochasticallyDominated (p : NCPolynomial k) :
    StochasticallyDominated μ (fun N ω=>‖evalMatrix p (fun r=>W.X N r ω)‖) (fun _=>1) := by
  apply W.polynomialGrowth_stochasticallyDominated _ (freeCoefficientNormSum p)
    (freePolynomialDegree p)
  intro N hN R hR ω hX
  letI : NeZero N := ⟨by omega⟩
  simpa only [abs_of_nonneg (norm_nonneg _)] using norm_evalStarAlgebra_le p (fun r=>W.X N r ω) R hR hX

/-- Rectangular matrices of fixed polynomials have the same dimension-free
stochastic bound, including their finite internal block dimensions. -/
theorem evalPolynomialMatrix_operatorNorm_stochasticallyDominated
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix ι κ (NCPolynomial k)) :
    StochasticallyDominated μ (fun N ω=>‖evalPolynomialMatrix P (fun r=>W.X N r ω)‖) (fun _=>1) := by
  classical
  apply W.polynomialGrowth_stochasticallyDominated _ (polynomialBlockL2Constant P 1)
    (polynomialBlockDegree P)
  intro N hN R hR ω hX
  letI : NeZero N := ⟨by omega⟩
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (l2OpNorm_le_of_action _ _ (polynomialBlockL2Constant_nonneg P R)
    (l2ActionBound_evalPolynomialMatrix P (fun r=>W.X N r ω) R hR hX)).trans
      (polynomialBlockL2Constant_le_power P hR)

section MinimalSchur
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))

/-- The actual minimal-pencil Schur background, in the physical L2 norm. -/
theorem minimalSchurBackground_stochasticallyDominated :
    StochasticallyDominated μ
      (fun N ω=>‖minimalSchurBackground p b₀ hb hr B (fun r=>W.X N r ω)‖) (fun _=>1) := by
  let P := minimalSchurBackgroundPolynomial p b₀ hb hr B
  apply W.polynomialGrowth_stochasticallyDominated _ (polynomialBlockL2Constant P 1)
    (polynomialBlockDegree P)
  intro N hN R hR ω hX
  letI : NeZero N := ⟨by omega⟩
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (l2OpNorm_le_of_action _ _ (polynomialBlockL2Constant_nonneg P R)
    (minimalSchurBackground_l2_bound p b₀ hb hr B (fun r=>W.X N r ω) R hR hX)).trans
      (polynomialBlockL2Constant_le_power P hR)

/-- The actual Schur lift has stochastic size one; its polynomial growth in
the input cutoff is absorbed into an arbitrarily small final N exponent. -/
theorem minimalSchurLift_stochasticallyDominated :
    StochasticallyDominated μ
      (fun N ω=>‖minimalSchurLift p b₀ hb hr B (fun r=>W.X N r ω)‖) (fun _=>1) := by
  let P := minimalSchurLiftPolynomial p b₀ hb hr B
  apply W.polynomialGrowth_stochasticallyDominated _ (polynomialBlockL2Constant P 1)
    (polynomialBlockDegree P)
  intro N hN R hR ω hX
  letI : NeZero N := ⟨by omega⟩
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (l2OpNorm_le_of_action _ _ (polynomialBlockL2Constant_nonneg P R)
    (minimalSchurLift_l2_bound p b₀ hb hr B (fun r=>W.X N r ω) R hR hX)).trans
      (polynomialBlockL2Constant_le_power P hR)

theorem minimalSchurLift_adjoint_stochasticallyDominated :
    StochasticallyDominated μ
      (fun N ω=>‖(minimalSchurLift p b₀ hb hr B (fun r=>W.X N r ω)).conjTranspose‖) (fun _=>1) := by
  simpa only [Matrix.l2_opNorm_conjTranspose] using W.minimalSchurLift_stochasticallyDominated p b₀ hb hr B

end MinimalSchur

end WignerInput
end PolynomialWigner
