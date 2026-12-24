import PolynomialWigner.SingleProductMajorant
import PolynomialWigner.ShrinkingEntryCutoff

/-! Truncation order is chosen first; a sufficiently small stochastic loss
then gives a dimension-independent Taylor majorant and a valid replacement
box on the shrinking entry disk. -/
noncomputable section
open Filter
namespace PolynomialWigner

theorem singleProductTaylorBudget_microscopic_scale {ι : Type*}
    (d : ℕ) (l : List ι) (L : ℕ) (K B : ℝ) (_hK : 0≤K) :
    ∃ ε A : ℝ,0<ε ∧0≤A ∧∀ᶠ N : ℕ in atTop,
      (((2*(d+1):ℕ):ℝ)^2)*(N:ℝ)^ε*(8*K*quarterEntryCutoff N)≤1/2 ∧
      2*(((2*(d+1):ℕ):ℝ)^3)*(N:ℝ)^ε*(8*K*quarterEntryCutoff N)≤1 ∧
      (N:ℝ)⁻¹*singleProductTaylorBudget d l L (2*(N:ℝ)^ε) K B≤A := by
  obtain ⟨A,hA,s,hs⟩ := singleProductTaylorBudget_exists_power d l L K B
  let ε : ℝ := 1/(8*((s:ℝ)+1))
  have hden : (8:ℝ)≤8*((s:ℝ)+1) := by nlinarith [(show 0≤(s:ℝ) from Nat.cast_nonneg s)]
  have hε : 0<ε := by dsimp [ε]; positivity
  have hεle : ε≤1/8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
  have hgap : 0<(1/4:ℝ)-ε := by linarith
  have hmul : ε*((s:ℝ)+1)=1/8 := by dsimp [ε]; field_simp; ring
  have hεs : ε*(s:ℝ)≤1 := by nlinarith
  let C₁ := (((2*(d+1):ℕ):ℝ)^2)*(8*K)
  let C₂ := 2*(((2*(d+1):ℕ):ℝ)^3)*(8*K)
  refine ⟨ε,A*2^s,hε,by positivity,?_⟩
  filter_upwards [eventually_constant_le_nat_rpow (max (2*C₁) C₂) ((1/4:ℝ)-ε) hgap,
    eventually_ge_atTop 1] with N hlarge hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hNε : 1≤(N:ℝ)^ε := Real.one_le_rpow hn1 hε.le
  have hpow : 0<(N:ℝ)^((1/4:ℝ)-ε) := Real.rpow_pos_of_pos hn _
  have he : (N:ℝ)^ε*quarterEntryCutoff N=((N:ℝ)^((1/4:ℝ)-ε))⁻¹ := by
    rw [quarterEntryCutoff_eq_rpow,←Real.rpow_add hn,←Real.rpow_neg hn.le]
    congr 1
    ring
  have h₁ : 2*C₁≤(N:ℝ)^((1/4:ℝ)-ε) := (le_max_left _ _).trans hlarge
  have h₂ : C₂≤(N:ℝ)^((1/4:ℝ)-ε) := (le_max_right _ _).trans hlarge
  refine ⟨?_,?_,?_⟩
  · calc
      _ = C₁*((N:ℝ)^ε*quarterEntryCutoff N) := by dsimp [C₁]; ring
      _ = C₁*((N:ℝ)^((1/4:ℝ)-ε))⁻¹ := by rw [he]
      _ ≤ ((N:ℝ)^((1/4:ℝ)-ε)/2)*((N:ℝ)^((1/4:ℝ)-ε))⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp; ring
  · calc
      _ = C₂*((N:ℝ)^ε*quarterEntryCutoff N) := by dsimp [C₂]; ring
      _ = C₂*((N:ℝ)^((1/4:ℝ)-ε))⁻¹ := by rw [he]
      _ ≤ ((N:ℝ)^((1/4:ℝ)-ε))*((N:ℝ)^((1/4:ℝ)-ε))⁻¹ :=
        mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = _ := mul_inv_cancel₀ (ne_of_gt hpow)
  · have hg := hs (2*(N:ℝ)^ε) (by linarith)
    have hp : ((N:ℝ)^ε)^s≤(N:ℝ) := by
      rw [←Real.rpow_mul_natCast hn.le]
      exact (Real.rpow_le_rpow_of_exponent_le hn1 hεs).trans_eq (Real.rpow_one _)
    calc
      _ ≤ (N:ℝ)⁻¹*(A*(2*(N:ℝ)^ε)^s) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = (A*2^s)*((N:ℝ)⁻¹*((N:ℝ)^ε)^s) := by rw [mul_pow]; ring
      _ ≤ (A*2^s)*((N:ℝ)⁻¹*(N:ℝ)) := by gcongr
      _ = _ := by rw [inv_mul_cancel₀ (ne_of_gt hn),mul_one]

end PolynomialWigner
