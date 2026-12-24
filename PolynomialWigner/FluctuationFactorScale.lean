import PolynomialWigner.CenteredFactorGoodBounds
import PolynomialWigner.MinorSharpPowerBounds

/-! Uniform numerical scale comparisons for fixed-length fluctuation factors. -/
noncomputable section
open Filter
open scoped Topology
namespace PolynomialWigner

 theorem inverse_sqrt_scale_ge_inverse {n η : ℝ} (hn : 1≤n) (hη : 0<η) (hu : η≤1) :
    n⁻¹ ≤ 1/(Real.sqrt n*Real.sqrt η) := by
  have hn0 : 0<n := lt_of_lt_of_le zero_lt_one hn
  have hs : Real.sqrt n≤n := (Real.sqrt_le_iff).mpr ⟨hn0.le,by nlinarith⟩
  have ht : Real.sqrt η≤1 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by nlinarith⟩
  have hd : 0<Real.sqrt n*Real.sqrt η := mul_pos (Real.sqrt_pos.mpr hn0) (Real.sqrt_pos.mpr hη)
  rw [←one_div n]
  apply one_div_le_one_div_of_le hd
  calc
    Real.sqrt n*Real.sqrt η ≤ n*1 := mul_le_mul hs ht (Real.sqrt_nonneg _) hn0.le
    _ = n := mul_one _

 theorem fluctuation_scale_lower {n η : ℝ} (hn : 1≤n) (hη : 0<η) (hu : η≤1)
    (b B : ℕ) (hb : b≤B) : n^(-(B:ℝ)) ≤ (1/(Real.sqrt n*Real.sqrt η))^b := by
  have hn0 : 0<n := lt_of_lt_of_le zero_lt_one hn
  calc
    n^(-(B:ℝ)) ≤ n^(-(b:ℝ)) := Real.rpow_le_rpow_of_exponent_le hn (by
      have hh : (b:ℝ)≤B := by exact_mod_cast hb
      linarith)
    _ = (n⁻¹)^b := by rw [Real.rpow_neg hn0.le,Real.rpow_natCast,inv_pow]
    _ ≤ _ := pow_le_pow_left₀ (inv_nonneg.mpr hn0.le) (inverse_sqrt_scale_ge_inverse hn hη hu) b

 theorem factor_loss_absorption (B : ℕ) (hB : 0<B) (C : ℝ) {e : ℝ} (he : 0<e) :
    ∀ᶠN : ℕ in atTop,∀b : ℕ,b≤B→∀ψ : ℝ,0≤ψ→
      C*((((N+1:ℕ):ℝ)^(e/(2*(B:ℝ))))*ψ)^b ≤ ((N+1:ℕ):ℝ)^e*ψ^b := by
  have hc := (tendsto_add_atTop_nat 1).eventually
    (eventually_constant_le_nat_rpow C (e/2) (half_pos he))
  filter_upwards [hc] with N hc
  intro b hb ψ hψ
  have hn : (0:ℝ)<(N+1:ℕ) := by positivity
  have hn1 : (1:ℝ)≤(N+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hBR : (0:ℝ)<B := by exact_mod_cast hB
  have hexp : e/(2*(B:ℝ))*(b:ℝ) ≤ e/2 := by
    have hbR : (b:ℝ)≤B := by exact_mod_cast hb
    have hh := mul_le_mul_of_nonneg_left hbR (show 0≤e/(2*(B:ℝ)) by positivity)
    have heq : e/(2*(B:ℝ))*(B:ℝ)=e/2 := by field_simp; ring
    exact hh.trans_eq heq
  rw [mul_pow,←Real.rpow_mul_natCast hn.le]
  calc
    C*(((N+1:ℕ):ℝ)^(e/(2*(B:ℝ))*(b:ℝ))*ψ^b) ≤
      ((N+1:ℕ):ℝ)^(e/2)*(((N+1:ℕ):ℝ)^(e/(2*(B:ℝ))*(b:ℝ))*ψ^b) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ ((N+1:ℕ):ℝ)^(e/2)*(((N+1:ℕ):ℝ)^(e/2)*ψ^b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn1 hexp) (pow_nonneg hψ b)) (by positivity)
    _ = _ := by rw [←mul_assoc,←Real.rpow_add hn]; congr 2; ring

end PolynomialWigner
