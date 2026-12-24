import PolynomialWigner.SharpEntrywisePowerBudget

/-! Power absorption for the averaged local-law grid and continuum error. -/
noncomputable section
open Filter
open scoped Topology
namespace PolynomialWigner

 theorem squareRootScale_sq {n η : ℝ} (hn : 0≤n) (hη : 0≤η) (e : ℝ) :
    (n^e/(Real.sqrt n*Real.sqrt η))^2=(n^e)^2/(n*η) := by
  rw [div_pow,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt hη]

 theorem squareRootScale_sq_lower {n η e : ℝ} (hn : 1≤n) (hη : 0<η) (hu : η≤1) (he : 0≤e) :
    1/n≤(n^e/(Real.sqrt n*Real.sqrt η))^2 := by
  rw [squareRootScale_sq (zero_le_one.trans hn) hη.le]
  have hp : 1≤n^e := Real.one_le_rpow hn he
  have hn0 : 0<n := zero_lt_one.trans_le hn
  apply (div_le_div_iff₀ hn0 (mul_pos hn0 hη)).mpr
  nlinarith [sq_nonneg (n^e-1)]

 theorem eventually_averaged_rectangleMesh_le (B L C : ℝ) (hL : 0≤L) (hC : 0≤C)
    {a : ℝ} (ha : 0<a) :
    ∀ᶠN : ℕ in atTop,((((N+1:ℕ):ℝ)*B^2+L)*C)/((N+1:ℕ):ℝ)^6 ≤
      a/((N+1:ℕ):ℝ) := by
  have ht : Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^(-(-1:ℝ))*
      ((((N+1:ℕ):ℝ)*B^2+L)/((N+1:ℕ):ℝ)^6)) atTop (𝓝 0) := by
    have h4 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<4)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h5 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<5)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hh := ((tendsto_const_nhds (x:=B^2)).mul h4).add ((tendsto_const_nhds (x:=L)).mul h5)
    simp only [mul_zero,add_zero] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro N
    have hn : (0:ℝ)<(N+1:ℕ) := by positivity
    change B^2*((N+1:ℕ):ℝ)^(-4:ℝ)+L*((N+1:ℕ):ℝ)^(-5:ℝ)=
      ((N+1:ℕ):ℝ)^(-(-1:ℝ))*((((N+1:ℕ):ℝ)*B^2+L)/((N+1:ℕ):ℝ)^6)
    have hp4 : ((N+1:ℕ):ℝ)^(-4:ℝ)=(((N+1:ℕ):ℝ)^4)⁻¹ := by
      rw [show (-4:ℝ)=-((4:ℕ):ℝ) by norm_num,Real.rpow_neg hn.le,Real.rpow_natCast]
    have hp5 : ((N+1:ℕ):ℝ)^(-5:ℝ)=(((N+1:ℕ):ℝ)^5)⁻¹ := by
      rw [show (-5:ℝ)=-((5:ℕ):ℝ) by norm_num,Real.rpow_neg hn.le,Real.rpow_natCast]
    rw [hp4,hp5,neg_neg,Real.rpow_one]
    field_simp
    ring
  have hh := eventually_le_shiftedNat_rpow_of_scaled_tendsto (-1) ht C ha
  filter_upwards [hh] with N hN
  simpa only [Real.rpow_neg_one,mul_div_assoc,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hN

 theorem averaged_scale_sum_le {n η ε A mesh : ℝ}
    (hn : 1≤n) (hη : 0<η) (hu : η≤1) (hε : 0≤ε)
    (hA : A≤(1/2)*n^ε) (hmesh : mesh≤(1/2)/n) :
    A/(n*η)+mesh≤n^ε/(n*η) := by
  have hn0 : 0<n := zero_lt_one.trans_le hn
  have hp : 1≤n^ε := Real.one_le_rpow hn hε
  have hb : 1/n≤n^ε/(n*η) := by
    apply (div_le_div_iff₀ hn0 (mul_pos hn0 hη)).mpr
    nlinarith
  have h₁ := div_le_div_of_nonneg_right hA (show 0≤n*η by positivity)
  have h₂ : mesh≤(1/2)*(n^ε/(n*η)) := by
    apply hmesh.trans
    convert mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤1/2) using 1 <;> ring
  calc
    _ ≤ ((1/2)*n^ε)/(n*η)+(1/2)*(n^ε/(n*η)) := add_le_add h₁ h₂
    _ = _ := by ring

end PolynomialWigner
