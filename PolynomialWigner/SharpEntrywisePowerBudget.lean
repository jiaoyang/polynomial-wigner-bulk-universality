import PolynomialWigner.OrdinaryBootstrapPowerBudget

/-! Power losses and the continuum mesh at the sharp square-root scale. -/
noncomputable section
open Filter
open scoped Topology
namespace PolynomialWigner

theorem sharp_mesh_power_identity (n γ e K : ℝ) (hn : 0 < n) :
    n^(1/2:ℝ)*(n*(8*n^(2*e+1-γ))^2+K)/n^6 =
      64*n^(4*e-5/2-2*γ)+K*n^(-11/2:ℝ) := by
  have he2 : n^((2*e+1-γ)*2)=(n^(2*e+1-γ))^2 := by
    simpa using Real.rpow_mul_natCast hn.le (2*e+1-γ) 2
  have h6 : n^(6:ℝ)=n^(6:ℕ) := by norm_cast
  rw [show 4*e-5/2-2*γ=((1/2:ℝ)+1+(2*e+1-γ)*2)-6 by ring,
    show (-11/2:ℝ)=(1/2:ℝ)-6 by norm_num]
  simp only [Real.rpow_sub hn,Real.rpow_add hn,Real.rpow_one,he2,h6]
  ring

theorem tendsto_sharp_rectangleMesh_scaled {γ e K : ℝ}
    (hγ : 0 < γ) (hγone : γ ≤ 1) (he : 0 ≤ e) (heγ : e ≤ γ/256)
    (hK : 0 ≤ K) :
    Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^(1/2:ℝ)*
      (rectangleLipschitzScale ((N+1:ℕ):ℝ) (((N+1:ℕ):ℝ)^(γ-1))
        (((N+1:ℕ):ℝ)^e) K / ((N+1:ℕ):ℝ)^6)) atTop (𝓝 0) := by
  have hpow {a : ℝ} (ha : a < 0) :
      Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^a) atTop (𝓝 0) := by
    simpa only [neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ht : Tendsto (fun N : ℕ=>64*((N+1:ℕ):ℝ)^(4*e-5/2-2*γ)+
      K*((N+1:ℕ):ℝ)^(-11/2:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      ((tendsto_const_nhds (x:=(64:ℝ))).mul (hpow (by linarith : 4*e-5/2-2*γ < 0))).add
        ((tendsto_const_nhds (x:=K)).mul (hpow (by norm_num : (-11/2:ℝ) < 0)))
  apply squeeze_zero (fun N=>by unfold rectangleLipschitzScale; positivity) _ ht
  intro N
  rw [← sharp_mesh_power_identity _ γ e K (by positivity)]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold rectangleLipschitzScale
  gcongr
  · unfold roughRectangleInverseScale
    positivity
  · exact roughRectangleInverseScale_le_power
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) hγone he

theorem eventually_sharp_rectangleMesh_le {γ e K : ℝ}
    (hγ : 0 < γ) (hγone : γ ≤ 1) (he : 0 ≤ e) (heγ : e ≤ γ/256)
    (hK : 0 ≤ K) (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop,C*(rectangleLipschitzScale ((N+1:ℕ):ℝ)
      (((N+1:ℕ):ℝ)^(γ-1)) (((N+1:ℕ):ℝ)^e) K / ((N+1:ℕ):ℝ)^6)
      ≤ a*((N+1:ℕ):ℝ)^(-1/2:ℝ) := by
  apply eventually_le_shiftedNat_rpow_of_scaled_tendsto (-1/2) _ C ha
  simpa only [neg_div,neg_neg] using tendsto_sharp_rectangleMesh_scaled hγ hγone he heγ hK

theorem eventually_sharp_coefficient_le {ε e : ℝ} (heε : 2*e < ε)
    (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop,C*(((N+1:ℕ):ℝ)^e)^2 ≤ a*((N+1:ℕ):ℝ)^ε := by
  have ht : Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^(-ε)*(((N+1:ℕ):ℝ)^e)^2)
      atTop (𝓝 0) := by
    have hh := tendsto_shiftedNat_rpow_mul (show -ε+e*2 < 0 by linarith)
    convert hh using 1
    ext N
    congr 1
    simpa using (Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ (N+1:ℕ)) e 2).symm
  exact eventually_le_shiftedNat_rpow_of_scaled_tendsto ε ht C ha

theorem sharp_scale_sum_le {n η ε C A mesh : ℝ}
    (hn : 1 ≤ n) (hη : 0 < η) (hηone : η ≤ 1) (hε : 0 ≤ ε)
    (hC : C*A^2 ≤ (1/2)*n^ε) (hmesh : mesh ≤ (1/2)*n^(-1/2:ℝ)) :
    C*A^2/(Real.sqrt n*Real.sqrt η)+mesh ≤ n^ε/(Real.sqrt n*Real.sqrt η) := by
  have hnp : 0 < n := zero_lt_one.trans_le hn
  have hsqrt : Real.sqrt η ≤ 1 := by simpa using Real.sqrt_le_sqrt hηone
  have hpow : 1 ≤ n^ε := Real.one_le_rpow hn hε
  have hneg : n^(-1/2:ℝ)=1/Real.sqrt n := by
    rw [Real.sqrt_eq_rpow,show (-1/2:ℝ)=-(1/2:ℝ) by ring,Real.rpow_neg hnp.le]
    simp only [one_div]
  have hbase : n^(-1/2:ℝ) ≤ n^ε/(Real.sqrt n*Real.sqrt η) := by
    rw [hneg]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hnp) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg n),
      mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg n)]
  have h₁ := div_le_div_of_nonneg_right hC (show 0 ≤ Real.sqrt n*Real.sqrt η by positivity)
  have h₂ := hmesh.trans (mul_le_mul_of_nonneg_left hbase (by norm_num : (0:ℝ) ≤ 1/2))
  calc
    C*A^2/(Real.sqrt n*Real.sqrt η)+mesh
      ≤ ((1/2)*n^ε)/(Real.sqrt n*Real.sqrt η)+(1/2)*(n^ε/(Real.sqrt n*Real.sqrt η)) := add_le_add h₁ h₂
    _ = _ := by ring

end PolynomialWigner
