import PolynomialWigner.HighImaginaryPath

/-! The explicit exponent budget for spectral-grid descent. Every fixed
constant is absorbed after choosing the loss exponent, uniformly in N. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace PolynomialWigner

theorem tendsto_shiftedNat_rpow_ratio {a b : ℝ} (hab : a<b) :
    Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^a/((N+1:ℕ):ℝ)^b) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  convert h using 1
  ext N
  rw [←Real.rpow_sub (by positivity : (0:ℝ)<(N+1:ℕ))]
  congr 1
  ring

theorem tendsto_shiftedNat_rpow_mul {a b : ℝ} (hab : a+b<0) :
    Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^a*((N+1:ℕ):ℝ)^b) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show 0 < -(a+b) by linarith)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  convert h using 1
  ext N
  rw [←Real.rpow_add (by positivity : (0:ℝ)<(N+1:ℕ)),neg_neg]
  rfl

/-- A scaled error tending to zero is eventually below any positive multiple
of the corresponding power. -/
theorem eventually_le_shiftedNat_rpow_of_scaled_tendsto {F : ℕ → ℝ} (a : ℝ)
    (hF : Tendsto (fun N=>((N+1:ℕ):ℝ)^(-a)*F N) atTop (𝓝 0))
    (C : ℝ) {c : ℝ} (hc : 0<c) :
    ∀ᶠ N : ℕ in atTop,C*F N≤c*((N+1:ℕ):ℝ)^a := by
  have htc : Tendsto (fun N=>C*(((N+1:ℕ):ℝ)^(-a)*F N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hF
  have ht := htc.eventually (gt_mem_nhds hc)
  filter_upwards [ht] with N hN
  have hp : (0:ℝ)<((N+1:ℕ):ℝ)^a := Real.rpow_pos_of_pos (by positivity) _
  have hh := mul_le_mul_of_nonneg_right hN.le hp.le
  have he : (C*(((N+1:ℕ):ℝ)^(-a)*F N))*((N+1:ℕ):ℝ)^a=C*F N := by
    rw [Real.rpow_neg (by positivity : (0:ℝ)≤(N+1:ℕ))]
    field_simp
  rwa [he] at hh

def branchSourcePower (γ : ℝ) (N : ℕ) : ℝ :=
  ((N+1:ℕ):ℝ)^(2*(γ/256)-γ/2)+
  ((N+1:ℕ):ℝ)^(γ/16+2*(γ/256)-γ)+
  ((N+1:ℕ):ℝ)^(γ/256-1/2)

def roughSourcePower (γ : ℝ) (N : ℕ) : ℝ :=
  ((N+1:ℕ):ℝ)^(2*(γ/256)-1/2)+
  ((N+1:ℕ):ℝ)^(γ/16+3*(γ/256)-1)

theorem branchSourcePower_nonneg (γ : ℝ) (N : ℕ) : 0≤branchSourcePower γ N := by
  unfold branchSourcePower
  positivity

theorem roughSourcePower_nonneg (γ : ℝ) (N : ℕ) : 0≤roughSourcePower γ N := by
  unfold roughSourcePower
  positivity

theorem tendsto_branchSourcePower_scaled {γ : ℝ} (hγ : 0<γ) (hγone : γ≤1) :
    Tendsto (fun N=>((N+1:ℕ):ℝ)^(γ/16)*branchSourcePower γ N) atTop (𝓝 0) := by
  have h₁ := tendsto_shiftedNat_rpow_mul
    (show γ/16+(2*(γ/256)-γ/2)<0 by linarith)
  have h₂ := tendsto_shiftedNat_rpow_mul
    (show γ/16+(γ/16+2*(γ/256)-γ)<0 by linarith)
  have h₃ := tendsto_shiftedNat_rpow_mul
    (show γ/16+(γ/256-1/2)<0 by linarith)
  simpa only [branchSourcePower,mul_add,add_zero] using (h₁.add h₂).add h₃

theorem tendsto_roughSourcePower_scaled {γ : ℝ} (hγ : 0<γ) (hγone : γ≤1) :
    Tendsto (fun N=>((N+1:ℕ):ℝ)^(γ/16)*roughSourcePower γ N) atTop (𝓝 0) := by
  have h₁ := tendsto_shiftedNat_rpow_mul
    (show γ/16+(2*(γ/256)-1/2)<0 by linarith)
  have h₂ := tendsto_shiftedNat_rpow_mul
    (show γ/16+(γ/16+3*(γ/256)-1)<0 by linarith)
  simpa only [roughSourcePower,mul_add,add_zero] using h₁.add h₂

theorem eventually_branchSourcePower_le {γ : ℝ} (hγ : 0<γ) (hγone : γ≤1)
    (C : ℝ) {c : ℝ} (hc : 0<c) :
    ∀ᶠ N : ℕ in atTop,C*branchSourcePower γ N≤c*((N+1:ℕ):ℝ)^(-(γ/16)) := by
  apply eventually_le_shiftedNat_rpow_of_scaled_tendsto _ _ C hc
  simpa only [neg_neg] using tendsto_branchSourcePower_scaled hγ hγone

theorem eventually_roughSourcePower_le {γ : ℝ} (hγ : 0<γ) (hγone : γ≤1)
    (C : ℝ) {c : ℝ} (hc : 0<c) :
    ∀ᶠ N : ℕ in atTop,C*roughSourcePower γ N≤c*((N+1:ℕ):ℝ)^(-(γ/16)) := by
  apply eventually_le_shiftedNat_rpow_of_scaled_tendsto _ _ C hc
  simpa only [neg_neg] using tendsto_roughSourcePower_scaled hγ hγone

def spectralMeshErrorPower (γ K : ℝ) (N : ℕ) : ℝ :=
  ((((N+1:ℕ):ℝ)*(8*((N+1:ℕ):ℝ)^(2*(γ/256)+1-γ))^2)+K)*
    ((N+1:ℕ):ℝ)^(γ/16)/((N+1:ℕ):ℝ)^6

theorem spectralMeshErrorPower_scaled_eq (γ K : ℝ) (N : ℕ) :
    ((N+1:ℕ):ℝ)^(γ/16)*spectralMeshErrorPower γ K N=
      64*((N+1:ℕ):ℝ)^(4*(γ/256)-3-2*γ+2*(γ/16))+
        K*((N+1:ℕ):ℝ)^(2*(γ/16)-6) := by
  have algebra (x h e K : ℝ) (hx : 0<x) :
      x^h*(x*(8*x^e)^2+K)*x^h/x^6=
        64*x^(2*h+2*e-5)+K*x^(2*h-6) := by
    have he2 : x^(e*2)=(x^e)^2 := by simpa using Real.rpow_mul_natCast hx.le e 2
    have h6 : x^(6:ℝ)=x^(6:ℕ) := by norm_cast
    rw [show 2*h+2*e-5=(h+1+e*2+h)-6 by ring,
      show 2*h-6=(h+h)-6 by ring]
    simp only [Real.rpow_sub hx,Real.rpow_add hx,Real.rpow_one,he2,h6]
    ring
  unfold spectralMeshErrorPower
  have he : 2*(γ/16)+2*(2*(γ/256)+1-γ)-5=4*(γ/256)-3-2*γ+2*(γ/16) := by ring
  simpa only [he,mul_div_assoc,mul_assoc] using
    algebra ((N+1:ℕ):ℝ) (γ/16) (2*(γ/256)+1-γ) K (by positivity)

theorem tendsto_spectralMeshErrorPower_scaled {γ : ℝ} (hγ : 0<γ) (hγone : γ≤1) (K : ℝ) :
    Tendsto (fun N=>((N+1:ℕ):ℝ)^(γ/16)*spectralMeshErrorPower γ K N) atTop (𝓝 0) := by
  have h₁ := (tendsto_rpow_neg_atTop
    (show 0 < -(4*(γ/256)-3-2*γ+2*(γ/16)) by linarith)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h₂ := (tendsto_rpow_neg_atTop
    (show 0 < -(2*(γ/16)-6) by linarith)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  simpa only [spectralMeshErrorPower_scaled_eq,neg_neg,mul_zero,add_zero] using
    (tendsto_const_nhds.mul h₁).add (tendsto_const_nhds.mul h₂)

theorem eventually_spectralMeshErrorPower_le {γ : ℝ} (hγ : 0<γ) (hγone : γ≤1)
    (K C : ℝ) {c : ℝ} (hc : 0<c) :
    ∀ᶠ N : ℕ in atTop,C*spectralMeshErrorPower γ K N≤c*((N+1:ℕ):ℝ)^(-(γ/16)) := by
  apply eventually_le_shiftedNat_rpow_of_scaled_tendsto _ _ C hc
  simpa only [neg_neg] using tendsto_spectralMeshErrorPower_scaled hγ hγone K

end PolynomialWigner
