import PolynomialWigner.UniformSchurSourceBounds
import PolynomialWigner.SchurSourceScalarAlgebra

/-! The actual uniform Schur-source scales are smaller than the shrinking
entrywise bootstrap radius. Only original fixed pencil constants remain. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}

theorem Pencil.branchQuadraticScale_le_power (P : Pencil k d) {n γ m : ℝ}
    (hn : 1≤n) (hγ : γ≤1) (hm : 0≤m) (e : ℝ) :
    P.branchQuadraticScale n (n^(γ-1)) m (n^e)≤
      Real.sqrt (2*P.schurCoefficientEnergyConstant*(d+1:ℝ)*(m+3))*n^(2*e-γ/2) := by
  have hnp : 0<n := zero_lt_one.trans_le hn
  have ht : 0<n^(γ-1) := Real.rpow_pos_of_pos hnp _
  have ht1 : n^(γ-1)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have h := quadratic_sqrt_scale_le P.schurCoefficientEnergyConstant_nonneg
    (by positivity : (0:ℝ)≤d+1) hnp ht ht1 (Real.rpow_nonneg hnp.le e)
    (show 0≤m+2 by linarith)
  have he : m+2+1=m+3 := by ring
  simpa only [Pencil.branchQuadraticScale,he,mul_div_assoc,rpow_square_div_sqrt n e γ hnp] using h

theorem Pencil.branchLinearScale_le_power (P : Pencil k d) {n γ m : ℝ}
    (hn : 1≤n) (hγ : γ≤1) (hm : 0≤m) (e : ℝ) :
    P.branchLinearScale n (n^(γ-1)) m (n^e)≤
      Real.sqrt (2*(∑r,entryEnergy (P.K r))*(d+1:ℝ)*(m+3))*n^(2*e-γ/2) := by
  have hnp : 0<n := zero_lt_one.trans_le hn
  have ht : 0<n^(γ-1) := Real.rpow_pos_of_pos hnp _
  have ht1 : n^(γ-1)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have h := linear_sqrt_scale_le (K:=∑r : Fin k,entryEnergy (P.K r))
    (Finset.sum_nonneg (fun r _=>entryEnergy_nonneg (P.K r)))
    (by positivity : (0:ℝ)≤d+1) hnp ht ht1 (Real.rpow_nonneg hnp.le e)
    (show 0≤m+2 by linarith)
  have he : m+2+1=m+3 := by ring
  simpa only [Pencil.branchLinearScale,he,mul_div_assoc,rpow_square_div_sqrt n e γ hnp] using h

theorem Pencil.branchDysonScale_le_powers (P : Pencil k d) {n γ m q : ℝ}
    (hn : 1≤n) (hγ : γ≤1) (hm : 0≤m) (hq : 0≤q)
    {h e : ℝ} (hh : 0≤h) (he : 0≤e) :
    P.branchDysonScale n (n^(γ-1)) m (q*n^h) (n^e)≤
      n^(e-1/2)+Real.sqrt (2*P.schurCoefficientEnergyConstant*(d+1:ℝ)*(m+3))*n^(2*e-γ/2)+
      (‖P.varianceCLM‖*(m+1)+‖P.varianceCLM‖*(d+1:ℝ)^3*(2*q)*(2*(m+2)))*n^(h+2*e-γ) := by
  have hnp : 0<n := zero_lt_one.trans_le hn
  have ht : 0<n^(γ-1) := Real.rpow_pos_of_pos hnp _
  have ht1 : n^(γ-1)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have hrow := schur_row_scale_le (A:=n^e) ht ht1 (show 0≤m+1 by linarith)
  have hbase : n⁻¹≤n^(h+2*e-γ) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hrem : ‖P.varianceCLM‖*n⁻¹*(m+1+(d+1:ℝ)^3*(2*(q*n^h))*(2*(n^e)^2+2*(n^e)^2*(m+1)/n^(γ-1)))≤
      (‖P.varianceCLM‖*(m+1)+‖P.varianceCLM‖*(d+1:ℝ)^3*(2*q)*(2*(m+2)))*n^(h+2*e-γ) := by
    calc
      _≤‖P.varianceCLM‖*n⁻¹*(m+1+(d+1:ℝ)^3*(2*(q*n^h))*(2*(m+2)*(n^e)^2/n^(γ-1))) := by
        gcongr
        simpa only [show m+1+1=m+2 by ring] using hrow
      _=‖P.varianceCLM‖*(m+1)*n⁻¹+
          (‖P.varianceCLM‖*(d+1:ℝ)^3*(2*q)*(2*(m+2)))*(n⁻¹*n^h*(n^e)^2/n^(γ-1)) := by ring
      _=‖P.varianceCLM‖*(m+1)*n⁻¹+
          (‖P.varianceCLM‖*(d+1:ℝ)^3*(2*q)*(2*(m+2)))*n^(h+2*e-γ) := by rw [rpow_top_row_identity n h e γ hnp]
      _≤_ := by nlinarith [mul_le_mul_of_nonneg_left hbase (mul_nonneg (norm_nonneg P.varianceCLM) (by linarith : 0≤m+1))]
  exact (add_le_add (add_le_add (le_of_eq (rpow_div_sqrt n e hnp))
    (P.branchQuadraticScale_le_power hn hγ hm e)) hrem)

theorem Pencil.tendsto_branchLinearScale_scaled (P : Pencil k d) {γ m : ℝ}
    (hγ : 0<γ) (hγone : γ≤1) (hm : 0≤m) :
    Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^(γ/16)*P.branchLinearScale
      ((N+1:ℕ):ℝ) (((N+1:ℕ):ℝ)^(γ-1)) m (((N+1:ℕ):ℝ)^(γ/256))) atTop (𝓝 0) := by
  let C := Real.sqrt (2*(∑r,entryEnergy (P.K r))*(d+1:ℝ)*(m+3))
  have ht : Tendsto (fun N : ℕ=>C*(((N+1:ℕ):ℝ)^(γ/16)*((N+1:ℕ):ℝ)^(2*(γ/256)-γ/2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_shiftedNat_rpow_mul (show γ/16+(2*(γ/256)-γ/2)<0 by linarith))
  apply squeeze_zero (fun N=>mul_nonneg (by positivity) (P.branchLinearScale_nonneg (by positivity))) _ ht
  intro N
  have h := mul_le_mul_of_nonneg_left (P.branchLinearScale_le_power (n:=((N+1:ℕ):ℝ))
    (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) hγone hm (γ/256))
    (Real.rpow_nonneg (by positivity : (0:ℝ)≤(N+1:ℕ)) (γ/16))
  simpa only [C,mul_left_comm] using h

theorem Pencil.tendsto_branchDysonScale_scaled (P : Pencil k d) {γ m q : ℝ}
    (hγ : 0<γ) (hγone : γ≤1) (hm : 0≤m) (hq : 0≤q) :
    Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^(γ/16)*P.branchDysonScale
      ((N+1:ℕ):ℝ) (((N+1:ℕ):ℝ)^(γ-1)) m
      (q*((N+1:ℕ):ℝ)^(γ/16)) (((N+1:ℕ):ℝ)^(γ/256))) atTop (𝓝 0) := by
  let C₁ := Real.sqrt (2*P.schurCoefficientEnergyConstant*(d+1:ℝ)*(m+3))
  let C₂ := ‖P.varianceCLM‖*(m+1)+‖P.varianceCLM‖*(d+1:ℝ)^3*(2*q)*(2*(m+2))
  let b := fun N : ℕ=>((N+1:ℕ):ℝ)^(γ/16)*(((N+1:ℕ):ℝ)^(γ/256-1/2)+
    C₁*((N+1:ℕ):ℝ)^(2*(γ/256)-γ/2)+C₂*((N+1:ℕ):ℝ)^(γ/16+2*(γ/256)-γ))
  have ht : Tendsto b atTop (𝓝 0) := by
    have h₀ := tendsto_shiftedNat_rpow_mul (show γ/16+(γ/256-1/2)<0 by linarith)
    have h₁ := tendsto_shiftedNat_rpow_mul (show γ/16+(2*(γ/256)-γ/2)<0 by linarith)
    have h₂ := tendsto_shiftedNat_rpow_mul (show γ/16+(γ/16+2*(γ/256)-γ)<0 by linarith)
    simpa only [b,mul_add,mul_left_comm,mul_zero,add_zero] using
      (h₀.add ((tendsto_const_nhds (x:=C₁)).mul h₁)).add ((tendsto_const_nhds (x:=C₂)).mul h₂)
  apply squeeze_zero (fun N=>mul_nonneg (by positivity) (P.branchDysonScale_nonneg
    (by positivity) (by positivity) hm (by positivity) (by positivity))) _ ht
  intro N
  exact mul_le_mul_of_nonneg_left (P.branchDysonScale_le_powers
    (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) hγone hm hq
    (by positivity) (by positivity)) (by positivity)

theorem Pencil.eventually_branchDysonScale_le (P : Pencil k d) {γ m q : ℝ}
    (hγ : 0<γ) (hγone : γ≤1) (hm : 0≤m) (hq : 0≤q)
    (C : ℝ) {c : ℝ} (hc : 0<c) :
    ∀ᶠ N : ℕ in atTop,C*P.branchDysonScale
      ((N+1:ℕ):ℝ) (((N+1:ℕ):ℝ)^(γ-1)) m
      (q*((N+1:ℕ):ℝ)^(γ/16)) (((N+1:ℕ):ℝ)^(γ/256))≤c*((N+1:ℕ):ℝ)^(-(γ/16)) := by
  apply eventually_le_shiftedNat_rpow_of_scaled_tendsto _ _ C hc
  simpa only [neg_neg] using P.tendsto_branchDysonScale_scaled hγ hγone hm hq

theorem Pencil.eventually_branchLinearScale_le (P : Pencil k d) {γ m : ℝ}
    (hγ : 0<γ) (hγone : γ≤1) (hm : 0≤m) (C : ℝ) {c : ℝ} (hc : 0<c) :
    ∀ᶠ N : ℕ in atTop,C*P.branchLinearScale
      ((N+1:ℕ):ℝ) (((N+1:ℕ):ℝ)^(γ-1)) m (((N+1:ℕ):ℝ)^(γ/256))≤c*((N+1:ℕ):ℝ)^(-(γ/16)) := by
  apply eventually_le_shiftedNat_rpow_of_scaled_tendsto _ _ C hc
  simpa only [neg_neg] using P.tendsto_branchLinearScale_scaled hγ hγone hm

end PolynomialWigner
