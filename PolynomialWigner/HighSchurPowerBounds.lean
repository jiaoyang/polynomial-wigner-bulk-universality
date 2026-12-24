import PolynomialWigner.HighHeightSchurSources
import PolynomialWigner.SchurSourceScalarAlgebra

/-! Power budgets for the genuine rough sources at the initializing height. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}

theorem high_quadratic_sqrt_identity {K D n A : ℝ}
    (hK : 0≤K) (hD : 0≤D) (hn : 0<n) (hA : 0≤A) :
    A*Real.sqrt (K*(n*D*(4*A)^2))/n=Real.sqrt (16*K*D)*A^2/Real.sqrt n := by
  have hC : 0≤16*K*D := by positivity
  calc
    _=A*Real.sqrt ((16*K*D)*(n*A^2))/n := by congr 3; ring
    _=A*(Real.sqrt (16*K*D)*(Real.sqrt n*A))/n := by
      rw [Real.sqrt_mul hC,Real.sqrt_mul hn.le,Real.sqrt_sq hA]
    _=(Real.sqrt (16*K*D)*A^2)*(Real.sqrt n/n) := by ring
    _=_ := by rw [Real.sqrt_div_self]; ring

theorem high_linear_sqrt_identity {K D n A : ℝ}
    (hK : 0≤K) (hD : 0≤D) (hA : 0≤A) :
    A*Real.sqrt (K*(D*(4*A)^2))/Real.sqrt n=Real.sqrt (16*K*D)*A^2/Real.sqrt n := by
  have hC : 0≤16*K*D := by positivity
  calc
    _=A*Real.sqrt ((16*K*D)*A^2)/Real.sqrt n := by congr 3; ring
    _=_ := by rw [Real.sqrt_mul hC,Real.sqrt_sq hA]; ring

theorem Pencil.highQuadraticScale_rpow (P : Pencil k d) {n : ℝ} (hn : 0<n) (e : ℝ) :
    P.highQuadraticScale n (n^e)=
      Real.sqrt (16*P.schurCoefficientEnergyConstant*(d+1:ℝ))*n^(2*e-1/2) := by
  unfold Pencil.highQuadraticScale
  rw [high_quadratic_sqrt_identity P.schurCoefficientEnergyConstant_nonneg (by positivity) hn (by positivity),
    mul_div_assoc,Real.sqrt_eq_rpow n,←Real.rpow_mul_natCast hn.le,←Real.rpow_sub hn]
  congr 2
  norm_num
  ring

theorem Pencil.highLinearScale_rpow (P : Pencil k d) {n : ℝ} (hn : 0<n) (e : ℝ) :
    P.highLinearScale n (n^e)=
      Real.sqrt (16*(∑r,entryEnergy (P.K r))*(d+1:ℝ))*n^(2*e-1/2) := by
  unfold Pencil.highLinearScale
  rw [high_linear_sqrt_identity (Finset.sum_nonneg (fun r _=>entryEnergy_nonneg (P.K r)))
      (by positivity) (by positivity),
    mul_div_assoc,Real.sqrt_eq_rpow n,←Real.rpow_mul_natCast hn.le,←Real.rpow_sub hn]
  congr 2
  norm_num
  ring

theorem Pencil.highDysonScale_le_powers (P : Pencil k d) {n T h e : ℝ}
    (hn : 1≤n) (hT : 0≤T) (hh : 0≤h) (he : 0≤e) (hehalf : e≤1/2) :
    let Q := Real.sqrt (16*P.schurCoefficientEnergyConstant*(d+1:ℝ))
    P.highDysonScale n (T*n^h) (n^e)≤
      (1+Q)*n^(2*e-1/2)+
      (4*‖P.varianceCLM‖+16*‖P.varianceCLM‖*(d+1:ℝ)^3*(T+1+Q+4*‖P.varianceCLM‖))*n^(h+3*e-1) := by
  intro Q
  have hnp : 0<n := zero_lt_one.trans_le hn
  have hQ : 0≤Q := Real.sqrt_nonneg _
  have hq := P.highQuadraticScale_rpow hnp e
  change P.highQuadraticScale n (n^e)=Q*n^(2*e-1/2) at hq
  have hdiag : n^e/Real.sqrt n≤n^(2*e-1/2) := by
    rw [rpow_div_sqrt n e hnp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hsmall : n^(2*e-1/2)≤n^e := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have heh : n^e≤n^(h+e) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hhh : n^h≤n^(h+e) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hparent : T*n^h+n^e/Real.sqrt n+P.highQuadraticScale n (n^e)+‖P.varianceCLM‖*(4*n^e)≤
      (T+1+Q+4*‖P.varianceCLM‖)*n^(h+e) := by
    rw [hq]
    calc
      _≤T*n^(h+e)+n^(h+e)+Q*n^(h+e)+(4*‖P.varianceCLM‖)*n^(h+e) := by
        apply add_le_add
        · exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hhh hT)
            (hdiag.trans (hsmall.trans heh))) (mul_le_mul_of_nonneg_left (hsmall.trans heh) hQ)
        · nlinarith [mul_le_mul_of_nonneg_left heh (mul_nonneg (by norm_num : (0:ℝ)≤4) (norm_nonneg P.varianceCLM))]
      _=_ := by ring
  have hrpow : n⁻¹*n^(h+e)*(n^e)^2=n^(h+3*e-1) := by
    rw [←Real.rpow_neg_one,←Real.rpow_mul_natCast hnp.le,←Real.rpow_add hnp,←Real.rpow_add hnp]
    congr 1
    norm_num
    ring
  have hfirst : n⁻¹*n^e≤n^(h+3*e-1) := by
    rw [←Real.rpow_neg_one,←Real.rpow_add hnp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hrem : ‖P.varianceCLM‖*n⁻¹*(4*n^e+(d+1:ℝ)^3*
      (T*n^h+n^e/Real.sqrt n+P.highQuadraticScale n (n^e)+‖P.varianceCLM‖*(4*n^e))*(4*n^e)^2)≤
      (4*‖P.varianceCLM‖+16*‖P.varianceCLM‖*(d+1:ℝ)^3*(T+1+Q+4*‖P.varianceCLM‖))*n^(h+3*e-1) := by
    calc
      _≤‖P.varianceCLM‖*n⁻¹*(4*n^e+(d+1:ℝ)^3*
        ((T+1+Q+4*‖P.varianceCLM‖)*n^(h+e))*(4*n^e)^2) := by gcongr
      _=(4*‖P.varianceCLM‖)*(n⁻¹*n^e)+
        (16*‖P.varianceCLM‖*(d+1:ℝ)^3*(T+1+Q+4*‖P.varianceCLM‖))*(n⁻¹*n^(h+e)*(n^e)^2) := by ring
      _≤_ := by rw [hrpow]; nlinarith [mul_le_mul_of_nonneg_left hfirst (mul_nonneg (by norm_num : (0:ℝ)≤4) (norm_nonneg P.varianceCLM))]
  unfold Pencil.highDysonScale
  apply add_le_add _ hrem
  rw [hq]
  nlinarith

theorem Pencil.tendsto_highLinearScale_scaled (P : Pencil k d) {γ : ℝ}
    (hγ : 0<γ) (hγone : γ≤1) :
    Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^(γ/16)*P.highLinearScale
      ((N+1:ℕ):ℝ) (((N+1:ℕ):ℝ)^(γ/256))) atTop (𝓝 0) := by
  have ht := tendsto_shiftedNat_rpow_mul (show γ/16+(2*(γ/256)-1/2)<0 by linarith)
  have he (N : ℕ) := P.highLinearScale_rpow (n:=((N+1:ℕ):ℝ)) (by positivity) (γ/256)
  simp_rw [he]
  simpa only [mul_left_comm,mul_zero] using
    (tendsto_const_nhds (x:=Real.sqrt (16*(∑r,entryEnergy (P.K r))*(d+1:ℝ)))).mul ht

theorem Pencil.tendsto_highDysonScale_scaled (P : Pencil k d) {γ T : ℝ}
    (hγ : 0<γ) (hγone : γ≤1) (hT : 0≤T) :
    Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^(γ/16)*P.highDysonScale
      ((N+1:ℕ):ℝ) (T*((N+1:ℕ):ℝ)^(γ/16)) (((N+1:ℕ):ℝ)^(γ/256))) atTop (𝓝 0) := by
  let Q := Real.sqrt (16*P.schurCoefficientEnergyConstant*(d+1:ℝ))
  let C := 4*‖P.varianceCLM‖+16*‖P.varianceCLM‖*(d+1:ℝ)^3*(T+1+Q+4*‖P.varianceCLM‖)
  let b := fun N : ℕ=>((N+1:ℕ):ℝ)^(γ/16)*((1+Q)*((N+1:ℕ):ℝ)^(2*(γ/256)-1/2)+
    C*((N+1:ℕ):ℝ)^(γ/16+3*(γ/256)-1))
  have ht : Tendsto b atTop (𝓝 0) := by
    have h₁ := tendsto_shiftedNat_rpow_mul (show γ/16+(2*(γ/256)-1/2)<0 by linarith)
    have h₂ := tendsto_shiftedNat_rpow_mul (show γ/16+(γ/16+3*(γ/256)-1)<0 by linarith)
    simpa only [b,mul_add,mul_left_comm,mul_zero,add_zero] using
      ((tendsto_const_nhds (x:=1+Q)).mul h₁).add ((tendsto_const_nhds (x:=C)).mul h₂)
  apply squeeze_zero (fun N=>mul_nonneg (by positivity)
    (P.highDysonScale_nonneg (by positivity) (by positivity) (by positivity))) _ ht
  intro N
  exact mul_le_mul_of_nonneg_left (P.highDysonScale_le_powers
    (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) hT (by positivity) (by positivity) (by linarith)) (by positivity)

end PolynomialWigner
