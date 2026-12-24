import PolynomialWigner.OrdinaryBootstrapNumerics
import PolynomialWigner.OrdinaryBootstrapPowerBudget

/-! All numerical hypotheses of the actual rectangular bootstrap follow from
the proved source rates and one explicit small positive choice of radii. -/
noncomputable section
open Filter
open scoped Topology
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ} {P : Pencil k d} {D : DysonData P} {E : ℝ}

theorem exists_ordinaryBootstrapBudget (R : RegularRectangleControl D E)
    {γ : ℝ} (hγ : 0<γ) (hγone : γ≤1) :
    ∃rmean c : ℝ,0<rmean ∧ 0<c ∧ c≤1 ∧
      ∀ᶠ N : ℕ in atTop,OrdinaryBootstrapNumerics R γ rmean c N := by
  let U := R.bound*(d+1:ℝ)^2*R.bound*‖P.varianceCLM‖
  let V := (d+1:ℝ)^2*R.bound*‖P.varianceCLM‖
  let J := (d+1:ℝ)^2*R.inverseConstant
  have hm := R.bound_pos.le
  have hU : 0≤U := by dsimp [U]; positivity
  have hV : 0≤V := by dsimp [V]; positivity
  have hJ : 0≤J := by dsimp [J]; exact mul_nonneg (sq_nonneg _) R.inverseConstant_pos.le
  obtain ⟨c₀,hc₀,hc₀small⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ)<1/4) (U+V+J)
  let c := min c₀ 1
  have hc : 0<c := lt_min hc₀ zero_lt_one
  have hc1 : c≤1 := min_le_right _ _
  have hsmall : (U+V+J)*c≤1/4 :=
    (mul_le_mul_of_nonneg_left (min_le_left c₀ 1) (by positivity)).trans hc₀small.le
  have hUc : U*c≤1/4 := by nlinarith [mul_nonneg hV hc.le,mul_nonneg hJ hc.le]
  have hVc : V*c≤1/4 := by nlinarith [mul_nonneg hU hc.le,mul_nonneg hJ hc.le]
  have hJc : J*c≤1/4 := by nlinarith [mul_nonneg hU hc.le,mul_nonneg hV hc.le]
  have hquarter : (0:ℝ)<1/4 := by norm_num
  have hhight : Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^(-(-(γ/16)))*P.highDysonScale
      ((N+1:ℕ):ℝ) (R.pencilConstant*((N+1:ℕ):ℝ)^(γ/16)) (((N+1:ℕ):ℝ)^(γ/256))) atTop (𝓝 0) := by
    simpa only [neg_neg] using P.tendsto_highDysonScale_scaled hγ hγone R.pencilConstant_pos.le
  have hdiag := eventually_le_shiftedNat_rpow_of_scaled_tendsto (-(γ/16)) hhight
    ((d+1:ℝ)^2*R.bound) hquarter
  have hinit := P.eventually_highErrorScale_le hγ hγone R.pencilConstant_pos.le R.bound R.bound 1 hc
  have hbranch := P.eventually_branchErrorScale_le hγ hγone hm R.inverseConstant_pos.le
    R.bound c 1 (show 0<c/2 by positivity)
  have hmesh := eventually_rectangleMeshError_le hγ hγone R.lipschitz_pos.le
    (2*R.width+1) (show 0<c/2 by positivity)
  refine ⟨c,c,hc,hc,hc1,?_⟩
  filter_upwards [hdiag,hinit,hbranch,hmesh] with N hdiagN hinitN hbranchN hmeshN
  have hn : (1:ℝ)≤(N+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hnp : (0:ℝ)<(N+1:ℕ) := zero_lt_one.trans_le hn
  have hheight : 1≤ordinaryHeight γ N := Real.one_le_rpow hn (by positivity)
  have hlow : 0<ordinaryLowerHeight γ N := Real.rpow_pos_of_pos hnp _
  have hradpow : ((N+1:ℕ):ℝ)^(-(γ/16))≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have hrad : 0≤ordinaryRadius γ c N := by unfold ordinaryRadius; positivity
  have hradc : ordinaryRadius γ c N≤c := by
    exact (mul_le_mul_of_nonneg_left hradpow hc.le).trans_eq (mul_one c)
  have hinverse : (d+1:ℝ)^2*ordinaryRadius γ c N*(R.inverseConstant*ordinaryHeight γ N)=J*c := by
    unfold ordinaryRadius ordinaryHeight
    rw [Real.rpow_neg hnp.le]
    dsimp [J]
    field_simp
    ring
  have hmeshWidth : 2*R.width/(ordinaryMesh N:ℝ)+
      (ordinaryHeight γ N-ordinaryLowerHeight γ N)/(ordinaryMesh N:ℝ)≤
      (2*R.width+1)*ordinaryHeight γ N/((N+1:ℕ):ℝ)^6 := by
    simp only [ordinaryMesh,Nat.cast_pow,←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hwidth := mul_le_mul_of_nonneg_left hheight (mul_nonneg (by norm_num : (0:ℝ)≤2) R.width_pos.le)
    linarith
  have hLip : 0≤rectangleLipschitzScale ((N+1:ℕ):ℝ)
      (ordinaryLowerHeight γ N) (ordinaryCoefficient γ N) R.lipschitz := by
    unfold rectangleLipschitzScale
    exact add_nonneg (mul_nonneg hnp.le (sq_nonneg _)) R.lipschitz_pos.le
  have hmeshFull : rectangleLipschitzScale ((N+1:ℕ):ℝ)
      (ordinaryLowerHeight γ N) (ordinaryCoefficient γ N) R.lipschitz*
      (2*R.width/(ordinaryMesh N:ℝ)+(ordinaryHeight γ N-ordinaryLowerHeight γ N)/(ordinaryMesh N:ℝ))≤
      (c/2)*((N+1:ℕ):ℝ)^(-(γ/16)) := by
    apply (mul_le_mul_of_nonneg_left hmeshWidth hLip).trans
    convert hmeshN using 1 <;> dsimp [ordinaryLowerHeight,ordinaryCoefficient,ordinaryHeight] <;> ring
  refine {
    lower_pos := hlow
    height_one := hheight
    lower_le_height := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    coefficient_nonneg := Real.rpow_nonneg hnp.le _
    coefficient_le_height := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    radius_nonneg := hrad
    radius_le_one := hradc.trans hc1
    mean_small := hUc.trans (by norm_num)
    diagonal_small := ?_
    initial_small := ?_
    inverse_small := ?_
    branch_small := ?_
    total_small := ?_
  }
  · have he := hdiagN.trans (mul_le_mul_of_nonneg_left hradpow (by norm_num : (0:ℝ)≤1/4))
    dsimp [V] at hVc
    change (d+1:ℝ)^2*R.bound*(‖P.varianceCLM‖*c+_ )≤1/2
    dsimp [ordinaryHeight,ordinaryCoefficient]
    nlinarith
  · simpa only [one_mul,ordinaryHeight,ordinaryCoefficient,ordinaryRadius] using hinitN
  · rw [hinverse]
    exact hJc.trans (by norm_num)
  · exact (mul_le_mul_of_nonneg_left hradc hU).trans (hUc.trans (by norm_num))
  · have hb : P.branchErrorScale ((N+1:ℕ):ℝ) (ordinaryLowerHeight γ N) R.bound R.bound
        (ordinaryRadius γ c N) (R.inverseConstant*ordinaryHeight γ N) (ordinaryCoefficient γ N)≤
        (c/2)*((N+1:ℕ):ℝ)^(-(γ/16)) := by
      simpa only [one_mul,ordinaryLowerHeight,ordinaryHeight,ordinaryCoefficient,ordinaryRadius] using hbranchN
    exact (add_le_add hb hmeshFull).trans_eq (by unfold ordinaryRadius; ring)

end PolynomialWigner
