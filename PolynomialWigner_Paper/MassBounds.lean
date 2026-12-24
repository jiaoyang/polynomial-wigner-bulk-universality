import PolynomialWigner_Paper.WeightedDiff

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {b : BoundaryData d} {V : Lifted d N} {J M ξ : ℝ}
  {x : Fin N → ℝ} {f g : Fin N → ℂ}

theorem sumWinMass (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (V : Lifted d N) :
    ∑ i, ∑ j, winMass x E b V i j = win x E b V := by
  rw [Finset.sum_comm,win,windowError,Fintype.sum_prod_type]
  rfl

theorem sumLinearMass (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (V : Lifted d N)
    (hm : 0 < M) (hs : ∑ i, ‖f i‖^2 ≤ M^2 * (N:ℝ)^ξ) :
    ∑ i, ∑ j, linearMass x E b V f i j ≤ M*(N:ℝ)^(ξ/2)*Real.sqrt (win x E b V) := by
  simp only [linearMass,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  apply diagPair _ _ _ _ (fun i => ‖f i‖) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ (N:ℝ)),Nat.cast_ofNat,
    div_mul_cancel₀ ξ (by norm_num : (2:ℝ) ≠ 0)]
  exact hs

theorem sumRows (V : Lifted d N) (hv : GlobalBounds V J) (i : Fin N) :
    ∑ j, globalMass V i j ≤ J+1 := by
  simp only [globalMass,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  exact add_le_add_right (hv.1 i) _

theorem sumCols (V : Lifted d N) (hv : GlobalBounds V J) (j : Fin N) :
    ∑ i, globalMass V i j ≤ J+1 := by
  simp only [globalMass,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact add_le_add_right (hv.2.1 j) _

theorem sumFarMass (hf : PoleBounds x E ξ M f) (hg : PoleBounds x E ξ M g)
    (hv : GlobalBounds V J) (hj : 0 < J) :
    (∑ i, ∑ j, farMass V f g i j) ≤ 2*(J+1)*M*(N:ℝ)^ξ := by
  simp only [farMass,add_mul,Finset.sum_add_distrib]
  have h1 : ∑ i, ∑ j, ‖f i‖*globalMass V i j ≤ M*(N:ℝ)^ξ*(J+1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hf.total (by positivity : 0 ≤ J+1))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sumRows V hv i) (norm_nonneg _)
  have h2 : ∑ i, ∑ j, ‖g j‖*globalMass V i j ≤ M*(N:ℝ)^ξ*(J+1) := by
    rw [Finset.sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right hg.total (by positivity : 0 ≤ J+1))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sumCols V hv j) (norm_nonneg _)
  exact (add_le_add h1 h2).trans_eq (by ring)

#print axioms sumFarMass
end PolynomialWigner.Paper45
