import PolynomialWigner_Paper.NearProfile

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {M ξ J : ℝ}

theorem diagSplit (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (V : Lifted d N)
    (z w : ℂ) (hg : GlobalBounds V J) :
    ‖∑ i, (((x i:ℂ)-z)⁻¹-((x i:ℂ)-w)⁻¹) • dev b V i i‖ ≤
      (∑ i, ‖((x i:ℂ)-z)⁻¹‖ * devSize x E b V i) +
      (∑ i, ‖((x i:ℂ)-w)⁻¹‖ * devSize x E b V i) +
      (J+‖b.P‖/b.sigma) * ∑ i, if etaStar N < |x i-E| then
        ‖((x i:ℂ)-z)⁻¹-((x i:ℂ)-w)⁻¹‖ else 0 := by
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,devSize]
  rcases le_or_gt |x i-E| (etaStar N) with h|h
  · rw [if_pos h,if_neg (not_lt.mpr h),mul_zero,add_zero,← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
  rw [if_neg (not_le.mpr h),if_pos h,mul_zero,mul_zero,add_zero,zero_add,mul_comm]
  exact mul_le_mul_of_nonneg_right (devGlobal b V hg i) (norm_nonneg _)

theorem farProfile {x : Fin N → ℝ} (hn : 0 < N)
    (hc : 0 < C) (cnt : Counts x E (etaStar N) C)
    (hsmall : refHeight N ≤ etaStar N/2) (hz : ‖z-(E:ℂ)‖ ≤ refHeight N) :
    (∑ i, if etaStar N < |x i-E| then
      ‖((x i:ℂ)-z)⁻¹-((x i:ℂ)-refPoint E N)⁻¹‖ else 0) ≤
      32*C*N*tenth N := by
  have he := (refNear E hn).1
  have h := sum_reciprocal_difference_tail_le x E (etaStar N) (C*N) z (refPoint E N)
    (starPos hn) (by positivity) (hz.trans hsmall) (he.le.trans hsmall)
    (fun t ht => by rw [← radiusCount_abs_sub]; exact cnt t ht)
  have hd := (norm_sub_le_norm_sub_add_norm_sub z (E:ℂ) (refPoint E N))
  rw [norm_sub_rev (E:ℂ) (refPoint E N),he] at hd
  have hd' : ‖z-refPoint E N‖ ≤ 2*refHeight N := by linarith
  apply h.trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (by positivity))
    (starPos hn).le).trans_eq
  have := starPos hn
  rw [refRatio hn]
  field_simp
  ring

def xi (b : BoundaryData d) (G : InternalMatrix d) (s : ℂ) := G - b.U - s • b.P

def refDeviation (b : BoundaryData d) (G : InternalMatrix d) :=
  xi b G ((G 0 0 - b.U 0 0)/(b.sigma:ℂ))

theorem centeredReference (b : BoundaryData d) (G : InternalMatrix d) :
    ‖refDeviation b G‖ ≤ (1+‖b.P‖/b.sigma)*‖G-b.plus‖ := by
  have hs := sigmaPos b
  have he : refDeviation b G =
      (G-b.plus) - ((G-b.plus) 0 0 / (b.sigma:ℂ)) • b.P := by
    have hp : (G-b.plus) 0 0 / (b.sigma:ℂ) =
        (G 0 0-b.U 0 0)/(b.sigma:ℂ) - Complex.I := by
      rw [BoundaryData.plus,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        ← (densityReal b).1,← sub_sub,sub_div,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
    rw [hp,refDeviation,xi,BoundaryData.plus,sub_smul]
    abel
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,add_mul,one_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (entry_op (G-b.plus) 0 0) hs.le) (norm_nonneg _)).trans_eq (by unfold op; ring))

#print axioms centeredReference
end PolynomialWigner.Paper45
