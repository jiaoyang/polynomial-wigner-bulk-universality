import PolynomialWigner_Paper.MicroCount

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {ξ t M : ℝ}

theorem firstPower {u : ℝ} (hu : 0 < u) (hx : 0 < ξ) :
    1/u ≤ 1 + 1/u^(1+ξ) := by
  rcases le_total u 1 with h|h
  · apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    apply one_div_le_one_div_of_le (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_ge hu h (le_add_of_nonneg_right hx.le)).trans_eq
      (Real.rpow_one _)
  exact (div_le_self zero_le_one h).trans (le_add_of_nonneg_right (by positivity))

theorem denominator (y : ℝ) (hz : z.im ≠ 0) :
    0 < ‖(y:ℂ)-z‖ ∧ 1/‖(y:ℂ)-z‖ ≤ 1/|z.im| := by
  have hh : |z.im| ≤ ‖(y:ℂ)-z‖ := by simpa using Complex.abs_im_le_norm ((y:ℂ)-z)
  exact ⟨(abs_pos.mpr hz).trans_le hh,one_div_le_one_div_of_le (abs_pos.mpr hz) hh⟩

theorem splitFirst (y : ℝ) (ht : 0 < t) (hx : 0 < ξ)
    (hz : z.im ≠ 0) (hd : ‖z-(E:ℂ)‖ ≤ t/2) :
    1/‖(y:ℂ)-z‖ ≤ (if |y-E| ≤ t then (1:ℝ) else 0)*(1/|z.im|) +
      2*(1+(if t < |y-E| then 1/|y-E|^(1+ξ) else 0)) := by
  rcases le_or_gt |y-E| t with h|h
  · rw [if_pos h,one_mul,if_neg (not_lt.mpr h)]
    exact (denominator y hz).2.trans (le_add_of_nonneg_right (by positivity))
  rw [if_neg (not_le.mpr h),zero_mul,zero_add,if_pos h]
  have hh := half_distance_le_spectral_denominator y E z (hd.trans (by linarith))
  have hp := ht.trans h
  apply (one_div_le_one_div_of_le (by positivity) hh).trans
  rw [div_div_eq_mul_div,mul_comm (1:ℝ) 2,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (firstPower hp hx) (by norm_num)

def sumCost (C M ξ : ℝ) := C*M + 2*(1+ realPowerTailConstant (1+ξ)*C)

theorem Counts.first {x : Fin N → ℝ} (hn : 0 < N) (hx : 0 < ξ) (hc : 0 ≤ C)
    (h : Counts x E ((N:ℝ)^(ξ-1)) C)
    (hz : z.im ≠ 0) (hm : 1/|z.im| ≤ M*N)
    (hd : ‖z-(E:ℂ)‖ ≤ (N:ℝ)^(ξ-1)/2) :
    (∑ i, 1/‖(x i:ℂ)-z‖) ≤ sumCost C M ξ * (N:ℝ)^(1+ξ) := by
  let t := (N:ℝ)^(ξ-1)
  have hN : 0 < (N:ℝ) := by positivity
  have ht : 0 < t := by unfold t; positivity
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => splitFirst (x i) ht hx hz hd
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have h1 := mul_le_mul (h t le_rfl) hm (by positivity) (by positivity)
  have h2 := h.tail hc ht le_rfl (show 1 < 1+ξ by linarith)
  have hp : t^(1-(1+ξ)) ≤ (N:ℝ)^ξ := by
    unfold t
    rw [← Real.rpow_mul hN.le]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by nlinarith [sq_nonneg ξ])
  have hp' := realPowerTailConstant_pos (show 1 < 1+ξ by linarith)
  have h3 := h2.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  have h4 := le_mul_of_one_le_right hN.le (Real.one_le_rpow hn' hx.le)
  apply hh.trans
  apply le_trans (add_le_add h1 (mul_le_mul_of_nonneg_left (add_le_add h4 h3) (by norm_num)))
  unfold t sumCost
  rw [Real.rpow_sub hN,Real.rpow_add hN,Real.rpow_one]
  rw [mul_assoc C, mul_div_cancel₀ _ hN.ne']
  exact le_of_eq (by ring)

#print axioms Counts.first
end PolynomialWigner.Paper45
