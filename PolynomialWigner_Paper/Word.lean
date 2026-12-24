import PolynomialWigner_Paper.Point
import PolynomialWigner_Paper.Global

noncomputable section
open Matrix
namespace PolynomialWigner.Paper45
variable {d N : ℕ}
set_option maxHeartbeats 950000

section
attribute [local instance] Matrix.normedAddCommGroup
theorem maxEntry_le_of_bound (T : InternalMatrix d) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i j, ‖T i j‖ ≤ b) : maxEntry T ≤ b :=
  (pi_norm_le_iff_of_nonneg hb).mpr fun i => (pi_norm_le_iff_of_nonneg hb).mpr (h i)
end

open scoped Matrix.L2OpNorm
variable {G H : Full d N} {η θ C : ℝ}

def dimC (d : ℕ) : ℝ := Fintype.card (Fin (d+1))

theorem dimC_pos : 0 < dimC d := by simp [dimC]; positivity

theorem Point.rows (g : Point G η C) (i : Fin N) :
    (∑ j, entryEnergy (physicalBlocks G i j)) ≤ dimC d * C / η := by
  rw [physicalBlocks_row_energy]
  simpa only [dimC,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_assoc] using
    Finset.sum_le_sum (s:=Finset.univ) (fun a _ => g.row (a,i))

theorem Point.cols (g : Point G η C) (i : Fin N) :
    (∑ j, entryEnergy (physicalBlocks G j i)) ≤ dimC d * C / η := by
  rw [physicalBlocks_column_energy]
  simpa only [dimC,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_assoc] using
    Finset.sum_le_sum (s:=Finset.univ) (fun a _ => g.col (a,i))

theorem Point.total (g : Point G η C) :
    entryEnergy G ≤ dimC d * C * N / η := by
  rw [← physicalBlocks_entryEnergy]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => g.rows i).trans_eq
  simp [mul_div_assoc]; ring

theorem Point.hs (g : Point G η C) :
    rectangularHS G ≤ Real.sqrt (dimC d*C) * Real.sqrt ((N:ℝ)/η) := by
  unfold rectangularHS
  apply (Real.sqrt_le_sqrt g.total).trans_eq
  rw [mul_div_assoc, ← Real.sqrt_mul (mul_nonneg dimC_pos.le (zero_le_one.trans g.const))]

theorem liftNorm (B : InternalMatrix d) :
    ‖fullPhysicalLift (n:=Fin N) B‖ ≤ ‖B‖ :=
  l2OpNorm_le_of_action _ _ (norm_nonneg _) (l2ActionBound_fullPhysicalLift B _ (l2ActionBound_opNorm _))

theorem meanBound (T : Full d N) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, ‖physicalBlocks T i j‖ ≤ b) :
    ‖physicalBlockMean (N:ℂ)⁻¹ (physicalBlocks T)‖ ≤ b := by
  rw [physicalBlockMean,norm_smul,norm_inv,Complex.norm_natCast,trace]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i i)
    (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases hn : N = 0
  · simpa [hn]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn)]

theorem Point.sandwich (g : Point G η C) (h : Point H θ C) (T : Full d N) (i j : Fin N) :
    ‖physicalBlocks (G*T*H) i j‖ ≤ blockConstant d * C / Real.sqrt (η*θ) * ‖T‖ := by
  have hc := zero_le_one.trans g.const
  have e := g.pos
  have t := h.pos
  have ht : L2ActionBound Tᴴ ‖T‖ := (l2ActionBound_opNorm T).conjTranspose (norm_nonneg _)
  have hr := norm_sandwich_entry_le G T H ‖T‖ (Real.sqrt (C/η)) (Real.sqrt (C/θ))
    (norm_nonneg _) (by positivity) (by positivity) ht
    (fun a => by rw [Real.sq_sqrt (by positivity)]; exact g.row a)
    (fun a => by rw [Real.sq_sqrt (by positivity)]; exact h.col a)
  apply (opNorm_le _).trans
  apply (mul_le_mul_of_nonneg_left
    (maxEntry_le_of_bound _ _ (by positivity) (fun a b => hr (a,i) (b,j)))
    blockConstant_nonneg).trans_eq
  rw [Real.sqrt_div hc,Real.sqrt_div hc,Real.sqrt_mul e.le]
  calc
    _ = blockConstant d * (Real.sqrt C)^2 / (Real.sqrt η * Real.sqrt θ) * ‖T‖ := by ring
    _ = _ := by rw [Real.sq_sqrt hc]

theorem Point.pairHS (g : Point G η C) (h : Point H θ C) (B : InternalMatrix d) :
    rectangularHS (G * fullPhysicalLift B * H) ≤
      C / η * ‖B‖ * (Real.sqrt (dimC d*C) * Real.sqrt ((N:ℝ)/θ)) := by
  have e := g.pos
  have hc := zero_le_one.trans g.const
  have hL := ((l2ActionBound_opNorm G).mono (norm_nonneg _) g.operator).mul
    (l2ActionBound_fullPhysicalLift (n:=Fin N) B _ (l2ActionBound_opNorm _))
  exact (rectangularHS_mul_le _ _ (by positivity) hL).trans
    (mul_le_mul_of_nonneg_left h.hs (by positivity))

end PolynomialWigner.Paper45
