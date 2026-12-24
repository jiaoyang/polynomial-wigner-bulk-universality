import PolynomialWigner_Paper.MassBounds

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {b : BoundaryData d} {V : Lifted d N} {J M ξ : ℝ}
  {x : Fin N → ℝ} {f g : Fin N → ℂ}

def formPrice (P : Pencil k d) (b : BoundaryData d) (J M : ℝ) :=
  M^2*varianceCost P + M^2*diagPrice P b J +
  M*(varianceCost P + ‖targetTrace P b‖)*2*(J+1)*M

def corrRate (N : ℕ) (ξ Y : ℝ) :=
  (N:ℝ)^(ξ/2)*Real.sqrt Y + Y + (N:ℝ)^(-(2:ℝ)/5+ξ)

theorem asSum (P : Pencil k d) (b : BoundaryData d) (V : Lifted d N) (t : Bool)
    (f g : Fin N → ℂ) :
    spectralForm P V t f g - targetTrace P b*(∑ i, f i*g i) =
      ∑ i, ∑ j, (f i*g j)*discrepancy P b V t i j := by
  simp only [discrepancy,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,← Finset.sum_mul,mul_comm (targetTrace P b)]
  rfl

theorem combinePrices {A B D u v w : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    A*u+B*v+D*w ≤ (A+B+D)*(v+u+w) := by
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hv).trans (le_add_of_nonneg_right hw)) ha)
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hu).trans (le_add_of_nonneg_right hw)) hb))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg hv hu)) hd)

theorem formEstimate (P : Pencil k d) (b : BoundaryData d) (t : Bool)
    (hf : PoleBounds x E ξ M f) (hg : PoleBounds x E ξ M g)
    (hv : GlobalBounds V J) (hj : 0 < J) (hm : 0 < M) (hn : 0 < N)
    (hs : ∑ i, ‖f i‖^2 ≤ M^2 * (N:ℝ)^ξ) :
    ‖spectralForm P V t f g - targetTrace P b*(∑ i, f i*g i)‖ ≤
      formPrice P b J M * corrRate N ξ (win x E b V) := by
  rw [asSum]
  have ht := varCostPos P
  have hd : 0 ≤ diagPrice P b J := by
    have := dimC_pos (d:=d)
    unfold diagPrice
    positivity
  have hfar : 0 ≤ farPrice (N:=N) P b M := by unfold farPrice farScale; positivity
  have hy := winNonneg x E b V
  apply (norm_sum_le _ _).trans
  apply le_trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => weightedDiff P b t hf hg hv hj hm i j))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,sumWinMass]
  apply (add_le_add (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (sumLinearMass x E b V hm hs) (by positivity)))
    (mul_le_mul_of_nonneg_left (sumFarMass hf hg hv hj) hfar)).trans
  unfold formPrice corrRate
  rw [Real.rpow_add (by positivity : 0 < (N:ℝ)) (-(2:ℝ)/5) ξ]
  apply le_trans _ (combinePrices (by positivity) (by positivity) (by positivity) hy
    (by positivity) (by positivity))
  unfold farPrice farScale
  exact le_of_eq (by ring)

#print axioms formEstimate
end PolynomialWigner.Paper45
