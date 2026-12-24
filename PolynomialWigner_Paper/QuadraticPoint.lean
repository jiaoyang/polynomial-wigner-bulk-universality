import PolynomialWigner_Paper.Profile
import PolynomialWigner_Paper.Quadratic

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {b : BoundaryData d} {A B M y : ℝ}

def quad (P : Pencil k d) (z : ℂ) (G : InternalMatrix d) :=
  defect (P.constant z) (varianceMap P.K) G

def mode (P : Pencil k d) (b : BoundaryData d) := trace (P.variance b.P*b.P)

theorem boundaryQuadratic (hr : PaperRegular D E b) (s : ℂ) :
    quad P E (b.U+s • b.P) = (s^2+1) • (P.variance b.P*b.P) := by
  have hp := dyson_boundary_identity_of_tendsto D E hr.1.2.2
  have hm := boundary_minus_dyson P E b hp
  exact matrix_quadratic _ _ _ (varianceMap P.K) hp
    (by simpa only [BoundaryData.minus,neg_smul,sub_eq_add_neg] using hm) s

theorem quadSub (P : Pencil k d) (E : ℝ) (z : ℂ) (G H : InternalMatrix d) :
    quad P z G - quad P E H = ((z-(E:ℂ)) • distinguished d)*G -
      P.constant E*(G-H) + P.variance (G-H)*G + P.variance H*(G-H) := by
  have he : P.constant z = P.constant E - (z-(E:ℂ)) • distinguished d := by
    rw [Pencil.constant,Pencil.constant,sub_smul]; abel
  have hs : P.variance (G-H) = P.variance G - P.variance H := map_sub (varianceMap P.K) _ _
  rw [quad,defect,he,quad,defect,hs,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
  change 1 - _ + P.variance G*G - (1-_ + P.variance H*H) = _
  abel

def lipCost (P : Pencil k d) (E A B M : ℝ) :=
  dimC d * (A + (‖P.constant E‖ + varianceCost P*(A+B))*M)

theorem quadEstimate {G H : InternalMatrix d} {x : ℝ}
    (hx : 1 ≤ x) (hy : 0 ≤ y)
    (hg : ‖G‖ ≤ A*x) (hh : ‖H‖ ≤ B*x)
    (hd : ‖G-H‖ ≤ M*x*y) (hz : ‖z-(E:ℂ)‖ ≤ y) :
    ‖trace (quad P z G) - trace (quad P E H)‖ ≤ lipCost P E A B M * x^2*y := by
  have hv := varCostPos P
  have h1 := prodNorm ((varianceBound P _).trans (mul_le_mul_of_nonneg_left hd hv)) hg
  have h2 := prodNorm ((varianceBound P _).trans (mul_le_mul_of_nonneg_left hh hv)) hd
  have h3 : ‖(z-(E:ℂ)) • distinguished d‖ ≤ y := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (distinguishedBound _)).trans hz
  have ht := prodNorm h3 hg
  have hk := prodNorm (le_refl ‖P.constant E‖) hd
  have hd' := dimC_pos (d:=d)
  rw [← trace_sub,quadSub]
  apply (normTraceOp _).trans
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add ht hk)) h1)) h2)) hd'.le).trans
  have hn := mul_nonneg hd'.le (add_nonneg
    (mul_nonneg hy ((norm_nonneg _).trans hg))
    (mul_nonneg (norm_nonneg (P.constant E)) ((norm_nonneg _).trans hd)))
  unfold lipCost
  linarith only [le_mul_of_one_le_right hn hx]

#print axioms quadEstimate
end PolynomialWigner.Paper45
