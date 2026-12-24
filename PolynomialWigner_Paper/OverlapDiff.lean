import PolynomialWigner_Paper.SpectralCorrections
import PolynomialWigner.OverlapCoefficientEnergy

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000


variable {b : BoundaryData d} {V : Lifted d N} {J : ℝ}

def targetQ (b : BoundaryData d) := (b.sigma:ℂ)⁻¹ • b.P
def targetTrace (P : Pencil k d) (b : BoundaryData d) := mode P b / (b.sigma:ℂ)^2
def diagPrice (P : Pencil k d) (b : BoundaryData d) (J : ℝ) :=
  dimC d * varianceCost P * (J + ‖targetQ b‖)

theorem targetIdentity (P : Pencil k d) (b : BoundaryData d) :
    targetTrace P b = trace (varianceMap P.K (targetQ b)*targetQ b) := by
  unfold targetQ targetTrace mode
  rw [map_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  change trace (P.variance b.P*b.P) / _ = _ * (_ * trace (P.variance b.P*b.P))
  rw [div_eq_mul_inv,←inv_pow]
  ring

theorem diagDiff (P : Pencil k d) (b : BoundaryData d) (t : Bool)
    (hg : GlobalBounds V J) (i : Fin N) :
    ‖overlapTrace P V t i i - targetTrace P b‖ ≤ diagPrice P b J * ‖dev b V i i‖ := by
  let A := physicalOverlap V i i
  let B := targetQ b
  have he : dev b V i i = A-B := by
    simp only [dev,A,B,targetQ,← (densityReal b).1,if_true,one_div]
  have hs : varianceMap P.K A*A-varianceMap P.K B*B =
      varianceMap P.K (A-B)*A+varianceMap P.K B*(A-B) := by
    rw [map_sub,Matrix.sub_mul,Matrix.mul_sub]; abel
  rw [he,overlapTrace,ite_self,targetIdentity,←trace_sub,hs]
  apply (normTraceOp _).trans
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    (prodNorm (varianceBound P (A-B)) (hg.2.2 i))
    (prodNorm (varianceBound P B) (le_refl ‖A-B‖)))) dimC_pos.le).trans_eq
  unfold diagPrice B
  ring

theorem overlapEnergy (P : Pencil k d) (V : Lifted d N) (t : Bool) (i j : Fin N) :
    ‖overlapTrace P V t i j‖ ≤ varianceCost P * overlapHSSq (physicalOverlap V i j) := by
  have h := overlap_contraction_coefficients_energy_bound P.K V (fun r => ‖P.K r‖)
    (fun _ => norm_nonneg _) (fun _ => l2ActionBound_opNorm _) i j
  cases t
  · exact h.2
  exact h.1

def discrepancy (P : Pencil k d) (b : BoundaryData d) (V : Lifted d N) (t : Bool) (i j : Fin N) :=
  overlapTrace P V t i j - if i=j then targetTrace P b else 0

def globalMass (V : Lifted d N) (i j : Fin N) :=
  overlapHSSq (physicalOverlap V i j) + if i=j then (1:ℝ) else 0

theorem hsPos (A : InternalMatrix d) : 0 ≤ overlapHSSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem massPos (V : Lifted d N) (i j : Fin N) : 0 ≤ globalMass V i j :=
  add_nonneg (hsPos _) (by split <;> norm_num)

theorem globalDiff (P : Pencil k d) (b : BoundaryData d) (V : Lifted d N) (t : Bool) (i j : Fin N) :
    ‖discrepancy P b V t i j‖ ≤ (varianceCost P + ‖targetTrace P b‖)*globalMass V i j := by
  have hn := varCostPos P
  have he := hsPos (physicalOverlap V i j)
  apply (norm_sub_le _ _).trans
  rw [globalMass,mul_add]
  exact add_le_add ((overlapEnergy _ _ _ _ _).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (norm_nonneg _)) he)) (by split <;> simp [hn])

#print axioms diagDiff
end PolynomialWigner.Paper45
