import PolynomialWigner.CoefficientCutScales
import PolynomialWigner.ActualMomentJets

/-!
# The first cut of the actual two-resolvent trace

Cyclic trace identities turn the genuine first mixed derivative into a
single supported direction paired with two three-resolvent blocks. This
retains the initial inverse square-root dimension improvement in (3.44).
-/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- The first trace derivative has exactly two cyclic three-resolvent cuts. -/
theorem trace_two_resolvent_derivative_cut {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] (Gs Gt A B U : Matrix n n R) :
    Matrix.trace (B*(Gs*U*(Gs*A*Gt)+(Gs*A*Gt)*U*Gt)) =
      Matrix.trace (U*((Gs*A*Gt)*B*Gs+Gt*B*(Gs*A*Gt))) := by
  simp only [mul_add,Matrix.trace_add]
  congr 1
  · calc
      _ = Matrix.trace ((B*Gs)*U*(Gs*A*Gt)) := by simp only [mul_assoc]
      _ = Matrix.trace (U*((Gs*A*Gt)*(B*Gs))) := by
        rw [Matrix.trace_mul_cycle,Matrix.trace_mul_comm]
      _ = _ := by simp only [mul_assoc]
  · calc
      _ = Matrix.trace ((B*(Gs*A*Gt))*U*Gt) := by simp only [mul_assoc]
      _ = Matrix.trace (U*(Gt*(B*(Gs*A*Gt)))) := by
        rw [Matrix.trace_mul_cycle,Matrix.trace_mul_comm]
      _ = _ := by simp only [mul_assoc]

/-- Iterated physical and internal traces equal the ordinary full trace. -/
theorem trace_trace_physicalBlocks {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix (m × n) (m × n) ℂ) :
    Matrix.trace (Matrix.trace (physicalBlocks A)) = Matrix.trace A := by
  simpa only [physicalBlockMean,one_smul,one_mul] using trace_physicalBlockMean (1 : ℂ) A

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Internal trace, viewed as a continuous linear functional on fixed-size blocks. -/
def internalTraceFunctional (d : ℕ) : InternalMatrix d →L[ℂ] ℂ :=
  (Matrix.traceLinearMap (Fin (d+1)) ℂ ℂ).toContinuousLinearMap

@[simp] theorem internalTraceFunctional_apply (d : ℕ) (A : InternalMatrix d) :
    internalTraceFunctional d A = Matrix.trace A := rfl

namespace TwoResolventTraceData
variable {k d N : ℕ} (T : TwoResolventTraceData d) (P : Pencil k d)

/-- The sum of the two cyclic three-resolvent blocks created by the first cut. -/
def firstTraceCut (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) (InternalMatrix d) :=
  P.physicalTwoResolvent T.zs T.zt X T.Ba * physicalLift T.Bb * P.physicalResolvent T.zs X +
    P.physicalResolvent T.zt X * physicalLift T.Bb * P.physicalTwoResolvent T.zs T.zt X T.Ba

/-- The actual smooth jet has the cyclic cut representation at every
entry replacement, including diagonal entries. -/
theorem jet_first_trace_cut (p : NCPolynomial k) (hP : P.Realizes p)
    (a : EntryIndex k N) (y : OtherEntry a → ℂ) (x : ℂ) (b : Bool) :
    (T.jet P p hP a y).value (if b then (0,1) else (1,0)) x.re x.im =
      (N : ℂ)⁻¹ * internalTraceFunctional d (Matrix.trace (physicalEntryDirection P.K a b *
        T.firstTraceCut P (hermitianMatricesFromEntries (replaceEntry a x y)))) := by
  rw [jet,P.hermitianTwoResolventJet_first,projectedPhysicalTrace_eq_full_trace,
    trace_two_resolvent_derivative_cut,← trace_trace_physicalBlocks]
  have hv : physicalBlocks (P.entryLinearPart
      (if b then hermitianImaginaryDirection a else hermitianRealDirection a)) =
        physicalEntryDirection P.K a b := by
    cases b
    · exact P.physicalBlocks_hermitianRealDirection a
    · exact P.physicalBlocks_hermitianImaginaryDirection a
  simp only [map_mul,map_add,AlgEquiv.apply_symm_apply,hv,internalTraceFunctional_apply,
    firstTraceCut,Pencil.physicalResolvent,Pencil.physicalTwoResolvent]

/-- The matching first derivative, indexed by strictly upper physical pairs. -/
def offDiagonalTraceFirst (p : NCPolynomial k) (hP : P.Realizes p)
    (r : Fin k) (b : Bool) (z : EntryIndex k N → ℂ) (i j : Fin N) : ℂ :=
  if hij : i < j then
    let a : EntryIndex k N := (r,⟨(i,j),hij.le⟩)
    (T.jet P p hP a (fun v => z v)).value (if b then (0,1) else (1,0)) (z a).re (z a).im
  else 0

/-- The first trace cut forces off-diagonal endpoints of the long block. -/
theorem offDiagonalTraceFirst_bound (p : NCPolynomial k) (hP : P.Realizes p)
    (r : Fin k) (b : Bool) (z : EntryIndex k N → ℂ) (i j : Fin N) :
    let V := T.firstTraceCut P (hermitianMatricesFromEntries z)
    ‖T.offDiagonalTraceFirst P p hP r b z i j‖ ≤
      ((N : ℝ)⁻¹*(‖internalTraceFunctional d‖*‖P.K r‖))*(‖V i j‖+‖V j i‖) := by
  dsimp only
  by_cases hij : i < j
  · let a : EntryIndex k N := (r,⟨(i,j),hij.le⟩)
    have he : replaceEntry a (z a) (fun v : OtherEntry a => z v) = z :=
      replaceEntry_original (fun j z => z j) a z
    simp only [offDiagonalTraceFirst,dif_pos hij]
    rw [T.jet_first_trace_cut]
    change ‖(N : ℂ)⁻¹ * internalTraceFunctional d (Matrix.trace (physicalEntryDirection P.K a b *
      T.firstTraceCut P (hermitianMatricesFromEntries (replaceEntry a (z a) (fun v => z v)))))‖ ≤ _
    rw [he,norm_mul,norm_inv,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (norm_physical_direction_trace_offdiagonal P.K a (ne_of_lt hij)
      b (internalTraceFunctional d) _) (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq (by ring)
  · simp only [offDiagonalTraceFirst,dif_neg hij,norm_zero]
    positivity

/-- The initial trace square sum has no repeated-site dimension cost.
This is the `m = 1` branch of the second estimate in (3.44). -/
theorem offDiagonalTraceFirst_square_sum (p : NCPolynomial k) (hP : P.Realizes p)
    (r : Fin k) (b : Bool) (z : EntryIndex k N → ℂ) :
    (∑ i, ∑ j, ‖T.offDiagonalTraceFirst P p hP r b z i j‖^2) ≤
      4*((N : ℝ)⁻¹*(‖internalTraceFunctional d‖*‖P.K r‖))^2 *
        physicalBlockEnergy (T.firstTraceCut P (hermitianMatricesFromEntries z)) := by
  let V := T.firstTraceCut P (hermitianMatricesFromEntries z)
  let C := (N : ℝ)⁻¹*(‖internalTraceFunctional d‖*‖P.K r‖)
  calc
    _ ≤ ∑ i, ∑ j, 2*C^2*(‖V i j‖^2+‖V j i‖^2) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hb := T.offDiagonalTraceFirst_bound P p hP r b z i j
      change ‖T.offDiagonalTraceFirst P p hP r b z i j‖ ≤ C*(‖V i j‖+‖V j i‖) at hb
      have hh : (‖V i j‖+‖V j i‖)^2 ≤ 2*(‖V i j‖^2+‖V j i‖^2) := by
        nlinarith [sq_nonneg (‖V i j‖-‖V j i‖)]
      apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
      simpa only [mul_pow,mul_assoc,mul_left_comm,mul_comm] using
        mul_le_mul_of_nonneg_left hh (sq_nonneg C)
    _ = _ := by
      simp only [Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i j => ‖V j i‖^2)]
      change 2*C^2*(physicalBlockEnergy V+physicalBlockEnergy V) = 4*C^2*physicalBlockEnergy V
      ring

/-- The maximum first derivative bound follows directly from the actual
three-resolvent cut blocks. -/
theorem offDiagonalTraceFirst_max (p : NCPolynomial k) (hP : P.Realizes p)
    (r : Fin k) (b : Bool) (z : EntryIndex k N → ℂ) (Q : ℝ)
    (hV : ∀ i j, ‖T.firstTraceCut P (hermitianMatricesFromEntries z) i j‖ ≤ Q) (i j : Fin N) :
    ‖T.offDiagonalTraceFirst P p hP r b z i j‖ ≤
      2*((N : ℝ)⁻¹*(‖internalTraceFunctional d‖*‖P.K r‖))*Q := by
  apply (T.offDiagonalTraceFirst_bound P p hP r b z i j).trans
  have hh := add_le_add (hV i j) (hV j i)
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

end TwoResolventTraceData
end PolynomialWigner
