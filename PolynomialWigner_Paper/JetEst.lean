import PolynomialWigner_Paper.Expansion
import PolynomialWigner_Paper.Ward

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {d k N q : ℕ} {η C : ℝ} (R : Bool → Full d N) (A : InternalMatrix d)
set_option maxHeartbeats 1000000

def varianceCost (P : Pencil k d) := ∑ r, ‖P.K r‖^2

theorem varianceBound (P : Pencil k d) (T : InternalMatrix d) :
    ‖P.variance T‖ ≤ varianceCost P * ‖T‖ := by
  unfold varianceCost Pencil.variance
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro r _
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _)).trans_eq (by ring))

theorem unitNorm (a b : Fin (d+1)) :
    ‖(stdBasisMatrix a b 1 : InternalMatrix d)‖ ≤ 1 := by
  apply (euclidean_le_hs _).trans
  apply Real.sqrt_le_iff.mpr
  simp [entryEnergy,stdBasisMatrix,ite_and,apply_ite,ite_pow]

def jetCost (C : ℝ) (K : InternalMatrix d) (e : SupportedResolventWord) (n : ℕ) : ℝ :=
  blockConstant d * termCount e n * dimC d * (‖K‖*chainConstant d C)^n

theorem jetCost_nonneg (hc : 1 ≤ C) (K : InternalMatrix d) (e : SupportedResolventWord) (n : ℕ) :
    0 ≤ jetCost C K e n := by
  have := blockConstant_nonneg (d:=d)
  have := dimC_pos (d:=d)
  have := chainConstant_pos (d:=d) hc
  unfold jetCost
  positivity

theorem jetMean (h : ∀ s, Point (R s) η C) (e : SupportedResolventWord)
    (he : Homogeneous e 0 q) (hq : q ≤ 1) (l : List Bool) (hl : 0 < l.length)
    (K : InternalMatrix d) (i j : Fin N) :
    ‖mean (jet R A e l K i j)‖ ≤ jetCost C K e l.length * (‖A‖/η)^q / ((N:ℝ)*η) := by
  have hc := (h false).const
  have ht := (h false).pos
  have hb := chainConstant_pos (d:=d) hc
  have hd := dimC_pos (d:=d)
  let x := (termCount e l.length:ℝ) * (dimC d * ((N:ℝ)⁻¹ * ((‖K‖*chainConstant d C)^l.length *
    ((‖A‖/η)^q * 1 / η))))
  have hentry (a b : Fin (d+1)) : ‖mean (jet R A e l K i j) a b‖ ≤ x := by
    let B : InternalMatrix d := stdBasisMatrix b a 1
    have h1 := (jetMain R A B h e he hq l hl K).bound hc (by positivity) i j
    dsimp only [ntr] at h1
    rw [physicalBlockMean_mul_physicalLift,trace_mul_comm,trace_coordinate_matrix] at h1
    apply h1.trans
    unfold x
    gcongr
    exact unitNorm _ _
  apply (opNorm_le _).trans
  apply (mul_le_mul_of_nonneg_left (maxEntry_le_of_bound _ x (by unfold x; positivity) hentry)
    blockConstant_nonneg).trans_eq
  unfold jetCost x
  ring

theorem pairMean (h : ∀ s, Point (R s) η C) :
    ‖mean (pairBlock R A)‖ ≤ blockConstant d*C/η * ‖A‖ := by
  have h1 := h false
  have h2 := h true
  have he := h1.pos
  have hc := zero_le_one.trans h1.const
  have hb := blockConstant_nonneg (d:=d)
  have hb' := h1.mid h2 A
  rw [Real.sqrt_mul_self he.le] at hb'
  have hu := meanBound _ (by positivity) hb'
  simpa only [map_mul,fullPhysicalLift,AlgEquiv.apply_symm_apply,pairBlock,singleBlock] using hu

def cross (P : Pencil k d) (B U V : InternalMatrix d) := trace (P.variance U * (V*B))

theorem crossBound (P : Pencil k d) (B U V : InternalMatrix d) :
    ‖cross P B U V‖ ≤ dimC d * (varianceCost P * ‖U‖ * (‖V‖*‖B‖)) := by
  apply (normTraceOp _).trans
  apply mul_le_mul_of_nonneg_left _ dimC_pos.le
  exact (norm_mul_le _ _).trans (mul_le_mul (varianceBound P U) (norm_mul_le V B)
    (norm_nonneg _) ((norm_nonneg _).trans (varianceBound P U)))

theorem jetSplit (h : ∀ s, Point (R s) η C) (P : Pencil k d) (B K : InternalMatrix d)
    (e f : SupportedResolventWord) {r : ℕ}
    (he : Homogeneous e 0 q) (hf : Homogeneous f 0 r) (hq : q+r=1)
    (l t : List Bool) (hl : 0 < l.length) (ht : 0 < t.length) (i j : Fin N) :
    ‖cross P B (mean (jet R A e l K i j)) (mean (jet R A f t K i j))‖ ≤
      dimC d * varianceCost P * jetCost C K e l.length * jetCost C K f t.length *
      ‖A‖ * ‖B‖ / ((N:ℝ)^2*η^3) := by
  have hv : 0 ≤ varianceCost P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd := dimC_pos (d:=d)
  have ha := jetMean R A h e he (by omega) l hl K i j
  have hb := jetMean R A h f hf (by omega) t ht K i j
  apply (crossBound _ _ _ _).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left ha hv)
      (mul_le_mul_of_nonneg_right hb (norm_nonneg B)) (by positivity)
      (mul_nonneg hv ((norm_nonneg _).trans ha))) hd.le).trans_eq
  rcases (show q=1 ∧ r=0 ∨ q=0 ∧ r=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring

#print axioms jetSplit
end PolynomialWigner.Paper45
