import PolynomialWigner_Paper.Cuts
import PolynomialWigner_Paper.Chains

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N d : ℕ} {η C u v w : ℝ} {Z : Blocks d N}
set_option maxHeartbeats 1100000

/-- A chain can also have a final internal factor, as in the cut of P. -/
inductive Leg (η C : ℝ) : Blocks d N → ℝ → Prop
  | pure {T : Full d N} {a} (h : Chain η C T a) : Leg η C (physicalBlocks T) a
  | right {T : Full d N} {a} (h : Chain η C T a) (B : InternalMatrix d) :
      Leg η C (physicalBlocks T * physicalLift B) (a*‖B‖)

inductive Weights (η C : ℝ) : List (Link (Blocks d N)) → ℝ → Prop
  | nil : Weights η C [] 1
  | cons {a : Link (Blocks d N)} {b w l} (h : Leg η C a.1 b) (g : Weights η C l w) :
      Weights η C (a::l) (b*w)

theorem chain_nonneg {G : Full d N} (h : Chain η C G w) : 0 ≤ w := by
  cases h with
  | single => exact zero_le_one
  | pair g _ _ => have := g.pos; positivity
  | triple => positivity

theorem Leg.nonneg (h : Leg η C Z w) : 0 ≤ w := by
  cases h with
  | pure h => exact chain_nonneg h
  | right h B => exact mul_nonneg (chain_nonneg h) (norm_nonneg _)

theorem Leg.block (h : Leg η C Z w) (i j : Fin N) : ‖Z i j‖ ≤ chainConstant d C * w := by
  cases h with
  | pure h => exact (chainBounds h).1 i j
  | right h B =>
    rw [physicalLift,Matrix.mul_diagonal,← mul_assoc]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ((chainBounds h).1 i j) (norm_nonneg _))

theorem Leg.summed (h : Leg η C Z w) :
    (∑ i, ∑ j, ‖Z i j‖) ≤ N * (chainConstant d C * Real.sqrt ((N:ℝ)/η) * w) := by
  cases h with
  | pure h => exact (chainBounds h).2.2
  | @right T a h B =>
    have hx := mul_le_mul_of_nonneg_right (chainBounds h).2.2 (norm_nonneg B)
    rw [Finset.sum_mul] at hx
    simp only [Finset.sum_mul] at hx
    apply le_trans _ (hx.trans_eq (by ring))
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [physicalLift,Matrix.mul_diagonal]
      exact norm_mul_le _ _

theorem chainConstant_pos (hc : 1 ≤ C) : 0 < chainConstant d C :=
  lt_of_lt_of_le (zero_lt_one.trans_le hc) (le_max_of_le_left (le_max_left _ _))

variable {l : List (Link (Blocks d N))}

theorem Weights.nonneg (h : Weights η C l w) : 0 ≤ w := by
  induction h with
  | nil => exact zero_le_one
  | cons a b ih => exact mul_nonneg a.nonneg ih

theorem Weights.prod (h : Weights η C l w) (hc : 1 ≤ C) (i j : Fin N) (K : InternalMatrix d) :
    ‖cutProduct K i j l‖ ≤ (‖K‖ * chainConstant d C)^l.length * w := by
  have hb := (chainConstant_pos (d:=d) hc).le
  induction h with
  | nil => simp [cutProduct]
  | @cons a b w l h g ih =>
    have hh : ‖K * selected i j a‖ ≤ ‖K‖ * (chainConstant d C * b) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h.block _ _) (norm_nonneg _))
    rw [cutProduct,List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    apply (norm_mul_le _ _).trans
    have hn := h.nonneg
    exact (mul_le_mul hh ih (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem linksLength (a b : Bool) {α : Type*} (z : α) (xs : List (α × Bool)) :
    (linksFrom a b z xs).length = xs.length+1 := by
  induction xs generalizing b with
  | nil => rfl
  | cons t xs ih => rcases t with ⟨s,r⟩; simp [linksFrom,ih]

theorem normTraceOp (A : InternalMatrix d) : ‖trace A‖ ≤ dimC d * ‖A‖ := by
  rw [trace]
  apply (norm_sum_le _ _).trans
  simpa only [dimC,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => entry_op A i i)

theorem meanCycleBound (K : InternalMatrix d) (i j : Fin N) (c : Cycle (Blocks d N))
    (hc : 1 ≤ C) (h : Weights η C c.links w) :
    ‖mean (cycleMatrix K i j c)‖ ≤ (N:ℝ)⁻¹ * ((‖K‖*chainConstant d C)^c.insertions*w) := by
  rw [cycleMean,norm_smul,norm_inv,Complex.norm_natCast]
  have hx := h.prod hc i j K
  rw [show c.links.length = c.insertions from linksLength _ _ _ _] at hx
  exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem ntrCycleBound (K : InternalMatrix d) (i j : Fin N) (c : Cycle (Blocks d N))
    (hc : 1 ≤ C) (h : Weights η C c.links w) :
    ‖ntr (cycleMatrix K i j c)‖ ≤ dimC d * ((N:ℝ)⁻¹ *
      ((‖K‖*chainConstant d C)^c.insertions*w)) :=
  (normTraceOp _).trans (mul_le_mul_of_nonneg_left (meanCycleBound K i j c hc h) dimC_pos.le)

end PolynomialWigner.Paper45
