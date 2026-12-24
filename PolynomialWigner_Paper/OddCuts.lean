import PolynomialWigner_Paper.Jets

/-! For an odd cycle there is a link with opposite endpoint bits. We may
sum its full matrix over all ordered pairs, including the diagonal. -/
noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N d : ℕ} {η C w : ℝ} {n b : ℕ} {K : InternalMatrix d}
set_option maxHeartbeats 1050000

def total (f : Fin N → Fin N → ℝ) := ∑ i, ∑ j, f i j

theorem totalMono {f g : Fin N → Fin N → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    total f ≤ total g := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

theorem totalAdd (f g : Fin N → Fin N → ℝ) :
    total (fun i j => f i j + g i j) = total f + total g := by simp [total,Finset.sum_add_distrib]

theorem totalMul (c : ℝ) (f : Fin N → Fin N → ℝ) :
    total (fun i j => c * f i j) = c * total f := by simp [total,Finset.mul_sum]

theorem totalRight (f : Fin N → Fin N → ℝ) (c : ℝ) :
    total (fun i j => f i j * c) = total f * c := by simp [total,Finset.sum_mul]

theorem legGain {a : Link (Blocks d N)} (h : Leg η C a.1 w) (ha : a.2.1 ≠ a.2.2) :
    total (fun i j => ‖selected i j a‖) ≤ N * (chainConstant d C * Real.sqrt ((N:ℝ)/η) * w) := by
  rcases a with ⟨A,x,y⟩
  cases x <;> cases y <;> try contradiction
  · exact h.summed
  · unfold total
    rw [Finset.sum_comm]
    exact h.summed

def siteGain (N : ℕ) (η : ℝ) := N * Real.sqrt ((N:ℝ)/η)

theorem Weights.gain {l : List (Link (Blocks d N))} (h : Weights η C l w)
    (hc : 1 ≤ C) (K : InternalMatrix d) (hl : offCount l ≠ 0) :
    total (fun i j => ‖cutProduct K i j l‖) ≤
      siteGain N η * ((‖K‖ * chainConstant d C)^l.length * w) := by
  have hu := chainConstant_pos (d:=d) hc
  induction h with
  | nil => exact (hl rfl).elim
  | @cons a b w l h g ih =>
    have hb := h.nonneg
    have hw := g.nonneg
    have he (i j : Fin N) : ‖cutProduct K i j (a::l)‖ ≤
        ‖K‖ * ‖selected i j a‖ * ‖cutProduct K i j l‖ := by
      rw [cutProduct,List.map_cons,List.prod_cons]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    apply (totalMono he).trans
    rw [List.length_cons,pow_succ]
    by_cases ha : a.2.1 = a.2.2
    · have ht : offCount l ≠ 0 := by
        rcases a with ⟨A,x,y⟩
        simpa [offCount,show x=y from ha] using hl
      apply le_trans (totalMono (fun i j => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show ‖selected i j a‖ ≤ _ from h.block _ _)
          (norm_nonneg K)) (norm_nonneg _)))
      rw [totalMul]
      exact (mul_le_mul_of_nonneg_left (ih ht) (by positivity)).trans_eq (by ring)
    · apply le_trans (totalMono (fun i j => mul_le_mul_of_nonneg_left
        (g.prod hc i j K) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
      rw [totalRight,totalMul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (legGain h ha)
        (norm_nonneg K)) (by positivity)).trans_eq (by unfold siteGain; ring)

theorem cycleGain (K : InternalMatrix d) (c : Cycle (Blocks d N)) (hc : 1 ≤ C)
    (h : Weights η C c.links w) (hn : c.insertions % 2 = 1) :
    total (fun i j => ‖ntr (cycleMatrix K i j c)‖) ≤
      siteGain N η * (dimC d * ((N:ℝ)⁻¹ * ((‖K‖*chainConstant d C)^c.insertions*w))) := by
  have ho : offCount c.links ≠ 0 := by have := c.parity; omega
  have hh := h.gain hc K ho
  rw [show c.links.length = c.insertions from linksLength _ _ _ _] at hh
  have he (i j : Fin N) : ‖ntr (cycleMatrix K i j c)‖ ≤
      dimC d * ((N:ℝ)⁻¹ * ‖cutProduct K i j c.links‖) := by
    apply (normTraceOp _).trans
    change dimC d * ‖mean (cycleMatrix K i j c)‖ ≤ _
    rw [cycleMean,norm_smul,norm_inv,Complex.norm_natCast]
  apply (totalMono he).trans
  rw [totalMul,totalMul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity))
    dimC_pos.le).trans_eq (by ring)

theorem Main.gain {f : Fin N → Fin N → ℂ} (h : Main η C K n b w f)
    (hc : 1 ≤ C) (hw : 0 ≤ w) (hn : n % 2 = 1) :
    total (fun i j => ‖f i j‖) ≤ siteGain N η *
      (b * (dimC d * ((N:ℝ)⁻¹ * ((‖K‖*chainConstant d C)^n*w)))) := by
  obtain ⟨l,hl,he,hf⟩ := h
  have hd := dimC_pos (d:=d)
  have hk := chainConstant_pos (d:=d) hc
  have hu : 0 ≤ siteGain N η := by unfold siteGain; positivity
  simp only [hf]
  rw [mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity :
    0 ≤ siteGain N η * (dimC d * ((N:ℝ)⁻¹ * ((‖K‖*chainConstant d C)^n*w)))))
  clear hf hl
  induction l with
  | nil => simp [total]
  | cons c l ih =>
    obtain ⟨h1,v,h2,h3⟩ := he c List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    apply le_trans (totalMono (fun i j => norm_add_le _ _))
    rw [totalAdd,add_comm (_ * _)]
    apply add_le_add _ (ih (fun a ha => he a (List.mem_cons_of_mem _ ha)))
    apply (cycleGain K c hc h3 (by omega)).trans
    rw [h1]
    gcongr

#print axioms Main.gain
end PolynomialWigner.Paper45
