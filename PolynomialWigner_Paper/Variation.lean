import PolynomialWigner_Paper.GridEvent

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d n m : ℕ} {C D η : ℝ}
set_option maxHeartbeats 1000000

structure Variation {R : Type*} [NormedRing R] (N n : ℕ) (C : ℝ) (x y : R) : Prop where
  pos : 0 ≤ C
  fst : ‖x‖ ≤ C*(N:ℝ)^n
  snd : ‖y‖ ≤ C*(N:ℝ)^n
  dif : ‖x-y‖ ≤ C*(N:ℝ)^(n+1)*spacing N

theorem spacing_nonneg (N : ℕ) : 0 ≤ spacing N := by unfold spacing; positivity

section
variable {R : Type*} [NormedRing R] {x y z w : R}

theorem constantVariation (N : ℕ) (h : ‖x‖ ≤ C) : Variation N 0 C x x := by
  have hc := (norm_nonneg _).trans h
  exact ⟨hc,by simpa,by simpa,by rw [sub_self,norm_zero]; exact mul_nonneg (by positivity) (spacing_nonneg _)⟩

theorem Variation.grow (h : Variation N n C x y) (hn : 1 ≤ (N:ℝ)) (hm : n ≤ m) :
    Variation N m C x y := by
  have hc := h.pos
  have hs := spacing_nonneg N
  refine ⟨hc,h.fst.trans ?_,h.snd.trans ?_,h.dif.trans ?_⟩ <;> gcongr <;> exact hn

theorem Variation.mul (h : Variation N n C x y) (g : Variation N m D z w) :
    Variation N (n+m) (2*C*D) (x*z) (y*w) := by
  have hc := h.pos
  have hd := g.pos
  have hm : C*(N:ℝ)^n*(D*(N:ℝ)^m) ≤ 2*C*D*(N:ℝ)^(n+m) := by
    rw [pow_add]
    nlinarith only [show 0 ≤ C*D*((N:ℝ)^n*(N:ℝ)^m) by positivity]
  refine ⟨by positivity, (norm_mul_le _ _).trans ((mul_le_mul h.fst g.fst
    (norm_nonneg _) (by positivity)).trans hm), (norm_mul_le _ _).trans
      ((mul_le_mul h.snd g.snd (norm_nonneg _) (by positivity)).trans hm),?_⟩
  rw [show x*z-y*w = (x-y)*z+y*(z-w) by noncomm_ring]
  have hs := spacing_nonneg N
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_mul_le _ _).trans (mul_le_mul h.dif g.fst (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul h.snd g.dif (norm_nonneg _) (by positivity)))).trans_eq
  simp only [pow_add]; ring

theorem Variation.sub (h : Variation N n C x y) (g : Variation N n D z w) :
    Variation N n (C+D) (x-z) (y-w) := by
  refine ⟨add_nonneg h.pos g.pos,?_,?_,?_⟩
  · rw [add_mul]; exact (norm_sub_le _ _).trans (add_le_add h.fst g.fst)
  · rw [add_mul]; exact (norm_sub_le _ _).trans (add_le_add h.snd g.snd)
  rw [sub_sub_sub_comm,add_mul,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add h.dif g.dif)
end

def avg (X : Full d N) := mean (physicalBlocks X)

theorem avgLe (X : Full d N) : ‖avg X‖ ≤ blockConstant d * ‖X‖ := by
  apply meanBound X (mul_nonneg blockConstant_nonneg (norm_nonneg X))
  intro i j
  apply (opNorm_le _).trans
  exact mul_le_mul_of_nonneg_left (maxEntry_le_of_bound _ _ (norm_nonneg _)
    (fun a b => (l2ActionBound_opNorm X).entry_norm_le (norm_nonneg _) (a,i) (b,j))) blockConstant_nonneg

theorem Variation.avgMap {X Y : Full d N} (h : Variation N n C X Y) :
    Variation N n (blockConstant d*C) (avg X) (avg Y) := by
  have hb := blockConstant_nonneg (d:=d)
  refine ⟨mul_nonneg hb h.pos,?_,?_,?_⟩
  · rw [mul_assoc]; exact (avgLe _).trans (mul_le_mul_of_nonneg_left h.fst hb)
  · rw [mul_assoc]; exact (avgLe _).trans (mul_le_mul_of_nonneg_left h.snd hb)
  have he : avg X - avg Y = avg (X-Y) := by simp [avg,mean,physicalBlockMean_sub]
  rw [he,show ∀ a : ℝ, a*C*(N:ℝ)^(n+1)*spacing N = a*(C*(N:ℝ)^(n+1)*spacing N) from fun a => by ring]
  exact (avgLe _).trans (mul_le_mul_of_nonneg_left h.dif hb)

theorem Variation.varMap {X Y : InternalMatrix d} (h : Variation N n C X Y) (P : Pencil k d) :
    Variation N n (varianceCost P*C) (P.variance X) (P.variance Y) := by
  have hb : 0 ≤ varianceCost P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨mul_nonneg hb h.pos,?_,?_,?_⟩
  · rw [mul_assoc]; exact (varianceBound P _).trans (mul_le_mul_of_nonneg_left h.fst hb)
  · rw [mul_assoc]; exact (varianceBound P _).trans (mul_le_mul_of_nonneg_left h.snd hb)
  have he : P.variance X - P.variance Y = P.variance (X-Y) :=
    (map_sub (varianceMap P.K) X Y).symm
  rw [he,show ∀ a : ℝ, a*C*(N:ℝ)^(n+1)*spacing N = a*(C*(N:ℝ)^(n+1)*spacing N) from fun a => by ring]
  exact (varianceBound P _).trans (mul_le_mul_of_nonneg_left h.dif hb)

#print axioms Variation.avgMap
end PolynomialWigner.Paper45
