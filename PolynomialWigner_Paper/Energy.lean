import PolynomialWigner_Paper.SiteActual

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N d : ℕ} {η C w b c : ℝ}
set_option maxHeartbeats 1000000

def bHS (A : Blocks d N) := Real.sqrt (physicalBlockEnergy A)

theorem blockEnergy (G : Full d N) : bHS (physicalBlocks G) ≤ rectangularHS G := by
  unfold bHS rectangularHS
  rw [← physicalBlocks_entryEnergy]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h0 : 0 ≤ ‖physicalBlocks G i j‖ := norm_nonneg _
  exact (pow_le_pow_left₀ h0 (euclidean_le_hs _) 2).trans_eq (rectangularHS_sq _)

theorem Leg.energy {Z : Blocks d N} (h : Leg η C Z w) :
    bHS Z ≤ chainConstant d C * Real.sqrt ((N:ℝ)/η) * w := by
  cases h with
  | pure h => exact (blockEnergy _).trans (chainBounds h).2.1
  | @right T a h B =>
    have ht := (l2ActionBound_opNorm (fullPhysicalLift (n:=Fin N) B)).mono (norm_nonneg _) (liftNorm B)
    have hh := rectangularHS_mul_right_le T _ (norm_nonneg B) (ht.conjTranspose (norm_nonneg _))
    have he := (blockEnergy _).trans (hh.trans (mul_le_mul_of_nonneg_right
      (chainBounds h).2.1 (norm_nonneg _)))
    simpa only [map_mul,fullPhysicalLift,AlgEquiv.apply_symm_apply,mul_assoc] using he

structure Energy {ι : Type*} [Fintype ι] (b : ℝ) (f : ι → ℂ) : Prop where
  pos : 0 ≤ b
  sq : ∑ j, ‖f j‖^2 ≤ b^2

variable {ι : Type*} [Fintype ι] {f g : ι → ℂ}

theorem Energy.pair (h : Energy b f) (i : Energy c g) :
    ∑ j, ‖f j‖ * ‖g j‖ ≤ b*c := by
  apply le_of_sq_le_sq _ (mul_nonneg h.pos i.pos)
  rw [mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖f j‖) (fun j => ‖g j‖)).trans
    (mul_le_mul h.sq i.sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem Energy.mono (h : Energy b f) (hbc : b ≤ c) : Energy c f :=
  ⟨h.pos.trans hbc,h.sq.trans (pow_le_pow_left₀ h.pos hbc 2)⟩

theorem Energy.phase (h : Energy b f) {u : ι → ℂ} (hu : ∀ a, ‖u a‖ ≤ 1) :
    Energy b (fun a => u a * f a) := by
  refine ⟨h.pos,le_trans (Finset.sum_le_sum ?_) h.sq⟩
  intro a _
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hu _)) _

theorem Energy.add (h : Energy b f) (i : Energy c g) : Energy (b+c) (fun j => f j + g j) := by
  refine ⟨add_nonneg h.pos i.pos,?_⟩
  apply (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f j) (g j)) 2).trans
  simp only [add_sq,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  exact add_le_add (add_le_add h.sq (mul_le_mul_of_nonneg_left (h.pair i) (by norm_num))) i.sq

theorem singleCycleEnergy (K : InternalMatrix d) (c : Cycle (Blocks d N))
    (hc : 1 ≤ C) (h : Weights η C c.links w) (hn : c.insertions=1) :
    Energy (dimC d * (N:ℝ)⁻¹ * ‖K‖ * (chainConstant d C * Real.sqrt ((N:ℝ)/η) * w))
      (fun j : Upper N => ntr (cycleMatrix K j.1.1 j.1.2 c)) := by
  rcases c with ⟨s,l,Z⟩
  simp only [Cycle.insertions,Nat.add_left_inj,List.length_eq_zero_iff] at hn
  have hl := List.length_eq_zero_iff.mp (show l.length = 0 by omega)
  subst l
  simp only [Cycle.links,linksFrom] at h
  cases h with
  | cons hg ht =>
    cases ht
    rw [mul_one]
    have he := chainConstant_pos (d:=d) hc
    have hd := dimC_pos (d:=d)
    have hw := hg.nonneg
    let P := dimC d * (N:ℝ)⁻¹ * ‖K‖
    have hp : 0 ≤ P := by unfold P; positivity
    have hh (i j : Fin N) : ‖ntr (cycleMatrix K i j ⟨s,[],Z⟩)‖ ≤
        P * ‖Z (site i j (!s)) (site i j s)‖ := by
      apply (normTraceOp _).trans
      rw [cycleMatrix,List.map_nil,List.prod_nil,Matrix.mul_one,physicalBlockMean,delta,
        trace_coordinate_mul,norm_smul,norm_inv,Complex.norm_natCast]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_mul_le _ _)
        (by positivity)) hd.le).trans_eq
      unfold P; ring
    refine ⟨by positivity,?_⟩
    apply (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hh j.1.1 j.1.2) 2).trans
    apply (upperLe (fun i j => (P * ‖Z (site i j (!s)) (site i j s)‖)^2) (fun _ _ => sq_nonneg _)).trans
    have hsq := pow_le_pow_left₀ (show 0 ≤ bHS _ from Real.sqrt_nonneg _) hg.energy 2
    have hnn : 0 ≤ physicalBlockEnergy Z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [bHS,Real.sq_sqrt hnn] at hsq
    rw [mul_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_left hsq (sq_nonneg P))
    simp only [total,mul_pow,← Finset.mul_sum,physicalBlockEnergy]
    cases s
    · exact le_of_eq (congrArg (P^2 * ·) Finset.sum_comm)
    · exact le_rfl

#print axioms singleCycleEnergy
end PolynomialWigner.Paper45
