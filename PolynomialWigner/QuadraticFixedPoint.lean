import Mathlib.Topology.MetricSpace.Contracting
import PolynomialWigner.DysonBootstrap

/-! Quantitative fixed-point existence for a small affine forcing and a
quadratic remainder in a Banach space. -/
noncomputable section
open scoped Topology
open Set
namespace PolynomialWigner

 theorem exists_fixedPoint_of_closedBall_bounds
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (F : E→E) {r : ℝ} (hr : 0≤r)
    (hmap : ∀x,‖x‖≤r → ‖F x‖≤r)
    (hLip : ∀x y,‖x‖≤r → ‖y‖≤r → ‖F x-F y‖≤(1/2)*‖x-y‖) :
    ∃x,‖x‖≤r ∧ F x=x := by
  let s := Metric.closedBall (0:E) r
  have hsf : MapsTo F s s := by
    intro x hx
    simpa only [s,Metric.mem_closedBall,dist_zero_right] using
      hmap x (by simpa only [s,Metric.mem_closedBall,dist_zero_right] using hx)
  have hc : ContractingWith (1/2 : NNReal) (hsf.restrict F s s) := by
    refine ⟨by exact_mod_cast (by norm_num : (1/2:ℝ)<1),?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (F x.val) (F y.val) ≤ _*dist x.val y.val
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
      hLip x.val y.val
        (by simpa only [s,Metric.mem_closedBall,dist_zero_right] using x.property)
        (by simpa only [s,Metric.mem_closedBall,dist_zero_right] using y.property)
  obtain ⟨x,hx,hfx,_,_⟩ := hc.exists_fixedPoint'
    (Metric.isClosed_closedBall.isComplete) hsf
    (show (0:E)∈s by simpa only [s,Metric.mem_closedBall,dist_self] using hr)
    (edist_ne_top (0:E) (F 0))
  exact ⟨x,by simpa only [s,Metric.mem_closedBall,dist_zero_right] using hx,hfx⟩

 theorem exists_quadratic_fixedPoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (Q A : E→ₗ[ℂ]E) (B : E→ₗ[ℂ]E→ₗ[ℂ]E) (a : E)
    {C l b r ε : ℝ} (hC : 0≤C) (hl : 0≤l) (hb : 0≤b) (hr : 0≤r)
    (hQ : ∀x,‖Q x‖≤C*‖x‖) (hA : ∀x,‖A x‖≤l*‖x‖)
    (hB : ∀x y,‖B x y‖≤b*‖x‖*‖y‖) (ha : ‖a‖≤ε)
    (hforce : C*ε≤r/2) (hsmall : C*(l+2*b*r)≤1/2) :
    ∃x,‖x‖≤r ∧ Q (a+A x+B x x)=x := by
  let F := fun x=>Q (a+A x+B x x)
  have hLip (x y:E) (hx:‖x‖≤r) (hy:‖y‖≤r) :
      ‖F x-F y‖≤(1/2)*‖x-y‖ := by
    have hdiff : F x-F y=Q (A (x-y)+B (x-y) x+B y (x-y)) := by
      dsimp [F]
      simp only [map_sub,map_add,LinearMap.sub_apply]
      congr 1
      abel
    rw [hdiff]
    calc
      _ ≤ C*‖A (x-y)+B (x-y) x+B y (x-y)‖ := hQ _
      _ ≤ C*((‖A (x-y)‖+‖B (x-y) x‖)+‖B y (x-y)‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add_right (norm_add_le _ _) _)) hC
      _ ≤ C*((l*‖x-y‖+b*‖x-y‖*r)+b*r*‖x-y‖) := by
        gcongr
        · exact hA _
        · exact (hB _ _).trans (mul_le_mul_of_nonneg_left hx (by positivity))
        · exact (hB _ _).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hy hb) (norm_nonneg _))
      _ = (C*(l+2*b*r))*‖x-y‖ := by ring
      _ ≤ (1/2)*‖x-y‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  apply exists_fixedPoint_of_closedBall_bounds F hr _ hLip
  intro x hx
  have hzero : F 0=Q a := by simp [F]
  have hf0 : ‖F 0‖≤r/2 := by
    rw [hzero]
    exact (hQ a).trans ((mul_le_mul_of_nonneg_left ha hC).trans hforce)
  have h := hLip x 0 hx (by simpa using hr)
  simp only [sub_zero] at h
  calc
    _ ≤ ‖F x-F 0‖+‖F 0‖ := (by simpa only [sub_add_cancel] using norm_add_le (F x-F 0) (F 0))
    _ ≤ (1/2)*r+r/2 := add_le_add
      (h.trans (mul_le_mul_of_nonneg_left hx (by norm_num))) hf0
    _ = r := by ring

end PolynomialWigner
