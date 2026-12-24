import PolynomialWigner_Paper.Variation

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {P : Pencil k d} {p : NCPolynomial k}
    {z w u v : ℂ} {η θ C M : ℝ}
set_option maxHeartbeats 600000

theorem distinguishedBound (d : ℕ) : ‖distinguished d‖ ≤ 1 := by
  have he : distinguished d = stdBasisMatrix 0 0 1 := by
    ext i j
    simp [distinguished,stdBasisMatrix,eq_comm]
  rw [he]
  exact unitNorm _ _

def resCost (C : ℝ) := C+3*C^2

theorem scaledOp {G : Full d N} (h : Point G η C) (he : 1 ≤ (N:ℝ)*η) :
    ‖G‖ ≤ C*N := h.operator.trans ((div_le_iff₀ h.pos).mpr (by
      rw [mul_assoc]; exact le_mul_of_one_le_right (zero_le_one.trans h.const) he))

theorem inverseVariation (hp : P.Realizes p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hx : ∀ a, (X a)ᴴ = X a)
    (hz : z.im ≠ 0) (hu : u.im ≠ 0)
    (h : Point (P.evaluate z X)⁻¹ η C) (g : Point (P.evaluate u X)⁻¹ θ C)
    (he : 1 ≤ (N:ℝ)*η) (ht : 1 ≤ (N:ℝ)*θ) (hs : ‖z-u‖ ≤ 3*spacing N) :
    Variation N 1 (resCost C) (P.evaluate z X)⁻¹ (P.evaluate u X)⁻¹ := by
  have hc := zero_le_one.trans h.const
  have hr : C ≤ resCost C := le_add_of_nonneg_right (by positivity)
  have hy := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg N)
  rw [← pow_one (N:ℝ)] at hy
  refine ⟨hc.trans hr,(scaledOp h he).trans (by simpa using hy),
    (scaledOp g ht).trans (by simpa using hy),?_⟩
  have hh := (affineIdentities P X hx (fun t h => (hp N X t hx h).1) z hz).2.2.1 u hu
  rw [hh,norm_smul]
  have hj : ‖fullPhysicalLift (n:=Fin N) (distinguished d)‖ ≤ 1 :=
    (liftNorm _).trans (distinguishedBound d)
  have hen := spacing_nonneg N
  apply (mul_le_mul hs ((norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul (scaledOp h he) hj (norm_nonneg _) (by positivity)))
    (scaledOp g ht) (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)).trans
  unfold resCost
  rw [add_mul,add_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  exact le_of_eq (by ring)

theorem constantVariationP (P : Pencil k d) (hn : 1 ≤ (N:ℝ))
    (hz : ‖P.constant z‖ ≤ M) (hu : ‖P.constant u‖ ≤ M) (hs : ‖z-u‖ ≤ 3*spacing N) :
    Variation N 0 (M+3) (P.constant z) (P.constant u) := by
  have hm := (norm_nonneg _).trans hz
  have hh : P.constant z - P.constant u = -(z-u) • distinguished d := by
    simp only [Pencil.constant,neg_smul,sub_smul]; abel
  refine ⟨by positivity,by rw [pow_zero,mul_one]; linarith,by rw [pow_zero,mul_one]; linarith,?_⟩
  rw [hh,norm_smul,norm_neg,pow_one]
  apply ((mul_le_of_le_one_right (norm_nonneg _) (show ‖distinguished d‖ ≤ 1 from
    distinguishedBound d)).trans hs).trans
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hm).trans
    (le_mul_of_one_le_right (by positivity) hn)) (spacing_nonneg _)

def source (P : Pencil k d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (z w : ℂ)
    (A : InternalMatrix d) := mean (underTwo P X z w A)

theorem sourceEq (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hu : IsUnit (P.evaluate z X))
    (w : ℂ) (A : InternalMatrix d) :
    let G := (P.evaluate z X)⁻¹
    let H := (P.evaluate w X)⁻¹
    let Y := avg (G * fullPhysicalLift A * H)
    source P X z w A = P.constant z*Y - A*avg H - P.variance (avg G)*Y - P.variance Y*avg H := by
  have hi := P.physicalBlock_resolvent_identity z X hu
  have ht := two_resolvent_random_entry_identity (N:ℂ)⁻¹ (P.constant z) A _ _
    (P.physicalResolvent w X) (P.physicalTwoResolvent z w X A) hi rfl
  simp only [source,mean,underTwo,physicalBlockMean_sub,physicalBlockMean_physicalLift_mul,← ht,
    avg,map_mul,fullPhysicalLift,AlgEquiv.apply_symm_apply]
  rfl

def sourceCost (P : Pencil k d) (C M : ℝ) :=
  let b := resCost C
  let g := blockConstant d*b
  let y := blockConstant d*(2*(2*b*1)*b)
  (2*(M+3)*y + 2*1*g) + 2*(varianceCost P*g)*y + 2*(varianceCost P*y)*g

theorem sourceVariation (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hz : IsUnit (P.evaluate z X)) (hu : IsUnit (P.evaluate u X))
    (h : Variation N 1 (resCost C) (P.evaluate z X)⁻¹ (P.evaluate u X)⁻¹)
    (g : Variation N 1 (resCost C) (P.evaluate w X)⁻¹ (P.evaluate v X)⁻¹)
    (hh : Variation N 0 (M+3) (P.constant z) (P.constant u))
    (hn : 1 ≤ (N:ℝ)) (A : InternalMatrix d) (ha : ‖A‖ ≤ 1) :
    Variation N 3 (sourceCost P C M) (source P X z w A) (source P X u v A) := by
  have hy := ((h.mul (constantVariation N ((liftNorm (N:=N) A).trans ha))).mul g).avgMap
  rw [sourceEq X hz,sourceEq X hu]
  exact ((((hh.mul hy).grow hn (show 0+(1+0+1) ≤ 3 by decide)).sub
    (((constantVariation N ha).mul g.avgMap).grow hn (show 0+1 ≤ 3 by decide))).sub
    ((h.avgMap.varMap P).mul hy)).sub ((hy.varMap P).mul g.avgMap)

#print axioms sourceVariation
end PolynomialWigner.Paper45
