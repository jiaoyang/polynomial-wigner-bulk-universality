import PolynomialWigner_Paper.IncidenceRank
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Differentiate a lifted polynomial kernel relation modulo an irreducible factor.
There is no smoothness assumption on the determinant hypersurface. -/
noncomputable section
namespace PolynomialWigner.Paper45.Incidence
open scoped Matrix
open MvPolynomial Matrix
set_option maxHeartbeats 1800000
variable {k d n r : ℕ} {K : Type*} [Field K] [Algebra ℂ K]
  (f : EntryRing k n →ₐ[ℂ] K) (W : Data k n K)

def diff : EntryRing k n →+ K where
  toFun p := ∑ i : Fin k × Fin n × Fin n, W (i.1,i.2.2) i.2.1 * f (pderiv i p)
  map_zero' := by simp
  map_add' a b := by simp [mul_add,Finset.sum_add_distrib]

theorem diffC (z : ℂ) : diff f W (C z) = 0 := by simp [diff]
theorem diffX (i : Fin k) (a b : Fin n) : diff f W (X (i,a,b)) = W (i,b) a := by
  simp [diff,pderiv_X,Pi.single_apply,apply_ite]

theorem diffMul (p q : EntryRing k n) :
    diff f W (p*q) = diff f W p * f q + f p * diff f W q := by
  simp only [diff,AddMonoidHom.coe_mk,ZeroHom.coe_mk,pderiv_mul,map_add,map_mul,
    mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem productRule {ι κ ν : Type*} [Fintype κ] (U : Matrix ι κ (EntryRing k n))
    (V : Matrix κ ν (EntryRing k n)) :
    (U * V).map (diff f W) = U.map (diff f W) * V.map f + U.map f * V.map (diff f W) := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,diffMul,
    Finset.sum_add_distrib]

abbrev inputs (k n : ℕ) : Data k n (EntryRing k n) := stack (genericTuple k n)

theorem diffInputs : (inputs k n).map (diff f W) = W := by
  ext ⟨i,b⟩ a
  exact diffX f W i a b

theorem diffAction (A : Fin k → Mat d d ℂ) (Y : Mat d n (EntryRing k n)) :
    (action (extend A) Y).map (diff f W) = action (extend A) (Y.map (diff f W)) := by
  have hz (i) : (extend A i).map (diff f W) = 0 := Matrix.ext fun _ _ => diffC f W _
  have hf (i) : (extend A i).map f = extend A i := Matrix.ext fun _ _ => f.commutes _
  ext i ⟨j,l⟩
  have he := productRule f W (extend A j) Y
  rw [hz,hf,Matrix.zero_mul,zero_add] at he
  exact congrArg (fun D => D i l) he

theorem mapEvalAction (A : Fin k → Mat d d ℂ) (Y : Mat d n (EntryRing k n)) :
    (action (extend A) Y).map f = action (extend A) (Y.map f) := by
  have he := mapAction f.toRingHom (extend A) Y
  have hf : (fun i => (extend A i).map f.toRingHom) = (extend A : Fin k → Mat d d K) :=
    funext fun i => Matrix.ext fun _ _ => f.commutes _
  rw [hf] at he
  exact he

theorem linearize (A : Fin k → Mat d d ℂ) (Y b : Mat d n (EntryRing k n))
    (g : EntryRing k n) (hg : f g = 0)
    (hy : Y - action (extend A) Y * inputs k n = g • b) :
    linearized (extend A) ((inputs k n).map f) (b.map f) (Y.map (diff f W),diff f W g) =
      action (extend A) (Y.map f) * W := by
  have he : Y.map (diff f W) - (action (extend A) Y * inputs k n).map (diff f W) =
      diff f W g • b.map f := by
    ext i j
    have h := congrArg (diff f W) (congrArg (fun M => M i j) hy)
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,diffMul,hg,
      zero_mul,add_zero] at h
    exact h
  rw [productRule,diffInputs,diffAction,mapEvalAction] at he
  change Y.map (diff f W) - action (extend A) (Y.map (diff f W)) * (inputs k n).map f -
    diff f W g • b.map f = _
  rw [← he]
  abel

theorem tangentInclusion (A : Fin k → Mat d d ℂ)
    (U : Mat d r (EntryRing k n)) (V : Mat r n (EntryRing k n)) (b : Mat d n (EntryRing k n))
    (g : EntryRing k n) (hg : f g = 0)
    (hy : U * V - action (extend A) (U * V) * inputs k n = g • b) :
    action (extend A) (U.map f * V.map f) * W ∈
      LinearMap.range ((linearized (extend A) ((inputs k n).map f) (b.map f)).comp
        (tangent (U.map f) (V.map f))) := by
  refine ⟨(U.map (diff f W),V.map (diff f W),diff f W g),?_⟩
  have he := linearize f W A (U * V) b g hg hy
  have hm : (U * V).map f = U.map f * V.map f := Matrix.map_mul (f:=f.toRingHom)
  rw [productRule,hm] at he
  exact he

#print axioms tangentInclusion
end PolynomialWigner.Paper45.Incidence
