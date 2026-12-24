import PolynomialWigner.ScalarDysonIdentity
import PolynomialWigner_Paper.PairTargets

/-! The two underlined terms subtract exactly the GUE contraction.
In particular they do not depend on β or on the diagonal variance profile. -/
noncomputable section
namespace PolynomialWigner.Paper45
variable {k d N : ℕ} {P : Pencil k d}
set_option maxHeartbeats 300000

abbrev Blocks (d N : ℕ) := Matrix (Fin N) (Fin N) (InternalMatrix d)
abbrev mean (T : Blocks d N) := physicalBlockMean (N:ℂ)⁻¹ T

def underOne (P : Pencil k d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :=
  let R := P.physicalResolvent z X
  P.physicalRandomPart X * R - physicalLift (P.variance (mean R)) * R

def underTwo (P : Pencil k d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (z w : ℂ) (A : InternalMatrix d) :=
  let R := P.physicalResolvent z X
  let Y := P.physicalTwoResolvent z w X A
  P.physicalRandomPart X * Y - physicalLift (P.variance (mean R)) * Y -
    physicalLift (P.variance (mean Y)) * P.physicalResolvent w X

theorem dysonLeft (D : DysonData P) (z : ℂ) (hz : z.im ≠ 0) :
    D.M z * P.constant z = 1 + D.M z * P.variance (D.M z) := by
  have h := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.invertible z hz))
  rw [D.dyson z hz,Matrix.mul_sub] at h
  exact sub_eq_iff_eq_add.mp h

theorem oneDefectAlgebra (M K G : InternalMatrix d) (h : M*K=1+M*P.variance M) :
    P.stability M M (G-M) = M*P.variance (G-M)*(G-M) + M*(K*G-1-P.variance G*G) := by
  have hs : P.variance (G-M) = P.variance G - P.variance M := map_sub (varianceMap P.K) _ _
  rw [Pencil.stability,hs,Matrix.mul_sub M (K*G-1),Matrix.mul_sub M (K*G),← Matrix.mul_assoc M K,h]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_assoc]
  abel

theorem pairDefectAlgebra (M L K G H Y A T : InternalMatrix d) (h : M*K=1+M*P.variance M)
    (hs : P.stability M L T = M*A*L) :
    P.stability M L (Y-T) =
      M*A*(H-L) + M*P.variance (G-M)*Y + M*P.variance Y*(H-L) +
        M*(K*Y-A*H-P.variance G*Y-P.variance Y*H) := by
  have hv (B C) : P.variance (B-C) = P.variance B - P.variance C := map_sub (varianceMap P.K) B C
  rw [Pencil.stability] at hs
  rw [Pencil.stability,hv,hv,Matrix.mul_sub M (_-P.variance G*Y),Matrix.mul_sub M (K*Y-A*H),
    Matrix.mul_sub M (K*Y),← Matrix.mul_assoc M K,h,Matrix.mul_sub (M*A),← hs]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_assoc]
  abel

theorem defectIdentities (D : DysonData P) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hN : 0 < N) (z w : ℂ) (hz : z.im ≠ 0) (hu : IsUnit (P.evaluate z X))
    (A T : InternalMatrix d) (ht : IsSolution D z w A T) :
    let G := mean (P.physicalResolvent z X)
    let H := mean (P.physicalResolvent w X)
    let Y := mean (P.physicalTwoResolvent z w X A)
    P.stability (D.M z) (D.M z) (G-D.M z) =
      D.M z * P.variance (G-D.M z) * (G-D.M z) + D.M z * mean (underOne P X z) ∧
    P.stability (D.M z) (D.M w) (Y-T) =
      D.M z*A*(H-D.M w) + D.M z*P.variance (G-D.M z)*Y +
      D.M z*P.variance Y*(H-D.M w) + D.M z*mean (underTwo P X z w A) := by
  have hi := P.physicalBlock_resolvent_identity z X hu
  have h1 := congrArg (physicalBlockMean (N:ℂ)⁻¹) hi
  rw [Matrix.sub_mul,physicalBlockMean_sub,physicalBlockMean_physicalLift_mul,
    physicalBlockMean_one N hN] at h1
  have hx := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp h1).symm)
  have h2 := two_resolvent_random_entry_identity (N:ℂ)⁻¹ (P.constant z) A _ _
    (P.physicalResolvent w X) (P.physicalTwoResolvent z w X A) hi rfl
  dsimp only [underOne,underTwo,mean,Pencil.physicalResolvent]
  simp only [physicalBlockMean_sub,physicalBlockMean_physicalLift_mul,← h2,hx]
  exact ⟨oneDefectAlgebra (P:=P) _ _ _ (dysonLeft D z hz),
    pairDefectAlgebra (P:=P) _ _ _ _ _ _ _ _ (dysonLeft D z hz) ht⟩

#print axioms defectIdentities
end PolynomialWigner.Paper45
