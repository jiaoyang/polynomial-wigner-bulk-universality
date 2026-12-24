import PolynomialWigner.ProfileDysonQuadratic
import PolynomialWigner.DysonImaginaryIdentity
import PolynomialWigner.FockPositivity

/-! The actual diagonal-variance profile is a positive covariance map when its
variances are nonnegative. Its exact Dyson Ward identity gives the positive-cone
barrier used to identify the regularized profile branch. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
namespace PolynomialWigner
variable {k d N : ℕ}

 theorem matrix_posSemidef_finset_sum {α : Type*} (s : Finset α)
    (A : α → InternalMatrix d) (hA : ∀a∈s,(A a).PosSemidef) :
    (∑a∈s,A a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero (n:=Fin (d+1)) (R:=ℂ))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self _ _)).add
      (ih (fun b hb => hA b (Finset.mem_insert_of_mem hb)))

 theorem inverse_imaginary_identity (A M : InternalMatrix d) (hM : M*A=1) :
    hermitianImag M=M*(-hermitianImag A)*M.conjTranspose := by
  have hstar : A.conjTranspose*M.conjTranspose=1 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose hM
  have h := inverse_difference A A.conjTranspose M M.conjTranspose hM hstar
  calc
    hermitianImag M=(2*Complex.I)⁻¹ • (M*(A.conjTranspose-A)*M.conjTranspose) :=
      congrArg (fun T => (2*Complex.I)⁻¹ • T) h
    _ = _ := by
      simp only [hermitianImag,mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul]
      module

namespace Pencil
variable (L : Pencil k d)

/-- The formula with visibly nonnegative diagonal and off-diagonal weights. -/
theorem profileVariance_positive_formula (v : Fin k→Fin (N+1)→ℝ)
    (R : Fin (N+1)→InternalMatrix d) (i : Fin (N+1)) :
    L.profileVariance v R i = (((N+1 : ℕ) : ℂ)⁻¹) •
      ∑r,∑j, ((if j=i then v r i else 1 : ℝ) : ℂ) • (L.K r*R j*L.K r) := by
  have he (r : Fin k) :
      (∑j : Fin (N+1), ((if j=i then v r i else 1 : ℝ) : ℂ) • (L.K r*R j*L.K r)) =
      (∑j,L.K r*R j*L.K r)+((v r i-1 : ℝ) : ℂ) • (L.K r*R i*L.K r) := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hh : (∑j ∈ Finset.univ.erase i,
        ((if j=i then v r i else 1 : ℝ) : ℂ) • (L.K r*R j*L.K r)) =
        ∑j ∈ Finset.univ.erase i,L.K r*R j*L.K r := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [if_neg (Finset.ne_of_mem_erase hj),Complex.ofReal_one,one_smul]
    rw [hh]
    rw [←Finset.sum_erase_add Finset.univ (fun j=>L.K r*R j*L.K r) (Finset.mem_univ i)]
    simp only [if_pos rfl,if_true,Complex.ofReal_sub,Complex.ofReal_one]
    module
  simp_rw [he]
  simp only [profileVariance,variance,blockVectorMean,diagonalProfileCorrection,
    mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul,Finset.smul_sum,
    Finset.sum_add_distrib,smul_add]

 theorem profileVariance_posSemidef (v : Fin k→Fin (N+1)→ℝ)
    (hv : ∀r i,0≤v r i) (R : Fin (N+1)→InternalMatrix d)
    (hR : ∀i,(R i).PosSemidef) (i : Fin (N+1)) :
    (L.profileVariance v R i).PosSemidef := by
  rw [L.profileVariance_positive_formula]
  have hp : (∑r : Fin k,∑j : Fin (N+1),
      ((if j=i then v r i else 1 : ℝ) : ℂ) • (L.K r*R j*L.K r)).PosSemidef := by
    apply matrix_posSemidef_finset_sum
    intro r _
    apply matrix_posSemidef_finset_sum
    intro j _
    apply Fock.posSemidef_real_smul
    · simpa only [L.hermitian r] using (hR j).mul_mul_conjTranspose_same (L.K r)
    · split_ifs
      · exact hv r i
      · norm_num
  convert Fock.posSemidef_real_smul hp (show 0≤(((N+1 : ℕ) : ℝ)⁻¹) by positivity) using 1
  simp

 theorem profileVariance_conjTranspose (v : Fin k→Fin (N+1)→ℝ)
    (R : Fin (N+1)→InternalMatrix d) (i : Fin (N+1)) :
    (L.profileVariance v R i).conjTranspose = L.profileVariance v (fun j=>(R j).conjTranspose) i := by
  simp only [profileVariance,variance,blockVectorMean,diagonalProfileCorrection,
    Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,
    Matrix.conjTranspose_mul,L.hermitian,star_inv,star_natCast,
    Complex.star_def,Complex.conj_ofReal,map_inv₀,map_natCast,mul_assoc]

 theorem profileVariance_hermitianImag (v : Fin k→Fin (N+1)→ℝ)
    (R : Fin (N+1)→InternalMatrix d) (i : Fin (N+1)) :
    hermitianImag (L.profileVariance v R i)=
      L.profileVariance v (fun j=>hermitianImag (R j)) i := by
  have h := congrFun ((L.profileVarianceLM v).map_smul (2*Complex.I)⁻¹
    (R-(fun j=>(R j).conjTranspose))) i
  rw [map_sub] at h
  simpa only [profileVarianceLM_apply,Pi.sub_apply,Pi.smul_apply,RingHom.id_apply,
    hermitianImag,L.profileVariance_conjTranspose] using h.symm

 theorem profileDyson_imaginary_identity (v : Fin k→Fin (N+1)→ℝ)
    (A : InternalMatrix d) (R : Fin (N+1)→InternalMatrix d)
    (hR : ∀i,R i*(A-L.profileVariance v R i)=1) (i : Fin (N+1)) :
    hermitianImag (R i)=R i*(-hermitianImag A+
      L.profileVariance v (fun j=>hermitianImag (R j)) i)*(R i).conjTranspose := by
  rw [inverse_imaginary_identity _ _ (hR i)]
  have he : -hermitianImag (A-L.profileVariance v R i)=
      -hermitianImag A+L.profileVariance v (fun j=>hermitianImag (R j)) i := by
    rw [←L.profileVariance_hermitianImag]
    simp only [hermitianImag,Matrix.conjTranspose_sub]
    module
  rw [he]

 theorem profileDyson_imaginary_posDef (v : Fin k→Fin (N+1)→ℝ)
    (hv : ∀r i,0≤v r i) (A : InternalMatrix d)
    (hA : (-hermitianImag A).PosDef) (R : Fin (N+1)→InternalMatrix d)
    (hR : ∀i,R i*(A-L.profileVariance v R i)=1)
    (hP : ∀i,(hermitianImag (R i)).PosSemidef) (i : Fin (N+1)) :
    (hermitianImag (R i)).PosDef := by
  rw [L.profileDyson_imaginary_identity v A R hR i]
  apply (hA.add_posSemidef (L.profileVariance_posSemidef v hv _ hP i)).mul_mul_conjTranspose_same
  apply Matrix.vecMul_injective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have h := congrArg Matrix.det (hR i)
  rw [Matrix.det_mul,Matrix.det_one] at h
  apply isUnit_iff_ne_zero.mpr
  intro he
  rw [he,zero_mul] at h
  exact zero_ne_one h

end Pencil
end PolynomialWigner
