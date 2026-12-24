import PolynomialWigner.OperatorResolvent
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Finite matrices of bounded Hilbert-space operators act on the actual
Hilbert direct sum. The correspondence is a ring equivalence and sends
Hermitian operator matrices to selfadjoint bounded operators. -/
noncomputable section
open scoped BigOperators InnerProductSpace
namespace PolynomialWigner
namespace HilbertOperatorMatrix
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev SumSpace (n H : Type*) [Fintype n] [NormedAddCommGroup H] := PiLp 2 (fun _ : n => H)

instance hilbertSumComplete : CompleteSpace (SumSpace n H) :=
  (completeSpace_congr (e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : n => H)).toEquiv)
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : n => H)).isUniformEmbedding).2 inferInstance

def toOperator (A : Matrix n n (H →L[ℂ] H)) : SumSpace n H →L[ℂ] SumSpace n H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : n => H)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i => ∑j,(A i j).comp (ContinuousLinearMap.proj j)).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : n => H)).toContinuousLinearMap)

@[simp] theorem toOperator_apply (A : Matrix n n (H →L[ℂ] H)) (x : SumSpace n H) (i : n) :
    toOperator A x i=∑j,A i j (x j) := by
  simp [toOperator,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply]

def ofOperator (T : SumSpace n H →L[ℂ] SumSpace n H) : Matrix n n (H →L[ℂ] H) :=
  fun i j => (ContinuousLinearMap.proj i).comp
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : n => H)).toContinuousLinearMap.comp
      (T.comp ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : n => H)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single ℂ (fun _ : n => H) j))))

@[simp] theorem ofOperator_apply (T : SumSpace n H →L[ℂ] SumSpace n H) (i j : n) (x : H) :
    ofOperator T i j x=T ((WithLp.equiv 2 (n → H)).symm (Pi.single j x)) i := rfl

@[simp] theorem ofOperator_toOperator (A : Matrix n n (H →L[ℂ] H)) :
    ofOperator (toOperator A)=A := by
  ext i j x
  simp [ofOperator_apply,toOperator_apply,Pi.single_apply,apply_ite]

@[simp] theorem toOperator_ofOperator (T : SumSpace n H →L[ℂ] SumSpace n H) :
    toOperator (ofOperator T)=T := by
  ext x i
  simp only [toOperator_apply,ofOperator_apply]
  have he : (∑j,(WithLp.equiv 2 (n → H)).symm (Pi.single j (x j)))=x := by
    apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : n => H)).injective
    change (PiLp.continuousLinearEquiv 2 ℂ (fun _ : n => H)) (∑j,_) = _
    rw [map_sum]
    ext a
    simp [Pi.single_apply]
  calc
    _ = (PiLp.proj (𝕜 := ℂ) 2 (fun _ : n => H) i) (T
        (∑j,(WithLp.equiv 2 (n → H)).symm (Pi.single j (x j)))) := by
      simp only [map_sum]
      rfl
    _ = T x i := by rw [he]; rfl

@[simp] theorem toOperator_one :
    toOperator (1 : Matrix n n (H →L[ℂ] H))=1 := by
  ext x i
  simp [toOperator_apply,Matrix.one_apply,apply_ite,ite_apply]

@[simp] theorem toOperator_add (A B : Matrix n n (H →L[ℂ] H)) :
    toOperator (A+B)=toOperator A+toOperator B := by
  ext x i
  simp [toOperator_apply,Finset.sum_add_distrib]

@[simp] theorem toOperator_mul (A B : Matrix n n (H →L[ℂ] H)) :
    toOperator (A*B)=toOperator A*toOperator B := by
  ext x i
  simp only [toOperator_apply,ContinuousLinearMap.mul_apply,Matrix.mul_apply,
    ContinuousLinearMap.sum_apply,map_sum,Finset.sum_apply]
  rw [Finset.sum_comm]

/-- Actual finite operator matrices and operators on the Hilbert direct sum
are equivalent, including multiplication and inverse equations. -/
def ringEquiv : Matrix n n (H →L[ℂ] H) ≃+* (SumSpace n H →L[ℂ] SumSpace n H) where
  toFun := toOperator
  invFun := ofOperator
  left_inv := ofOperator_toOperator
  right_inv := toOperator_ofOperator
  map_mul' := toOperator_mul
  map_add' := toOperator_add

@[simp] theorem toOperator_smul (c : ℂ) (A : Matrix n n (H →L[ℂ] H)) :
    toOperator (c • A)=c • toOperator A := by
  ext x i
  simp [toOperator_apply,Finset.smul_sum]

/-- A Hermitian matrix of operators is selfadjoint on the genuine Hilbert
sum, rather than merely symmetric in its formal matrix entries. -/
theorem isSelfAdjoint_toOperator {A : Matrix n n (H →L[ℂ] H)} (hA : A.conjTranspose=A) :
    IsSelfAdjoint (toOperator A) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪toOperator A x,y⟫_ℂ=⟪x,toOperator A y⟫_ℂ
  simp only [PiLp.inner_apply,toOperator_apply,sum_inner,inner_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hij : star (A j i)=A i j := congrArg (fun B=>B i j) hA
  rw [←hij,ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.adjoint_inner_right (A j i) (x i) (y j)).symm

end HilbertOperatorMatrix
end PolynomialWigner
