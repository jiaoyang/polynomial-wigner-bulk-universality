import PolynomialWigner.GaussianLinearPencil
import PolynomialWigner.ScalarContractions
import PolynomialWigner.MicroscopicTraceNormalization

/-! Exact scalar-pencil contraction formulas before taking expectations. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1200000

def scalarPhysical {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) (InternalMatrix 0) := fun i j _ _=>R i j

@[simp] theorem scalarPhysical_mul {N : ℕ} (R S : Matrix (Fin N) (Fin N) ℂ) :
    scalarPhysical R*scalarPhysical S=scalarPhysical (R*S) := by
  ext i j a b
  simp [scalarPhysical,Matrix.mul_apply,Matrix.sum_apply]

@[simp] theorem scalarPhysical_transpose {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) :
    (scalarPhysical R).transpose=scalarPhysical R.transpose := rfl

@[simp] theorem scalarPhysical_trace {N : ℕ} (a : ℂ) (R : Matrix (Fin N) (Fin N) ℂ) :
    physicalScalarTrace a (scalarPhysical R)=a*Matrix.trace R := by
  simp [physicalScalarTrace_apply,physicalBlockMean,Matrix.trace,scalarPhysical,
    Matrix.smul_apply,Matrix.sum_apply,Matrix.diag_apply]

@[simp] theorem scalarPhysical_one {N : ℕ} : scalarPhysical (1 : Matrix (Fin N) (Fin N) ℂ)=1 := by
  ext i j a b
  have ha : a=0 := Subsingleton.elim (α:=Fin 1) _ _
  have hb : b=0 := Subsingleton.elim (α:=Fin 1) _ _
  by_cases hij : i=j <;> simp [scalarPhysical,Matrix.one_apply,ha,hb,hij]

@[simp] theorem scalarPhysical_neg {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) :
    scalarPhysical (-R) = -scalarPhysical R := rfl

@[simp] theorem gaussianLinearPencil_lift_K {N : ℕ} (r : Fin 1) :
    (physicalLift (gaussianLinearPencil.K r) : Matrix (Fin N) (Fin N) (InternalMatrix 0)) = -1 := by
  simp [physicalLift,gaussianLinearPencil,←Matrix.diagonal_neg,Matrix.diagonal_one]

@[simp] theorem physicalLift_distinguished_zero {N : ℕ} :
    (physicalLift (distinguished 0) : Matrix (Fin N) (Fin N) (InternalMatrix 0))=1 := by
  have h : distinguished 0=(1:InternalMatrix 0) := by
    ext a b
    have ha : a=0 := Subsingleton.elim (α:=Fin 1) _ _
    have hb : b=0 := Subsingleton.elim (α:=Fin 1) _ _
    simp [distinguished,Matrix.one_apply,ha,hb]
  simp [h,physicalLift]

theorem gaussianLinearPencil_physicalResolvent_eq {N : ℕ}
    (X : Fin 1 → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    gaussianLinearPencil.physicalResolvent z X=scalarPhysical (X 0-z•1)⁻¹ := by
  ext i j a b
  exact gaussianLinearPencil_physicalResolvent X z i j a b

@[simp] theorem gaussianLinearPencil_internalTrace {N : ℕ} (r : Fin 1)
    (R : Matrix (Fin N) (Fin N) ℂ) :
    gaussianLinearPencil.internalTraceMatrix r (scalarPhysical R) = -R := by
  ext i j
  simp [Pencil.internalTraceMatrix,physicalTraceMatrix,gaussianLinearPencil,
    Matrix.trace,Matrix.mul_apply,scalarPhysical,Matrix.one_apply,Matrix.diag_apply]

theorem gaussianLinearPencil_transpose_contraction {N : ℕ}
    (R : Matrix (Fin N) (Fin N) ℂ) :
    gaussianLinearPencil.scalarTransposeContraction (scalarPhysical R)=
      (N:ℂ)⁻¹^2*Matrix.trace (R.transpose*R) := by
  simp only [Pencil.scalarTransposeContraction,gaussianLinearPencil_lift_K,neg_one_mul,
    neg_mul,Matrix.mul_neg,Matrix.mul_one,Matrix.one_mul,neg_neg,scalarPhysical_transpose,scalarPhysical_mul,
    scalarPhysical_trace,Finset.univ_unique,Finset.sum_singleton]
  ring

theorem gaussianLinearPencil_interaction_contraction {N : ℕ} (β : Beta) (σ : ℂ)
    (R S : Matrix (Fin N) (Fin N) ℂ) :
    gaussianLinearPencil.scalarInteraction β σ (scalarPhysical R) (scalarPhysical S)=
      (2/(β.value*(N:ℂ)^3*σ))*Matrix.trace (R*(S*S)) := by
  simp [Pencil.scalarInteraction,Matrix.mul_assoc]

theorem gaussianLinearPencil_quadratic_contraction {N : ℕ} (ζ : ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) :
    quadraticDefect 1 (gaussianLinearPencil.constant ζ) (varianceMap gaussianLinearPencil.K)
      (physicalBlockMean (N:ℂ)⁻¹ (scalarPhysical R))=
      ((N:ℂ)⁻¹*Matrix.trace R)^2+ζ*((N:ℂ)⁻¹*Matrix.trace R)+1 := by
  simp [quadraticDefect,Pencil.constant,gaussianLinearPencil,varianceMap,distinguished,
    Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,
    physicalBlockMean,scalarPhysical,Matrix.sum_apply,Matrix.one_apply]
  ring

theorem unitary_sandwich_mul {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (f g : Fin N → ℂ) :
    ((U : Matrix (Fin N) (Fin N) ℂ)*Matrix.diagonal f*star (U : Matrix (Fin N) (Fin N) ℂ))*
      ((U : Matrix (Fin N) (Fin N) ℂ)*Matrix.diagonal g*star (U : Matrix (Fin N) (Fin N) ℂ))=
      (U : Matrix (Fin N) (Fin N) ℂ)*Matrix.diagonal (fun i=>f i*g i)*star (U : Matrix (Fin N) (Fin N) ℂ) := by
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (star (U : Matrix (Fin N) (Fin N) ℂ)) (U : Matrix (Fin N) (Fin N) ℂ),
    unitary.coe_star_mul_self,Matrix.one_mul,←Matrix.mul_assoc (Matrix.diagonal f),
    Matrix.diagonal_mul_diagonal]

theorem trace_unitary_sandwich {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (f : Fin N → ℂ) :
    Matrix.trace ((U : Matrix (Fin N) (Fin N) ℂ)*Matrix.diagonal f*star (U : Matrix (Fin N) (Fin N) ℂ))=
      ∑i,f i := by
  rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,unitary.coe_star_mul_self,Matrix.one_mul,Matrix.trace_diagonal]

/-- Products of ordinary Hermitian resolvents retain the same spectral basis. -/
theorem trace_hermitian_resolvent_product {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (z w : ℂ) (hz : z.im≠0) (hw : w.im≠0) :
    Matrix.trace ((H-z•1)⁻¹*((H-w•1)⁻¹*(H-w•1)⁻¹))=
      ∑i,((hH.eigenvalues i:ℂ)-z)⁻¹*((hH.eigenvalues i:ℂ)-w)⁻¹^2 := by
  rw [hermitian_resolvent_spectral H hH z hz,hermitian_resolvent_spectral H hH w hw,
    unitary_sandwich_mul,unitary_sandwich_mul,trace_unitary_sandwich]
  simp only [pow_two]

theorem trace_hermitian_resolvent_square {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (z : ℂ) (hz : z.im≠0) :
    Matrix.trace ((H-z•1)⁻¹*(H-z•1)⁻¹)=∑i,((hH.eigenvalues i:ℂ)-z)⁻¹^2 := by
  rw [hermitian_resolvent_spectral H hH z hz,unitary_sandwich_mul,trace_unitary_sandwich]
  simp only [pow_two]

end PolynomialWigner
