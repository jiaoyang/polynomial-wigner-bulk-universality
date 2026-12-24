import PolynomialWigner.FreePolynomialFactorization
import PolynomialWigner.PolynomialSchurData
import PolynomialWigner.BoundaryStability
import PolynomialWigner.MinimalPencilShift
import PolynomialWigner.StabilityCompactBounds

/-! The scalar normalization used at the start of Section 3 preserves the
actual polynomial Schur data. Its Dyson branch is translated in the spectral
parameter, while the variance and both stability operators are unchanged. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}

def scalarShiftPolynomial (p : NCPolynomial k) (c : ℝ) : NCPolynomial k :=
  p+algebraMap ℂ (NCPolynomial k) (c:ℂ)

@[simp] theorem constantTerm_scalarShiftPolynomial (p : NCPolynomial k) (c : ℝ) :
    constantTerm (scalarShiftPolynomial p c)=constantTerm p+(c:ℂ) := by
  simp [constantTerm,scalarShiftPolynomial]

@[simp] theorem evalMatrix_scalarShiftPolynomial {N : ℕ} (p : NCPolynomial k) (c : ℝ)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) :
    evalMatrix (scalarShiftPolynomial p c) X=evalMatrix p X+(c:ℂ) • 1 := by
  change (FreeAlgebra.lift ℂ X) (p+algebraMap ℂ (NCPolynomial k) (c:ℂ)) = _
  rw [map_add,AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
  rfl

 theorem SelfAdjointPolynomial.scalarShift {p : NCPolynomial k}
    (hp : SelfAdjointPolynomial p) (c : ℝ) : SelfAdjointPolynomial (scalarShiftPolynomial p c) := by
  intro N X hX
  rw [evalMatrix_scalarShiftPolynomial,Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul,hp N X hX]
  simp

 theorem RealCoefficients.scalarShift {p : NCPolynomial k}
    (hp : RealCoefficients p) (c : ℝ) : RealCoefficients (scalarShiftPolynomial p c) := by
  obtain ⟨q,rfl⟩ := hp
  refine ⟨q+algebraMap ℝ (FreeAlgebra ℝ (Fin k)) c,?_⟩
  simp [scalarShiftPolynomial,IsScalarTower.algebraMap_eq ℝ ℂ (NCPolynomial k)]

@[simp] theorem nonconstant_scalarShiftPolynomial_iff (p : NCPolynomial k) (c : ℝ) :
    Nonconstant (scalarShiftPolynomial p c) ↔ Nonconstant p := by
  simpa [scalarShiftPolynomial,map_neg] using nonconstant_sub_scalar_iff p (-(c:ℂ))

@[simp] theorem noncomposite_scalarShiftPolynomial_iff (p : NCPolynomial k) (c : ℝ) :
    Noncomposite (scalarShiftPolynomial p c) ↔ Noncomposite p := by
  simpa [scalarShiftPolynomial,map_neg] using noncomposite_sub_scalar_iff p (-(c:ℂ))

 theorem SelfAdjointPolynomial.constantTerm_real {p : NCPolynomial k}
    (hp : SelfAdjointPolynomial p) : ((constantTerm p).re:ℂ)=constantTerm p := by
  have hh := hp.coefficient_reverse ([] : List (Fin k))
  rw [←constantTerm_eq_freeCoefficients_nil] at hh
  have hi := congrArg Complex.im hh
  simp only [List.reverse_nil,←constantTerm_eq_freeCoefficients_nil,Complex.conj_im] at hi
  change (constantTerm p).im= -(constantTerm p).im at hi
  apply Complex.ext <;> simp
  linarith

/-- Exactly the article's normalization p-p(0)+1, with a real shift. -/
def normalizedPolynomial (p : NCPolynomial k) : NCPolynomial k :=
  scalarShiftPolynomial p (1-(constantTerm p).re)

 theorem normalizedPolynomial_eq {p : NCPolynomial k} (hp : SelfAdjointPolynomial p) :
    normalizedPolynomial p=p-algebraMap ℂ (NCPolynomial k) (constantTerm p)+1 := by
  simp only [normalizedPolynomial,scalarShiftPolynomial,Complex.ofReal_sub,
    Complex.ofReal_one,hp.constantTerm_real,map_sub,map_one]
  abel

@[simp] theorem constantTerm_normalizedPolynomial {p : NCPolynomial k}
    (hp : SelfAdjointPolynomial p) : constantTerm (normalizedPolynomial p)=1 := by
  simp only [normalizedPolynomial,constantTerm_scalarShiftPolynomial,
    Complex.ofReal_sub,Complex.ofReal_one,hp.constantTerm_real]
  ring

namespace Pencil
variable (L : Pencil k d)

def scalarShift (c : ℝ) : Pencil k d where
  K₀ := L.K₀+(c:ℂ) • distinguished d
  K := L.K
  hermitian₀ := by
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,L.hermitian₀,
      distinguished_hermitian.eq]
    simp
  hermitian := L.hermitian

@[simp] theorem scalarShift_K (c : ℝ) (r : Fin k) : (L.scalarShift c).K r=L.K r := rfl

@[simp] theorem scalarShift_constant (c : ℝ) (z : ℂ) :
    (L.scalarShift c).constant z=L.constant (z-c) := by
  unfold constant scalarShift
  simp only
  module

@[simp] theorem scalarShift_variance (c : ℝ) (R : InternalMatrix d) :
    (L.scalarShift c).variance R=L.variance R := rfl

@[simp] theorem scalarShift_stability (c : ℝ) (A B R : InternalMatrix d) :
    (L.scalarShift c).stability A B R=L.stability A B R := rfl

@[simp] theorem scalarShift_evaluate {N : ℕ} (c : ℝ) (z : ℂ)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) :
    (L.scalarShift c).evaluate z X=L.evaluate (z-c) X := by
  ext i j
  simp [evaluate]

 theorem scalarShift_realizes {p : NCPolynomial k} (hL : L.Realizes p) (c : ℝ) :
    (L.scalarShift c).Realizes (scalarShiftPolynomial p c) := by
  intro N X z hX hz
  obtain ⟨hd,he⟩ := hL N X (z-c) hX (by simpa using hz)
  rw [scalarShift_evaluate]
  refine ⟨hd,?_⟩
  intro i j
  rw [he,evalMatrix_scalarShiftPolynomial]
  have hh : evalMatrix p X-(z-(c:ℂ)) • 1=evalMatrix p X+(c:ℂ) • 1-z • 1 := by module
  rw [hh]

end Pencil

namespace DysonData
variable {L : Pencil k d} (D : DysonData L)

def scalarShift (c : ℝ) : DysonData (L.scalarShift c) where
  M := fun z=>D.M (z-c)
  invertible := fun z hz=>D.invertible (z-c) (by simpa using hz)
  dyson := fun z hz=>by simpa using D.dyson (z-c) (by simpa using hz)
  reflection := fun z=>by
    rw [show star z-(c:ℂ)=star (z-c) by simp,D.reflection]

@[simp] theorem scalarShift_M (c : ℝ) (z : ℂ) :
    (D.scalarShift c).M z=D.M (z-c) := rfl

end DysonData

 theorem ConditionR.scalarShift {L : Pencil k d} {D : DysonData L} {E : ℝ}
    (h : ConditionR D E) (c : ℝ) : ConditionR (D.scalarShift c) (E+c) := by
  obtain ⟨δ,C,hδ,hC,hb⟩ := h
  apply conditionR_of_matrix_and_stability_bounds (D.scalarShift c) (E+c) δ C hδ hC
  intro z hz hi
  have he : (z-(c:ℂ)).re-E=z.re-(E+c) := by simp <;> ring
  have hh := hb (z-c) (by simpa only [he] using hz) (by simpa using hi)
  exact ⟨hh.1,hh.2.2⟩

@[simp] theorem conditionR_scalarShift_iff {L : Pencil k d} (D : DysonData L) (E c : ℝ) :
    ConditionR (D.scalarShift c) (E+c) ↔ ConditionR D E := by
  constructor
  · rintro ⟨δ,C,hδ,hC,hb⟩
    apply conditionR_of_matrix_and_stability_bounds D E δ C hδ hC
    intro z hz hi
    have he : (z+(c:ℂ)).re-(E+c)=z.re-E := by simp <;> ring
    have hh := hb (z+c) (by simpa only [he] using hz) (by simpa using hi)
    simpa only [DysonData.scalarShift_M,add_sub_cancel_right,Pencil.scalarShift_stability]
      using And.intro hh.1 hh.2.2
  · exact fun h=>h.scalarShift c

@[simp] theorem conditionS_scalarShift_iff (L : Pencil k d) (b : BoundaryData d) (c : ℝ) :
    ConditionS (L.scalarShift c) b ↔ ConditionS L b := Iff.rfl

@[simp] theorem normalizedIrreducible_scalarShift_iff (L : Pencil k d) (E c : ℝ) :
    NormalizedIrreducible (L.scalarShift c) (E+c) ↔ NormalizedIrreducible L E := by
  simp only [NormalizedIrreducible,Pencil.scalarShift_constant,Pencil.scalarShift_K,
    Complex.ofReal_add,add_sub_cancel_right]

 theorem RegularAt.scalarShift {L : Pencil k d} {D : DysonData L} {E : ℝ}
    {b : BoundaryData d} (h : RegularAt D E b) (c : ℝ) :
    RegularAt (D.scalarShift c) (E+c) b := by
  refine ⟨h.1.scalarShift c,h.2.1,?_⟩
  have he : (fun η : ℝ=>(D.scalarShift c).M ((E+c:ℝ)+ (η:ℂ)*Complex.I))=
      fun η : ℝ=>D.M ((E:ℂ)+(η:ℂ)*Complex.I) := by
    funext η
    simp only [DysonData.scalarShift_M,Complex.ofReal_add]
    ring
  rw [he]
  exact h.2.2

@[simp] theorem regularAt_scalarShift_iff {L : Pencil k d} (D : DysonData L)
    (E c : ℝ) (b : BoundaryData d) :
    RegularAt (D.scalarShift c) (E+c) b ↔ RegularAt D E b := by
  constructor
  · intro h
    refine ⟨(conditionR_scalarShift_iff D E c).mp h.1,h.2.1,?_⟩
    have he : (fun η : ℝ=>(D.scalarShift c).M ((E+c:ℝ)+(η:ℂ)*Complex.I))=
        fun η : ℝ=>D.M ((E:ℂ)+(η:ℂ)*Complex.I) := by
      funext η
      simp only [DysonData.scalarShift_M,Complex.ofReal_add]
      ring
    have hb := h.2.2
    rwa [he] at hb
  · exact fun h=>h.scalarShift c

 theorem normalizedPolynomial_properties {p : NCPolynomial k} (hp : SelfAdjointPolynomial p) :
    constantTerm (normalizedPolynomial p)=1 ∧ SelfAdjointPolynomial (normalizedPolynomial p) ∧
    (Nonconstant (normalizedPolynomial p) ↔ Nonconstant p) ∧
    (Noncomposite (normalizedPolynomial p) ↔ Noncomposite p) ∧
    (RealCoefficients p → RealCoefficients (normalizedPolynomial p)) := by
  exact ⟨constantTerm_normalizedPolynomial hp,hp.scalarShift _,
    nonconstant_scalarShiftPolynomial_iff p _,noncomposite_scalarShiftPolynomial_iff p _,
    fun hr=>hr.scalarShift _⟩

namespace Pencil
variable {κ : Type*} [Fintype κ]
variable (L : Pencil k (Fintype.card κ))

@[simp] theorem scalarShift_schurAuxiliaryPolynomial (c : ℝ) :
    (L.scalarShift c).schurAuxiliaryPolynomial=L.schurAuxiliaryPolynomial := by
  ext i j
  simp [schurAuxiliaryPolynomial,affinePolynomialMatrix_apply,schurAuxiliaryConstant,
    schurAuxiliaryCoefficient,schurIndexedConstant,schurIndexedCoefficient,
    scalarShift,Matrix.toBlocks₂₂,distinguished,distinguishedIndexEquiv]

@[simp] theorem scalarShift_schurRowPolynomial (c : ℝ) :
    (L.scalarShift c).schurRowPolynomial=L.schurRowPolynomial := by
  ext i j
  cases i
  simp [schurRowPolynomial,schurPolynomialMatrix,affinePolynomialMatrix_apply,
    schurIndexedConstant,schurIndexedCoefficient,scalarShift,Matrix.toBlocks₁₂,
    distinguished,distinguishedIndexEquiv]

@[simp] theorem scalarShift_schurColumnPolynomial (c : ℝ) :
    (L.scalarShift c).schurColumnPolynomial=L.schurColumnPolynomial := by
  ext i j
  cases j
  simp [schurColumnPolynomial,schurPolynomialMatrix,affinePolynomialMatrix_apply,
    schurIndexedConstant,schurIndexedCoefficient,scalarShift,Matrix.toBlocks₂₁,
    distinguished,distinguishedIndexEquiv]

@[simp] theorem scalarShift_schurDiagonalPolynomial (c : ℝ) :
    (L.scalarShift c).schurDiagonalPolynomial=
      L.schurDiagonalPolynomial+algebraMap ℂ (NCPolynomial k) (c:ℂ) := by
  simp only [schurDiagonalPolynomial,schurPolynomialMatrix,affinePolynomialMatrix_apply,
    schurIndexedConstant,schurIndexedCoefficient,scalarShift,Matrix.submatrix_apply,
    Matrix.add_apply,Matrix.smul_apply,
    show distinguishedIndexEquiv κ (Sum.inl ())=0 from rfl,
    distinguished,and_self,ite_true,smul_eq_mul,mul_one]
  change (L.K₀ 0 0+(c:ℂ)) • (1:NCPolynomial k)-
    (∑r,L.K r 0 0 • FreeAlgebra.ι ℂ r)=
      (L.K₀ 0 0 • (1:NCPolynomial k)-(∑r,L.K r 0 0 • FreeAlgebra.ι ℂ r))+
        algebraMap ℂ (NCPolynomial k) (c:ℂ)
  rw [add_smul,Algebra.algebraMap_eq_smul_one]
  abel

namespace PolynomialSchurRealization
variable [DecidableEq κ]
variable {L} {p : NCPolynomial k} (S : L.PolynomialSchurRealization p)

/-- The auxiliary polynomial inverse is literally unchanged by normalization. -/
def scalarShift (c : ℝ) : (L.scalarShift c).PolynomialSchurRealization (scalarShiftPolynomial p c) where
  inversePolynomial := S.inversePolynomial
  auxiliary_mul_inverse := by simpa using S.auxiliary_mul_inverse
  inverse_mul_auxiliary := by simpa using S.inverse_mul_auxiliary
  schur := by
    simp only [Pencil.scalarShift_schurDiagonalPolynomial,Pencil.scalarShift_schurRowPolynomial,
      Pencil.scalarShift_schurColumnPolynomial,scalarShiftPolynomial]
    rw [show L.schurDiagonalPolynomial+algebraMap ℂ (NCPolynomial k) (c:ℂ)-
      (L.schurRowPolynomial*S.inversePolynomial*L.schurColumnPolynomial) () ()=
      (L.schurDiagonalPolynomial-(L.schurRowPolynomial*S.inversePolynomial*L.schurColumnPolynomial) () ())+
        algebraMap ℂ (NCPolynomial k) (c:ℂ) by abel,S.schur]

end PolynomialSchurRealization
end Pencil
end PolynomialWigner
