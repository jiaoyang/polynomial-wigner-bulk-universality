import PolynomialWigner.OperatorSchur
import PolynomialWigner.Schur
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The explicit Schur-coordinate similarity in Section 2.1.  The reference
Schur complement is normalized to one; no minimality assumption is used. -/
noncomputable section
open Matrix
namespace PolynomialWigner
variable {m n : Type*} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- The complementary projection `I-JK⁻¹` at a normalized reference level. -/
def schurReferenceProjection (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ) : Matrix (m⊕n) (m⊕n) ℂ :=
  1-schurProjection*(Matrix.fromBlocks A B C D)⁻¹

/-- The actual range parametrization `y ↦ (B Q y,y)`. -/
def schurRangeLift (B : Matrix m n ℂ) (Q : Matrix n n ℂ) : Matrix (m⊕n) n ℂ :=
  Matrix.fromRows (B*Q) 1

/-- Extraction of the auxiliary coordinates. -/
def schurAuxiliaryReadout : Matrix n (m⊕n) ℂ := Matrix.fromCols 0 1

 theorem schur_reference_inverse (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (hDQ : D*Q=1) (hQD : Q*D=1) (hS : A-B*Q*C=1) :
    (Matrix.fromBlocks A B C D)⁻¹=operatorSchurInverse B C Q 1 := by
  apply Matrix.inv_eq_right_inv
  exact (operatorSchurInverse_two_sided A B C D Q 1 hDQ hQD
    (by simpa only [Matrix.mul_one] using hS) (by simpa only [Matrix.one_mul] using hS)).1

 theorem schurReferenceProjection_blocks (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (hDQ : D*Q=1) (hQD : Q*D=1) (hS : A-B*Q*C=1) :
    schurReferenceProjection A B C D=Matrix.fromBlocks 0 (B*Q) 0 1 := by
  rw [schurReferenceProjection,schur_reference_inverse A B C D Q hDQ hQD hS,
    operatorSchurInverse_blocks]
  simp only [schurProjection,Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
  ext (i|i) (j|j) <;> simp [Matrix.fromBlocks,Matrix.one_apply]

@[simp] theorem schurAuxiliaryReadout_mul_rangeLift (B : Matrix m n ℂ) (Q : Matrix n n ℂ) :
    (schurAuxiliaryReadout (m:=m) (n:=n))*schurRangeLift B Q=1 := by
  simp [schurAuxiliaryReadout,schurRangeLift,Matrix.fromCols_mul_fromRows]

 theorem schurRangeLift_readout (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (hDQ : D*Q=1) (hQD : Q*D=1) (hS : A-B*Q*C=1) :
    schurRangeLift B Q*schurAuxiliaryReadout=schurReferenceProjection A B C D := by
  rw [schurReferenceProjection_blocks A B C D Q hDQ hQD hS]
  simp only [schurRangeLift,schurAuxiliaryReadout,Matrix.fromRows_mul_fromCols,Matrix.mul_zero,Matrix.mul_one]

 theorem schurReferenceProjection_mul_rangeLift (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (hDQ : D*Q=1) (hQD : Q*D=1) (hS : A-B*Q*C=1) :
    schurReferenceProjection A B C D*schurRangeLift B Q=schurRangeLift B Q := by
  rw [←schurRangeLift_readout A B C D Q hDQ hQD hS,Matrix.mul_assoc,
    schurAuxiliaryReadout_mul_rangeLift,Matrix.mul_one]

 theorem schurReferenceProjection_idempotent (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (hDQ : D*Q=1) (hQD : Q*D=1) (hS : A-B*Q*C=1) :
    schurReferenceProjection A B C D*schurReferenceProjection A B C D=
      schurReferenceProjection A B C D := by
  conv_lhs => rhs; rw [←schurRangeLift_readout A B C D Q hDQ hQD hS]
  rw [←Matrix.mul_assoc,schurReferenceProjection_mul_rangeLift A B C D Q hDQ hQD hS,
    schurRangeLift_readout A B C D Q hDQ hQD hS]

 theorem schur_inverse_mul_rangeLift (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (hDQ : D*Q=1) (hQD : Q*D=1) (hS : A-B*Q*C=1) :
    (Matrix.fromBlocks A B C D)⁻¹*schurRangeLift B Q=Matrix.fromRows 0 Q := by
  rw [schur_reference_inverse A B C D Q hDQ hQD hS,operatorSchurInverse_blocks]
  simp only [schurRangeLift,Matrix.fromBlocks_mul_fromRows,Matrix.one_mul,Matrix.mul_one,
    Matrix.neg_mul,neg_add_cancel]
  simp [Matrix.mul_assoc]

/-- The projected coefficient intertwines with the literal auxiliary coefficient. -/
 theorem schur_projected_coefficient_intertwines (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (hDQ : D*Q=1) (hQD : Q*D=1) (hS : A-B*Q*C=1)
    (Kr : Matrix (m⊕n) (m⊕n) ℂ) :
    (schurReferenceProjection A B C D*Kr*(Matrix.fromBlocks A B C D)⁻¹*
      schurReferenceProjection A B C D)*schurRangeLift B Q=
        schurRangeLift B Q*(Kr.toBlocks₂₂*Q) := by
  rw [Matrix.mul_assoc,schurReferenceProjection_mul_rangeLift A B C D Q hDQ hQD hS,
    Matrix.mul_assoc,schur_inverse_mul_rangeLift A B C D Q hDQ hQD hS,
    ←schurRangeLift_readout A B C D Q hDQ hQD hS]
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  congr 1
  rw [←Matrix.fromBlocks_toBlocks Kr]
  simp [schurAuxiliaryReadout,Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows,Matrix.fromBlocks_mul_fromRows]


/-- The image of the complementary projection, as an actual vector subspace. -/
abbrev SchurProjectedRange (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ) :=
  LinearMap.range (schurReferenceProjection A B C D).mulVecLin

/-- The explicit linear equivalence onto `ran (I-JK⁻¹)`. Its inverse simply
reads the auxiliary coordinates. -/
def schurRangeEquiv (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (hDQ : D*Q=1) (hQD : Q*D=1) (hS : A-B*Q*C=1) :
    (n→ℂ) ≃ₗ[ℂ] SchurProjectedRange A B C D where
  toFun y := ⟨schurRangeLift B Q*ᵥy,⟨schurRangeLift B Q*ᵥy,by
    change schurReferenceProjection A B C D*ᵥ(schurRangeLift B Q*ᵥy)=_
    rw [Matrix.mulVec_mulVec,schurReferenceProjection_mul_rangeLift A B C D Q hDQ hQD hS]⟩⟩
  invFun x := (schurAuxiliaryReadout (m:=m) (n:=n))*ᵥx.val
  map_add' x y := by apply Subtype.ext; exact Matrix.mulVec_add _ _ _
  map_smul' c x := by apply Subtype.ext; exact Matrix.mulVec_smul _ _ _
  left_inv y := by
    change schurAuxiliaryReadout*ᵥ(schurRangeLift B Q*ᵥy)=y
    rw [Matrix.mulVec_mulVec,schurAuxiliaryReadout_mul_rangeLift,Matrix.one_mulVec]
  right_inv x := by
    apply Subtype.ext
    change schurRangeLift B Q*ᵥ(schurAuxiliaryReadout*ᵥx.val)=x.val
    rw [Matrix.mulVec_mulVec,schurRangeLift_readout A B C D Q hDQ hQD hS]
    obtain ⟨v,hv⟩ := x.property
    change schurReferenceProjection A B C D*ᵥv=x.val at hv
    rw [←hv,Matrix.mulVec_mulVec,schurReferenceProjection_idempotent A B C D Q hDQ hQD hS]

@[simp] theorem schurRangeEquiv_apply (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (hDQ : D*Q=1) (hQD : Q*D=1) (hS : A-B*Q*C=1) (y : n→ℂ) :
    (schurRangeEquiv A B C D Q hDQ hQD hS y : (m⊕n)→ℂ)=
      Sum.elim ((B*Q)*ᵥy) y := by
  change (Matrix.fromRows (B*Q) 1)*ᵥy=_
  rw [Matrix.fromRows_mulVec,Matrix.one_mulVec]

@[simp] theorem schurRangeEquiv_symm_apply (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (hDQ : D*Q=1) (hQD : Q*D=1) (hS : A-B*Q*C=1)
    (x : SchurProjectedRange A B C D) (j : n) :
    (schurRangeEquiv A B C D Q hDQ hQD hS).symm x j=x.val (Sum.inr j) := by
  change ((Matrix.fromCols 0 1)*ᵥx.val) j=_
  simp [Matrix.mulVec,dotProduct,Matrix.fromCols,Fintype.sum_sum_type,Matrix.one_apply]

/-- The concrete projected operator, restricted to the image of the projection. -/
def schurProjectedAction (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ) (Kr : Matrix (m⊕n) (m⊕n) ℂ) :
    Module.End ℂ (SchurProjectedRange A B C D) :=
  ((schurReferenceProjection A B C D*Kr*(Matrix.fromBlocks A B C D)⁻¹*
    schurReferenceProjection A B C D).mulVecLin).restrict (by
      intro x _
      refine ⟨(Kr*(Matrix.fromBlocks A B C D)⁻¹*schurReferenceProjection A B C D)*ᵥx,?_⟩
      simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Matrix.mul_assoc])

/-- Literal similarity of the restriction of `π Kr K⁻¹ π` to `Dr Q`,
with the parametrization written out by `schurRangeEquiv_apply`. -/
theorem schurProjectedAction_similarity (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (hDQ : D*Q=1) (hQD : Q*D=1) (hS : A-B*Q*C=1)
    (Kr : Matrix (m⊕n) (m⊕n) ℂ) (y : n→ℂ) :
    schurProjectedAction A B C D Kr (schurRangeEquiv A B C D Q hDQ hQD hS y)=
      schurRangeEquiv A B C D Q hDQ hQD hS ((Kr.toBlocks₂₂*Q)*ᵥy) := by
  apply Subtype.ext
  change (schurReferenceProjection A B C D*Kr*(Matrix.fromBlocks A B C D)⁻¹*
    schurReferenceProjection A B C D)*ᵥ(schurRangeLift B Q*ᵥy)=
      schurRangeLift B Q*ᵥ((Kr.toBlocks₂₂*Q)*ᵥy)
  rw [Matrix.mulVec_mulVec,schur_projected_coefficient_intertwines A B C D Q hDQ hQD hS,
    Matrix.mulVec_mulVec]


/-- Equality of conjugated endomorphisms, expressing the same similarity
without any choice of a basis for the projected subspace. -/
theorem schurProjectedAction_conjugate (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (hDQ : D*Q=1) (hQD : Q*D=1) (hS : A-B*Q*C=1)
    (Kr : Matrix (m⊕n) (m⊕n) ℂ) :
    (schurRangeEquiv A B C D Q hDQ hQD hS).symm.toLinearMap ∘ₗ
      (schurProjectedAction A B C D Kr ∘ₗ
        (schurRangeEquiv A B C D Q hDQ hQD hS).toLinearMap)=
          (Kr.toBlocks₂₂*Q).mulVecLin := by
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,Matrix.mulVecLin_apply]
  rw [schurProjectedAction_similarity A B C D Q hDQ hQD hS,
    LinearEquiv.symm_apply_apply]

/-- Section 2.1 in the literal self-adjoint Schur notation: the auxiliary
inverse is the actual matrix inverse, and the parametrization is
`y ↦ (b* D⁻¹ y,y)`. The coefficient family is arbitrary. -/
theorem exists_schur_projected_similarity (A : Matrix m m ℂ) (b : Matrix n m ℂ)
    (D : Matrix n n ℂ) (hD : D.det≠0) (hS : schurComplement A b D=1) :
    ∃e : (n→ℂ) ≃ₗ[ℂ] SchurProjectedRange A b.conjTranspose b D,
      (∀y,(e y : (m⊕n)→ℂ)=Sum.elim ((b.conjTranspose*D⁻¹)*ᵥy) y) ∧
      (∀x j,e.symm x j=x.val (Sum.inr j)) ∧
      ∀Kr : Matrix (m⊕n) (m⊕n) ℂ,
        e.symm.toLinearMap ∘ₗ (schurProjectedAction A b.conjTranspose b D Kr ∘ₗ
          e.toLinearMap)=(Kr.toBlocks₂₂*D⁻¹).mulVecLin := by
  have hDQ := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD)
  have hQD := Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hD)
  change A-b.conjTranspose*D⁻¹*b=1 at hS
  refine ⟨schurRangeEquiv A b.conjTranspose b D D⁻¹ hDQ hQD hS,?_,?_,?_⟩
  · exact schurRangeEquiv_apply A b.conjTranspose b D D⁻¹ hDQ hQD hS
  · exact schurRangeEquiv_symm_apply A b.conjTranspose b D D⁻¹ hDQ hQD hS
  · exact schurProjectedAction_conjugate A b.conjTranspose b D D⁻¹ hDQ hQD hS

end PolynomialWigner
