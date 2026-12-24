import PolynomialWigner.SchurProjectedSimilarity
import PolynomialWigner.Nilpotent

/-! Joint nilpotency passes from the actual projected reference coefficients
to both orders of auxiliary normalization via the explicit Schur similarity. -/
noncomputable section
namespace PolynomialWigner
open Matrix
variable {m n ι : Type*} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

 theorem schurProjectedAction_word (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (hDQ : D*Q=1) (hQD : Q*D=1) (hS : A-B*Q*C=1)
    (K : ι→Matrix (m⊕n) (m⊕n) ℂ) (w : List ι) (y : n→ℂ) :
    wordProduct (fun r=>schurProjectedAction A B C D (K r)) w
      (schurRangeEquiv A B C D Q hDQ hQD hS y)=
        schurRangeEquiv A B C D Q hDQ hQD hS
          (wordProduct (fun r=>(K r).toBlocks₂₂*Q) w*ᵥy) := by
  induction w with
  | nil => simp [wordProduct]
  | cons r w ih =>
    simp only [wordProduct,List.map_cons,List.prod_cons,Module.End.mul_apply] at ih ⊢
    rw [ih,schurProjectedAction_similarity A B C D Q hDQ hQD hS,Matrix.mulVec_mulVec]

 theorem schur_projected_nilpotency_auxiliary_right (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (hDQ : D*Q=1) (hQD : Q*D=1) (hS : A-B*Q*C=1)
    (K : ι→Matrix (m⊕n) (m⊕n) ℂ) (ν : ℕ)
    (hν : JointlyNilpotentAt (fun r=>schurProjectedAction A B C D (K r)) ν) :
    JointlyNilpotentAt (fun r=>(K r).toBlocks₂₂*Q) ν := by
  intro w hw
  have hz (y : n→ℂ) : wordProduct (fun r=>(K r).toBlocks₂₂*Q) w*ᵥy=0 := by
    apply (schurRangeEquiv A B C D Q hDQ hQD hS).injective
    rw [map_zero]
    have he := schurProjectedAction_word A B C D Q hDQ hQD hS K w y
    rw [hν w hw,LinearMap.zero_apply] at he
    exact he.symm
  ext i j
  have hh := congrFun (hz (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one,Pi.zero_apply,Matrix.zero_apply] using hh

/-- The two auxiliary normalizations are themselves simultaneously similar. -/
 theorem schur_auxiliary_word_reverse_normalization (D Q : Matrix n n ℂ)
    (hQD : Q*D=1) (A : ι→Matrix n n ℂ) (w : List ι) :
    wordProduct (fun r=>Q*A r) w=Q*wordProduct (fun r=>A r*Q) w*D := by
  induction w with
  | nil => simpa only [wordProduct,List.map_nil,List.prod_nil,Matrix.mul_one] using hQD.symm
  | cons r w ih =>
    simp only [wordProduct,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]
    simp only [Matrix.mul_assoc]

/-- The final normalized family in Section 2.1 is jointly nilpotent. -/
 theorem schur_projected_nilpotency_auxiliary_left (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (hDQ : D*Q=1) (hQD : Q*D=1) (hS : A-B*Q*C=1)
    (K : ι→Matrix (m⊕n) (m⊕n) ℂ) (ν : ℕ)
    (hν : JointlyNilpotentAt (fun r=>schurProjectedAction A B C D (K r)) ν) :
    JointlyNilpotentAt (fun r=>Q*(K r).toBlocks₂₂) ν := by
  have hr := schur_projected_nilpotency_auxiliary_right A B C D Q hDQ hQD hS K ν hν
  intro w hw
  rw [schur_auxiliary_word_reverse_normalization D Q hQD,
    hr w hw,Matrix.mul_zero,Matrix.zero_mul]

end PolynomialWigner
