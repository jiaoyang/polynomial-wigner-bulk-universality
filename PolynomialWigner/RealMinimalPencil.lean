import PolynomialWigner.RealWordCoefficients
import PolynomialWigner.RealDescriptorCoordinates
import PolynomialWigner.MinimalSchurDecomposition

/-! Real coefficients for the same canonical minimal polynomial pencil.
The actual auxiliary basis is chosen from projected reachable words, so all
existing minimality, irreducibility, and Fock constructions apply unchanged. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The indexed constant and coefficient matrices are real in the projected
word basis. -/
theorem polynomialMinimal_indexed_coefficients_real (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hreal : RealCoefficients p)
    (b₀ : PolynomialMinimalState p) (hN : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (hB : ∀i,∃w,B i=descriptorProjectedWord (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb w) :
    (∀i j,star (minimalIndexedConstant p b₀ hb hr B i j)=minimalIndexedConstant p b₀ hb hr B i j) ∧
    (∀r i j,star (minimalIndexedCoefficient p b₀ hb hr B r i j)=minimalIndexedCoefficient p b₀ hb hr B r i j) := by
  have h := descriptorProjectedWordBasis_matrices_real (polynomialReciprocalTuple p) b₀
    (polynomialReciprocalOutput p) hb hr hs
    (polynomial_reciprocal_word_real p hreal b₀ hN hb hs hp) B hB
  refine ⟨?_,h.2⟩
  intro i j
  simp only [minimalIndexedConstant,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    star_add,star_mul,star_sub,star_one,h.1,hreal.coefficient_real,firstCoordinateProjection]
  split_ifs <;> simp

/-- The physical first-coordinate reindexing preserves reality. -/
theorem polynomialMinimalPencil_coefficients_real (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hreal : RealCoefficients p)
    (b₀ : PolynomialMinimalState p) (hN : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (hB : ∀i,∃w,B i=descriptorProjectedWord (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb w) :
    let P := polynomialMinimalPencil p hp b₀ hb hr hs B
    (∀i j,star (P.K₀ i j)=P.K₀ i j) ∧ (∀r i j,star (P.K r i j)=P.K r i j) := by
  have h := polynomialMinimal_indexed_coefficients_real p hp hreal b₀ hN hb hr hs B hB
  exact ⟨fun i j=>h.1 _ _,fun r i j=>h.2 r _ _⟩

/-- An actual real auxiliary basis exists for every normalized minimal
reciprocal descriptor of a real self-adjoint polynomial. -/
theorem exists_real_polynomialMinimalPencil_basis (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hreal : RealCoefficients p)
    (b₀ : PolynomialMinimalState p) (hN : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀))) :
    ∃ (B : Basis (Fin (Module.finrank ℂ (LinearMap.ker (polynomialReciprocalOutput p)))) ℂ
      (LinearMap.ker (polynomialReciprocalOutput p))),
      (∀i,∃w,B i=descriptorProjectedWord (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb w) ∧
      (∀i j,star ((polynomialMinimalPencil p hp b₀ hb hr hs B).K₀ i j)=
        (polynomialMinimalPencil p hp b₀ hb hr hs B).K₀ i j) ∧
      (∀r i j,star ((polynomialMinimalPencil p hp b₀ hb hr hs B).K r i j)=
        (polynomialMinimalPencil p hp b₀ hb hr hs B).K r i j) := by
  obtain ⟨B,hB⟩ := exists_descriptorProjectedWord_basis (polynomialReciprocalTuple p) b₀
    (polynomialReciprocalOutput p) hb hr
  exact ⟨B,hB,polynomialMinimalPencil_coefficients_real p hp hreal b₀ hN hb hr hs B hB⟩

/-- A two-sided inverse of a real matrix is real, directly by uniqueness. -/
theorem real_matrix_inverse_of_two_sided {m : Type*} [Fintype m] [DecidableEq m]
    (D Q : Matrix m m ℂ) (hD : ∀i j,star (D i j)=D i j)
    (hDQ : D*Q=1) (hQD : Q*D=1) : ∀i j,star (Q i j)=Q i j := by
  let Qc : Matrix m m ℂ := fun i j=>star (Q i j)
  have hQc : Qc*D=1 := by
    ext i j
    have h := congrArg (fun M : Matrix m m ℂ=>star (M i j)) hQD
    simpa only [Matrix.mul_apply,star_sum,star_mul,hD,Matrix.one_apply,apply_ite,
      star_one,star_zero,Qc,mul_comm] using h
  have he : Qc=Q := by
    calc
      Qc=Qc*(D*Q) := by rw [hDQ,Matrix.mul_one]
      _ = Q := by rw [←Matrix.mul_assoc,hQc,Matrix.one_mul]
  intro i j
  exact congrArg (fun M=>M i j) he

/-- Real indexed coefficients remain real at every real matrix substitution. -/
theorem minimalOperatorPencil_real_of_coefficients {N : ℕ} (p : NCPolynomial k)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (hC : ∀i j,star (minimalIndexedConstant p b₀ hb hr B i j)=minimalIndexedConstant p b₀ hb hr B i j)
    (hK : ∀r i j,star (minimalIndexedCoefficient p b₀ hb hr B r i j)=minimalIndexedCoefficient p b₀ hb hr B r i j)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r a b,star (X r a b)=X r a b)
    (i j : Unit⊕κ) (a b : Fin N) :
    star (minimalOperatorPencil p b₀ hb hr B X 0 i j a b)=minimalOperatorPencil p b₀ hb hr B X 0 i j a b := by
  rw [minimalOperatorPencil_eq_coefficients]
  simp only [zero_smul,sub_zero,Matrix.sub_apply,Matrix.sum_apply,matrixScalarTensor,
    Matrix.smul_apply,smul_eq_mul,star_sub,star_sum,star_mul,hC,hK,hX,Matrix.one_apply,apply_ite,star_one,star_zero]
  simp only [mul_comm]

/-- The actual polynomial auxiliary inverse is real by its proved two-sided
inverse identities; no reality of an inverse is assumed. -/
theorem minimalOperatorAuxiliaryInverse_real_of_pencil {N : ℕ} (p : NCPolynomial k)
    (b₀ : PolynomialMinimalState p) (hN : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hM : ∀i j a b,star (minimalOperatorPencil p b₀ hb hr B X 0 i j a b)=
      minimalOperatorPencil p b₀ hb hr B X 0 i j a b) (i j : κ) (a b : Fin N) :
    star (minimalOperatorAuxiliaryInverse p b₀ hb hr B X i j a b)=
      minimalOperatorAuxiliaryInverse p b₀ hb hr B X i j a b := by
  let D := minimalOperatorAuxiliary p b₀ hb hr B X
  let Q := minimalOperatorAuxiliaryInverse p b₀ hb hr B X
  let F := Matrix.compRingEquiv κ (Fin N) ℂ
  have hd : ∀u v,star (F D u v)=F D u v := by
    intro u v
    dsimp only [F,D,Matrix.compRingEquiv,Matrix.comp_apply]
    rw [←minimalOperatorPencil_auxiliary p b₀ hb hr hs B X (0:ℂ)]
    exact hM (Sum.inr u.1) (Sum.inr v.1) u.2 v.2
  have hi := minimalOperatorAuxiliary_inverse p b₀ hN hb hr ho hs B X
  have hDQ : F D*F Q=1 := by simpa only [map_mul,map_one] using congrArg F hi.1
  have hQD : F Q*F D=1 := by simpa only [map_mul,map_one] using congrArg F hi.2
  exact real_matrix_inverse_of_two_sided (F D) (F Q) hd hDQ hQD (i,a) (j,b)

/-- A real auxiliary inverse and real off-diagonal block give a real Schur
lift, at every physical matrix size. -/
theorem minimalSchurLift_real_of_pencil {N : ℕ} (p : NCPolynomial k)
    (b₀ : PolynomialMinimalState p) (hN : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hM : ∀i j a b,star (minimalOperatorPencil p b₀ hb hr B X 0 i j a b)=
      minimalOperatorPencil p b₀ hb hr B X 0 i j a b) :
    ∀i j,star (minimalSchurLift p b₀ hb hr B X i j)=minimalSchurLift p b₀ hb hr B X i j := by
  have hQ := minimalOperatorAuxiliaryInverse_real_of_pencil p b₀ hN hb hr ho hs B X hM
  intro i j
  change star (operatorSchurLift (minimalOperatorAuxiliaryInverse p b₀ hb hr B X)
    (minimalOperatorPencil p b₀ hb hr B X 0).toBlocks₂₁ ((distinguishedIndexEquiv κ).symm i.1) () i.2 j)=
    operatorSchurLift (minimalOperatorAuxiliaryInverse p b₀ hb hr B X)
    (minimalOperatorPencil p b₀ hb hr B X 0).toBlocks₂₁ ((distinguishedIndexEquiv κ).symm i.1) () i.2 j
  cases hi : (distinguishedIndexEquiv κ).symm i.1 with
  | inl u => simp [operatorSchurLift,Matrix.fromRows,Matrix.one_apply,apply_ite,hi]
  | inr u =>
    simp only [operatorSchurLift,Matrix.fromRows,hi,Matrix.of_apply,Sum.elim_inr,Matrix.neg_apply,Matrix.mul_apply,Matrix.sum_apply,
      Matrix.toBlocks₂₁,star_neg,star_sum,star_mul,hQ,hM]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro t _
    ring

/-- The background term in the same Schur decomposition is real as well. -/
theorem minimalSchurBackground_real_of_pencil {N : ℕ} (p : NCPolynomial k)
    (b₀ : PolynomialMinimalState p) (hN : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hM : ∀i j a b,star (minimalOperatorPencil p b₀ hb hr B X 0 i j a b)=
      minimalOperatorPencil p b₀ hb hr B X 0 i j a b) :
    ∀i j,star (minimalSchurBackground p b₀ hb hr B X i j)=minimalSchurBackground p b₀ hb hr B X i j := by
  have hQ := minimalOperatorAuxiliaryInverse_real_of_pencil p b₀ hN hb hr ho hs B X hM
  intro i j
  change star (operatorSchurBackground (m:=Unit) (minimalOperatorAuxiliaryInverse p b₀ hb hr B X)
    ((distinguishedIndexEquiv κ).symm i.1) ((distinguishedIndexEquiv κ).symm j.1) i.2 j.2)=
    operatorSchurBackground (m:=Unit) (minimalOperatorAuxiliaryInverse p b₀ hb hr B X)
    ((distinguishedIndexEquiv κ).symm i.1) ((distinguishedIndexEquiv κ).symm j.1) i.2 j.2
  cases hi : (distinguishedIndexEquiv κ).symm i.1 <;>
    cases hj : (distinguishedIndexEquiv κ).symm j.1 <;>
    simp [operatorSchurBackground,Matrix.fromBlocks,hi,hj,hQ]

/-- The constructed real coordinates make both terms of the actual minimal
Schur decomposition real on all real input tuples. -/
theorem polynomialMinimal_real_schur_data {N : ℕ} (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hreal : RealCoefficients p)
    (b₀ : PolynomialMinimalState p) (hN : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (hB : ∀i,∃w,B i=descriptorProjectedWord (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb w)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r a b,star (X r a b)=X r a b) :
    (∀i j,star (minimalSchurLift p b₀ hb hr B X i j)=minimalSchurLift p b₀ hb hr B X i j) ∧
    (∀i j,star (minimalSchurBackground p b₀ hb hr B X i j)=minimalSchurBackground p b₀ hb hr B X i j) := by
  have hc := polynomialMinimal_indexed_coefficients_real p hp hreal b₀ hN hb hr hs B hB
  have hM := minimalOperatorPencil_real_of_coefficients p b₀ hb hr B hc.1 hc.2 X hX
  exact ⟨minimalSchurLift_real_of_pencil p b₀ hN hb hr ho hs B X hM,
    minimalSchurBackground_real_of_pencil p b₀ hN hb hr ho hs B X hM⟩

/-- Reality plus the already proved Hermitian condition gives the transpose
symmetry needed by the real contraction channel. -/
theorem Pencil.transpose_eq_self_of_real {d : ℕ} (P : Pencil k d)
    (hK : ∀r i j,star (P.K r i j)=P.K r i j) (r : Fin k) :
    (P.K r).transpose=P.K r := by
  ext i j
  have h := congrArg (fun M=>M i j) (P.hermitian r)
  simpa only [Matrix.conjTranspose_apply,hK,Matrix.transpose_apply] using h

/-- Every nonconstant real self-adjoint polynomial admits a genuinely minimal
real symmetric realizing pencil. -/
theorem exists_minimal_real_selfAdjoint_linearization (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hreal : RealCoefficients p) (hnc : Nonconstant p) :
    ∃d,∃L : Pencil k d,L.Realizes p ∧
      d+1=Module.finrank ℂ (PolynomialMinimalState p) ∧
      (∀i j,star (L.K₀ i j)=L.K₀ i j) ∧ (∀r i j,star (L.K r i j)=L.K r i j) ∧
      (∀r,(L.K r).transpose=L.K r) := by
  obtain ⟨b₀,hN,hb,hr,ho,hs⟩ := polynomial_reciprocal_descriptor_symmetric p hp hnc
  obtain ⟨B,hB,hC,hK⟩ := exists_real_polynomialMinimalPencil_basis p hp hreal b₀ hN hb hr hs
  let L := polynomialMinimalPencil p hp b₀ hb hr hs B
  refine ⟨_,L,polynomialMinimalPencil_realizes p hp b₀ hN hb hr ho hs B,?_,hC,hK,?_⟩
  · have he := Module.finrank_eq_card_basis (descriptorSchurBasis b₀ _ hb B)
    simpa [Fintype.card_sum,Nat.add_comm] using he.symm
  · exact L.transpose_eq_self_of_real hK

end PolynomialWigner
