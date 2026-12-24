import PolynomialWigner_Paper.BlockDet
import Mathlib.Algebra.MvPolynomial.Basic

/-! Lemma 3.10 with noncommuting matrix substitutions over a commutative domain.
No self-adjointness of the substitution, minimality, or star structure on the
coefficient domain is required. -/
noncomputable section
namespace PolynomialWigner.Paper45
set_option maxHeartbeats 2000000
variable {k : ℕ} {p : NCPolynomial k} {R n : Type*}
  [CommRing R] [Algebra ℂ R] [Fintype n] [DecidableEq n]

omit [Algebra ℂ R] in
theorem flatDet_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι (Matrix n n R)) (e : κ ≃ ι) :
    flatDet (A.submatrix e e) = flatDet A :=
  Matrix.det_submatrix_equiv_self (Equiv.prodCongr e (Equiv.refl n)) (Matrix.comp ι ι n n R A)

theorem evalMul {ι κ ν : Type*} [Fintype κ] (A : Matrix ι κ (NCPolynomial k))
    (B : Matrix κ ν (NCPolynomial k)) (X : Fin k → Matrix n n R) :
    evalAlgebraMatrix (A * B) X = evalAlgebraMatrix A X * evalAlgebraMatrix B X :=
  Matrix.map_mul

theorem shiftedBlocks (L : Realization p) (z : ℂ) (X : Fin k → Matrix n n R) :
    let e := distinguishedIndexEquiv (Fin L.d)
    let A := evalAlgebraMatrix L.P.schurPolynomialMatrix X
    (evaluatePencil (L.P.constant z) L.P.K X).submatrix e e =
      Matrix.fromBlocks (A.toBlocks₁₁ - z • 1) A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ := by
  let e := distinguishedIndexEquiv (Fin L.d)
  have hi (i : Fin L.d) : e (Sum.inr i) ≠ 0 :=
    fun h => Sum.inr_ne_inl (e.injective (show e (Sum.inr i) = e (Sum.inl ()) from h))
  have h0 : e (Sum.inl ()) = 0 := rfl
  dsimp only
  rw [Pencil.schurPolynomialMatrix, evalAlgebraMatrix_affinePolynomialMatrix]
  apply Matrix.ext
  intro i j
  cases i with
  | inl i =>
    cases i
    cases j with
    | inl j =>
      cases j
      simp [evaluatePencil, Matrix.submatrix_apply, Pencil.constant, Matrix.sum_apply,
        Pencil.schurIndexedConstant, Pencil.schurIndexedCoefficient, Matrix.toBlocks₁₁,
        distinguished, ← show e = distinguishedIndexEquiv (Fin L.d) from rfl,
        h0, sub_smul, sub_right_comm]
    | inr j =>
      simp [evaluatePencil, Matrix.submatrix_apply, Pencil.constant, Matrix.sum_apply,
        Pencil.schurIndexedConstant, Pencil.schurIndexedCoefficient, Matrix.toBlocks₁₂,
        distinguished, ← show e = distinguishedIndexEquiv (Fin L.d) from rfl, hi]
  | inr i =>
    cases j <;>
      simp [evaluatePencil, Matrix.submatrix_apply, Pencil.constant, Matrix.sum_apply,
        Pencil.schurIndexedConstant, Pencil.schurIndexedCoefficient, Matrix.toBlocks₂₁,
        Matrix.toBlocks₂₂, distinguished, ← show e = distinguishedIndexEquiv (Fin L.d) from rfl, hi]

variable [IsDomain R]

theorem detSchur (L : Realization p) (z : ℂ) (X : Fin k → Matrix n n R) :
    flatDet (evaluatePencil (L.P.constant z) L.P.K X) =
      flatDet (matrixScalarTensor L.P.schurAuxiliaryConstant (1 : Matrix n n R)) *
        (evalStarAlgebra p X - z • 1).det := by
  let A := evalAlgebraMatrix L.P.schurPolynomialMatrix X
  let Q := evalAlgebraMatrix L.S.inversePolynomial X
  have hd : A.toBlocks₂₂ = evalAlgebraMatrix L.P.schurAuxiliaryPolynomial X := by
    rw [← L.P.schurPolynomialMatrix_auxiliary]
    rfl
  have h₁ : A.toBlocks₂₂ * Q = 1 := by
    unfold Q
    rw [hd, ← evalMul,L.S.auxiliary_mul_inverse]
    simp [evalAlgebraMatrix]
  have h₂ : Q * A.toBlocks₂₂ = 1 := by
    unfold Q
    rw [hd, ← evalMul,L.S.inverse_mul_auxiliary]
    simp [evalAlgebraMatrix]
  have hs : (A.toBlocks₁₁ - A.toBlocks₁₂ * Q * A.toBlocks₂₁) () () = evalStarAlgebra p X := by
    have hh := congrArg (FreeAlgebra.lift ℂ X) L.S.schur
    rw [map_sub] at hh
    change _ - (evalAlgebraMatrix (L.P.schurRowPolynomial * L.S.inversePolynomial *
      L.P.schurColumnPolynomial) X) () () = _ at hh
    rw [evalMul,evalMul] at hh
    exact hh
  rw [← flatDet_submatrix _ (distinguishedIndexEquiv (Fin L.d)),shiftedBlocks,
    flatDet_schur _ _ _ _ Q h₁ h₂, sub_right_comm, Matrix.sub_apply, hs, Matrix.smul_apply,
    Matrix.one_apply_eq, hd]
  have he := auxiliaryDet _ _ _ L.S.auxiliary_mul_inverse L.S.inverse_mul_auxiliary X
  rw [Pencil.schurAuxiliaryPolynomial, evalAlgebraMatrix_affinePolynomialMatrix]
  exact congrArg (fun t => t * (evalStarAlgebra p X - z • 1).det) he

#print axioms detSchur

omit [IsDomain R] in
theorem zeroSubstitution (q : NCPolynomial k) :
    evalStarAlgebra q (fun _ => (0 : Matrix n n R)) = constantTerm q • (1 : Matrix n n R) := by
  have he : FreeAlgebra.lift ℂ (fun _ : Fin k => (0 : Matrix n n R)) =
      (Algebra.ofId ℂ (Matrix n n R)).comp (FreeAlgebra.lift ℂ (fun _ => 0)) := by
    ext r
    simp
  rw [evalStarAlgebra, he, AlgHom.comp_apply, Algebra.smul_def, mul_one]
  rfl

omit [IsDomain R] in
theorem flatDet_base {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    flatDet (matrixScalarTensor M (1 : Matrix n n R)) =
      algebraMap ℂ R M.det ^ Fintype.card n := by
  have he : Matrix.compRingEquiv ι n R (matrixScalarTensor M 1) =
      Matrix.kronecker (M.map (algebraMap ℂ R)) (1 : Matrix n n R) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change M i j • (1 : Matrix n n R) a b = algebraMap ℂ R (M i j) * _
    rw [Algebra.smul_def]
  rw [flatDet,he,Matrix.kronecker,Matrix.det_kronecker, Matrix.det_one,one_pow,mul_one,RingHom.map_det]
  rfl

theorem detConstant (L : Realization p) (z : ℂ) :
    (L.P.constant z).det = L.P.schurAuxiliaryConstant.det * (constantTerm p - z) := by
  have he := detSchur L z (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℂ))
  rw [evaluatePencil_zero,zeroSubstitution, ← sub_smul,Matrix.det_smul,
    Matrix.det_one,flatDet_base,flatDet_base] at he
  simpa using he

theorem detConstantNe (L : Realization p) (z : ℂ) (hz : z ≠ constantTerm p) :
    (L.P.constant z).det ≠ 0 := by
  rw [detConstant]
  apply mul_ne_zero _ (sub_ne_zero.mpr hz.symm)
  have h := (affine_polynomial_inverse_constant _ _ _ L.S.auxiliary_mul_inverse
    L.S.inverse_mul_auxiliary).1
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at hd
  exact left_ne_zero_of_mul_eq_one hd

def normalizedLevel (p : NCPolynomial k) (z : ℂ) :=
  (constantTerm p - z)⁻¹ • (p - algebraMap ℂ (NCPolynomial k) z)

def monicDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin k → Matrix ι ι ℂ) (X : Fin k → Matrix n n R) : R :=
  flatDet (1 - ∑ r, matrixScalarTensor (A r) (X r))

theorem detIdentity (L : Realization p) (z : ℂ) (hz : z ≠ constantTerm p)
    (X : Fin k → Matrix n n R) :
    monicDet (fun r => (L.P.constant z)⁻¹ * L.P.K r) X =
      (evalStarAlgebra (normalizedLevel p z) X).det := by
  have hu := detConstantNe L z hz
  have hn : flatDet (matrixScalarTensor (L.P.constant z) (1 : Matrix n n R)) ≠ 0 := by
    rw [flatDet_base]
    exact pow_ne_zero _ ((map_ne_zero_iff (algebraMap ℂ R) (algebraMap ℂ R).injective).mpr hu)
  apply mul_left_cancel₀ hn
  unfold monicDet
  rw [← flatDet_mul, ← evaluatePencil_factor _ _ _ (Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr hu)), detSchur, flatDet_base, flatDet_base, detConstant]
  have he : evalStarAlgebra (normalizedLevel p z) X =
      (constantTerm p - z)⁻¹ • (evalStarAlgebra p X - z • 1) := by
    rw [normalizedLevel,evalStarAlgebra,map_smul,map_sub,AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
    rfl
  have hc := sub_ne_zero.mpr hz.symm
  rw [he,Matrix.det_smul_of_tower, Algebra.smul_def ((constantTerm p - z)⁻¹ ^ Fintype.card n) (evalStarAlgebra p X - z • 1).det, map_mul, mul_pow, mul_assoc,
    ← mul_assoc ((algebraMap ℂ R (constantTerm p - z)) ^ Fintype.card n),
    ← map_pow (algebraMap ℂ R) (constantTerm p - z), ← map_mul, ← mul_pow, mul_inv_cancel₀ hc, one_pow, map_one,one_mul]

#print axioms detIdentity

abbrev EntryRing (k m : ℕ) := MvPolynomial (Fin k × Fin m × Fin m) ℂ

def genericTuple (k m : ℕ) : Fin k → Matrix (Fin m) (Fin m) (EntryRing k m) :=
  fun r i j => MvPolynomial.X (r,i,j)

def genericDet (f : NCPolynomial k) (m : ℕ) : EntryRing k m :=
  (evalStarAlgebra f (genericTuple k m)).det

/-- The identity in the ring of polynomials in all kn² independent entries. -/
theorem genericDetIdentity (L : Realization p) (z : ℂ) (hz : z ≠ constantTerm p) (m : ℕ) :
    monicDet (fun r => (L.P.constant z)⁻¹ * L.P.K r) (genericTuple k m) =
      genericDet (normalizedLevel p z) m :=
  detIdentity L z hz _

theorem monicDet_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin k → Matrix ι ι ℂ) {m : ℕ} (X : Fin k → Matrix (Fin m) (Fin m) ℂ) :
    monicDet B X = (1 - ∑ r, Matrix.kronecker (B r) (X r)).det := by
  unfold monicDet flatDet
  rw [map_sub,map_one,map_sum]
  rfl

/-- Lemma 3.10 in the matrix notation of the paper. -/
theorem complexDetIdentity (L : Realization p) (z : ℂ) (hz : z ≠ constantTerm p)
    {m : ℕ} (X : Fin k → Matrix (Fin m) (Fin m) ℂ) :
    (1 - ∑ r, Matrix.kronecker ((L.P.constant z)⁻¹ * L.P.K r) (X r)).det =
      ((constantTerm p - z)⁻¹ • (evalMatrix p X - z • 1)).det := by
  have he := detIdentity L z hz X
  rw [monicDet_complex, normalizedLevel, evalStarAlgebra, map_smul, map_sub, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one] at he
  exact he

#print axioms genericDetIdentity
#print axioms complexDetIdentity
end PolynomialWigner.Paper45
