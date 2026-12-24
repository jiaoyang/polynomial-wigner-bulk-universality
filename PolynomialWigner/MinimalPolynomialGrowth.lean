import PolynomialWigner.UniformSchurGrowth
import PolynomialWigner.OperatorMinimalPencil
import PolynomialWigner.OperatorSchur
import Mathlib.Data.Matrix.Composition

/-! Size-uniform polynomial growth for the actual minimal self-adjoint pencil.
Its auxiliary inverse is a fixed free-polynomial matrix, evaluated at arbitrary
physical matrix sizes. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1200000

section Evaluation
variable {k : ℕ} {R : Type*} [Ring R] [Algebra ℂ R]
    {ι κ : Type*}

theorem evalAlgebraMatrix_matrixScalarTensor (M : Matrix ι κ ℂ) (q : NCPolynomial k)
    (s : Fin k → R) :
    evalAlgebraMatrix (matrixScalarTensor M q) s = matrixScalarTensor M (evalStarAlgebra q s) := by
  ext i j
  exact map_smul (FreeAlgebra.lift ℂ s) (M i j) q

variable [Fintype ι] [DecidableEq ι]

theorem evalAlgebraMatrix_finiteGeometricSum (M : Matrix ι ι (NCPolynomial k))
    (s : Fin k → R) (n : ℕ) :
    evalAlgebraMatrix (finiteGeometricSum M n) s = finiteGeometricSum (evalAlgebraMatrix M s) n := by
  change (FreeAlgebra.lift ℂ s).mapMatrix (finiteGeometricSum M n) = _
  simp only [finiteGeometricSum, map_sum, map_pow]
  rfl

variable {η : Type*} [Fintype η]

omit [Fintype ι] [DecidableEq ι] in
theorem evalAlgebraMatrix_sum (M : η → Matrix ι κ (NCPolynomial k)) (s : Fin k → R) :
    evalAlgebraMatrix (∑ r, M r) s = ∑ r, evalAlgebraMatrix (M r) s := by
  ext i j
  simp [evalAlgebraMatrix, Matrix.sum_apply, map_sum]

end Evaluation

section Flatten
variable {ι κ ν n : Type*} [Fintype κ] [Fintype n]

theorem matrixComp_mul (A : Matrix ι κ (Matrix n n ℂ)) (B : Matrix κ ν (Matrix n n ℂ)) :
    Matrix.comp ι ν n n ℂ (A * B) =
      Matrix.comp ι κ n n ℂ A * Matrix.comp κ ν n n ℂ B := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [Matrix.comp_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

omit [Fintype κ] [Fintype n] in
theorem matrixComp_conjTranspose (A : Matrix ι κ (Matrix n n ℂ)) :
    Matrix.comp κ ι n n ℂ A.conjTranspose =
      (Matrix.comp ι κ n n ℂ A).conjTranspose := rfl

omit [Fintype κ] [Fintype n] in
theorem matrixComp_neg (A : Matrix ι κ (Matrix n n ℂ)) :
    Matrix.comp ι κ n n ℂ (-A) = -(Matrix.comp ι κ n n ℂ A) := rfl

omit [Fintype κ] [Fintype n] in
theorem matrixComp_add (A B : Matrix ι κ (Matrix n n ℂ)) :
    Matrix.comp ι κ n n ℂ (A+B) = Matrix.comp ι κ n n ℂ A + Matrix.comp ι κ n n ℂ B := rfl

omit [Fintype κ] [Fintype n] in
theorem matrixComp_fromBlocks (A : Matrix ι ι (Matrix n n ℂ))
    (B : Matrix ι κ (Matrix n n ℂ)) (C : Matrix κ ι (Matrix n n ℂ))
    (D : Matrix κ κ (Matrix n n ℂ)) :
    Matrix.comp (ι ⊕ κ) (ι ⊕ κ) n n ℂ (Matrix.fromBlocks A B C D) =
      (Matrix.fromBlocks (Matrix.comp ι ι n n ℂ A) (Matrix.comp ι κ n n ℂ B)
        (Matrix.comp κ ι n n ℂ C) (Matrix.comp κ κ n n ℂ D)).submatrix
        (Equiv.sumProdDistrib ι κ n) (Equiv.sumProdDistrib ι κ n) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;> rfl

end Flatten

/-- Ordinary Hermitian polynomial resolvents have size-uniform polynomial
entry growth whenever the inverse imaginary parts have polynomial growth. -/
theorem uniformEntryBound_hermitian_resolvent_family {k : ℕ}
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (z : ℕ → ℂ) (hz : ∀ N, (z N).im ≠ 0) (M : ℝ) (hM : 0 ≤ M) (d : ℕ)
    (hd : ∀ N, 0 < N → |(z N).im|⁻¹ ≤ M * (N : ℝ)^d) :
    UniformEntryBound k (fun N => Fin N) (fun N => Fin N)
      (fun N x => (evalMatrix p (hermitianMatricesFromEntries x) - z N • 1)⁻¹) := by
  refine ⟨M,hM,d+1,fun N hN x i j => ?_⟩
  have hh := hermitian_resolvent_entry_bound (evalMatrix p (hermitianMatricesFromEntries x))
    (hp N _ (hermitianMatricesFromEntries_hermitian x)) (z N) (hz N) i j
  simp only [Fintype.card_fin] at hh
  apply hh.trans
  calc
    (N : ℝ) * |(z N).im|⁻¹ ≤ (N : ℝ) * (M * (N : ℝ)^d) :=
      mul_le_mul_of_nonneg_left (hd N hN) (Nat.cast_nonneg _)
    _ = M * (N : ℝ)^(d+1) := by rw [pow_succ]; ring
    _ ≤ M * scaledEntryEnvelope N x^(d+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (natCast_le_scaledEntryEnvelope x) _) hM

section Minimal
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Fixed free-polynomial matrix giving the minimal auxiliary inverse. -/
def minimalAuxiliaryPolynomialInverse (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) : Matrix κ κ (NCPolynomial k) :=
  minimalOperatorAuxiliaryInverse p b₀ hb hr B (FreeAlgebra.ι ℂ)

/-- Evaluation of the fixed polynomial inverse commutes with every algebra substitution. -/
theorem minimalAuxiliaryPolynomialInverse_eval {R : Type*} [Ring R] [Algebra ℂ R]
    (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) (s : Fin k → R) :
    evalAlgebraMatrix (minimalAuxiliaryPolynomialInverse p b₀ hb hr B) s =
      minimalOperatorAuxiliaryInverse p b₀ hb hr B s := by
  unfold minimalAuxiliaryPolynomialInverse minimalOperatorAuxiliaryInverse
  change (FreeAlgebra.lift ℂ s).mapMatrix (_ * _) = _
  rw [map_mul]
  change evalAlgebraMatrix _ s * evalAlgebraMatrix _ s = _
  simp only [evalAlgebraMatrix_finiteGeometricSum, evalAlgebraMatrix_sum,
    evalAlgebraMatrix_matrixScalarTensor, evalStarAlgebra, map_one, FreeAlgebra.lift_ι_apply]

/-- Fixed polynomial full pencil at spectral parameter zero. -/
def minimalPolynomialPencil (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) :
    Matrix (Unit ⊕ κ) (Unit ⊕ κ) (NCPolynomial k) :=
  minimalOperatorPencil p b₀ hb hr B (FreeAlgebra.ι ℂ) 0

theorem minimalPolynomialPencil_eval {R : Type*} [Ring R] [Algebra ℂ R]
    (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) (s : Fin k → R) :
    evalAlgebraMatrix (minimalPolynomialPencil p b₀ hb hr B) s =
      minimalOperatorPencil p b₀ hb hr B s 0 := by
  simp only [minimalPolynomialPencil, minimalOperatorPencil_eq_coefficients,
    zero_smul, sub_zero]
  change (FreeAlgebra.lift ℂ s).mapMatrix (_ - _) = _
  rw [map_sub]
  change evalAlgebraMatrix _ s - evalAlgebraMatrix _ s = _
  simp only [evalAlgebraMatrix_sum, evalAlgebraMatrix_matrixScalarTensor,
    evalStarAlgebra, map_one, FreeAlgebra.lift_ι_apply]

/-- Flattening operator-valued entries agrees with polynomial matrix evaluation. -/
theorem evalPolynomialMatrix_eq_comp {N : ℕ} {ι ν : Type*}
    (P : Matrix ι ν (NCPolynomial k)) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    evalPolynomialMatrix P X = Matrix.comp ι ν (Fin N) (Fin N) ℂ (evalAlgebraMatrix P X) := rfl

/-- The generic operator evaluation is exactly the actual finite pencil after
flattening and the fixed renumbering of the distinguished coordinate. -/
theorem polynomialMinimalPencil_evaluate_eq_comp {N : ℕ}
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    (polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate z X =
      (Matrix.comp (Unit ⊕ κ) (Unit ⊕ κ) (Fin N) (Fin N) ℂ
        (minimalOperatorPencil p b₀ hb hr B X z)).submatrix
          (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _))
          (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _)) := by
  have he := polynomialMinimalPencil_operator_evaluation p hp b₀ hb hr hs B X z
  ext ⟨i,a⟩ ⟨j,b⟩
  have hh := congrArg (fun M => M i j a b) he
  simpa only [Pencil.evaluate, Matrix.sub_apply, Matrix.sum_apply, matrixScalarTensor,
    Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, Matrix.comp_apply,
    Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, id_eq] using hh

/-- The explicit operator-valued inverse used to bound the minimal pencil. -/
def minimalMatrixSchurInverse {N : ℕ} (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    Matrix (Unit ⊕ κ) (Unit ⊕ κ) (Matrix (Fin N) (Fin N) ℂ) :=
  let b := (minimalOperatorPencil p b₀ hb hr B X 0).toBlocks₂₁
  operatorSchurInverse b.conjTranspose b (minimalOperatorAuxiliaryInverse p b₀ hb hr B X)
    (fun _ _ : Unit => (evalMatrix p X - z • 1)⁻¹)

theorem minimalMatrixSchurInverse_right_inverse {N : ℕ}
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose = X r)
    (z : ℂ) (hz : z.im ≠ 0) :
    minimalOperatorPencil p b₀ hb hr B X z * minimalMatrixSchurInverse p b₀ hb hr B X z = 1 := by
  let L := minimalOperatorPencil p b₀ hb hr B X 0
  let b := L.toBlocks₂₁
  let Q := minimalOperatorAuxiliaryInverse p b₀ hb hr B X
  let a : Matrix Unit Unit (Matrix (Fin N) (Fin N) ℂ) := fun _ _ => L.toBlocks₁₁ () () - z • 1
  let g : Matrix Unit Unit (Matrix (Fin N) (Fin N) ℂ) := fun _ _ => (evalMatrix p X - z • 1)⁻¹
  have hself (r) : star (X r) = X r := hX r
  have hS : a - b.conjTranspose * Q * b = (fun _ _ : Unit => evalMatrix p X - z • 1) := by
    have hh := minimalOperatorPencil_schur p hp b₀ hN hb hr ho hs B X hself
    change L.toBlocks₁₁ - b.conjTranspose * Q * b = _ at hh
    apply Matrix.ext
    intro u v
    cases u; cases v
    have he := congrArg (fun M => M () ()) hh
    change L.toBlocks₁₁ () () - (b.conjTranspose * Q * b) () () = evalMatrix p X at he
    change L.toBlocks₁₁ () () - z • 1 - (b.conjTranspose * Q * b) () () = _
    rw [sub_right_comm, he]
  have hd := isUnit_iff_ne_zero.mpr (hermitian_shift_det_ne_zero (evalMatrix p X) (hp N X hX) z hz)
  have hSg : (a - b.conjTranspose * Q * b) * g = 1 := by
    rw [hS]
    apply Matrix.ext
    intro u v
    cases u; cases v
    simpa only [g, Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] using
      Matrix.mul_nonsing_inv (evalMatrix p X - z • 1) hd
  have hgS : g * (a - b.conjTranspose * Q * b) = 1 := by
    rw [hS]
    apply Matrix.ext
    intro u v
    cases u; cases v
    simpa only [g, Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] using
      Matrix.nonsing_inv_mul (evalMatrix p X - z • 1) hd
  have hi := minimalOperatorAuxiliary_inverse p b₀ hN hb hr ho hs B X
  have h := (operatorSchurInverse_two_sided a b.conjTranspose b
    (minimalOperatorAuxiliary p b₀ hb hr B X) Q g hi.1 hi.2 hSg hgS).1
  rw [minimalOperatorPencil_blocks p hp b₀ hb hr hs B X hself z]
  exact h

theorem polynomialMinimalPencil_inverse_eq_comp {N : ℕ}
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose = X r)
    (z : ℂ) (hz : z.im ≠ 0) :
    ((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate z X)⁻¹ =
      (Matrix.comp (Unit ⊕ κ) (Unit ⊕ κ) (Fin N) (Fin N) ℂ
        (minimalMatrixSchurInverse p b₀ hb hr B X z)).submatrix
          (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _))
          (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _)) := by
  have hi := minimalMatrixSchurInverse_right_inverse p hp b₀ hN hb hr ho hs B X hX z hz
  have hh := congrArg (Matrix.compRingEquiv (Unit ⊕ κ) (Fin N) ℂ) hi
  simp only [map_mul, map_one, Matrix.compRingEquiv_apply] at hh
  rw [polynomialMinimalPencil_evaluate_eq_comp p hp b₀ hb hr hs B X z,
    Matrix.inv_submatrix_equiv, Matrix.inv_eq_right_inv hh]

/-- Polynomial growth of the actual minimal pencil inverse, with both the
constant and exponent chosen before the physical matrix size. -/
theorem polynomialMinimalPencil_uniformEntryBound_inverse_of_resolvent_bound
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (z : ℕ → ℂ) (hz : ∀ N, (z N).im ≠ 0)
    (hg₀ : UniformEntryBound k (fun N => Fin N) (fun N => Fin N)
      (fun N x => (evalMatrix p (hermitianMatricesFromEntries x) - z N • 1)⁻¹)) :
    UniformEntryBound k (fun N => Fin (Fintype.card κ + 1) × Fin N)
      (fun N => Fin (Fintype.card κ + 1) × Fin N)
      (fun N x => ((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate (z N)
        (hermitianMatricesFromEntries x))⁻¹) := by
  classical
  let X := fun (N : ℕ) (x : EntryIndex k N → ℂ) => hermitianMatricesFromEntries x
  let Q := fun (N : ℕ) (x : EntryIndex k N → ℂ) =>
    minimalOperatorAuxiliaryInverse p b₀ hb hr B (X N x)
  let b := fun (N : ℕ) (x : EntryIndex k N → ℂ) =>
    (minimalOperatorPencil p b₀ hb hr B (X N x) 0).toBlocks₂₁
  let g := fun (N : ℕ) (x : EntryIndex k N → ℂ) =>
    (fun _ _ : Unit => (evalMatrix p (X N x) - z N • 1)⁻¹)
  have hQ : UniformEntryBound k (fun N => κ × Fin N) (fun N => κ × Fin N)
      (fun N x => Matrix.comp κ κ (Fin N) (Fin N) ℂ (Q N x)) := by
    simpa only [evalPolynomialMatrix_eq_comp, minimalAuxiliaryPolynomialInverse_eval] using
      uniformEntryBound_evalPolynomialMatrix (minimalAuxiliaryPolynomialInverse p b₀ hb hr B)
  have hbnd : UniformEntryBound k (fun N => κ × Fin N) (fun N => Unit × Fin N)
      (fun N x => Matrix.comp κ Unit (Fin N) (Fin N) ℂ (b N x)) := by
    have hh := (uniformEntryBound_evalPolynomialMatrix (minimalPolynomialPencil p b₀ hb hr B)).submatrix
      (fun N (i : κ × Fin N) => (Sum.inr i.1, i.2))
      (fun N (j : Unit × Fin N) => (Sum.inl j.1, j.2))
    simpa only [evalPolynomialMatrix_eq_comp, minimalPolynomialPencil_eval,
      Matrix.comp_apply, Matrix.submatrix_apply, Matrix.toBlocks₂₁] using hh
  have hg : UniformEntryBound k (fun N => Unit × Fin N) (fun N => Unit × Fin N)
      (fun N x => Matrix.comp Unit Unit (Fin N) (Fin N) ℂ (g N x)) := by
    exact hg₀.submatrix (fun N (i : Unit × Fin N) => i.2) (fun N (i : Unit × Fin N) => i.2)
  have hcκ (N : ℕ) : (Fintype.card (κ × Fin N) : ℝ) ≤ (Fintype.card κ : ℝ) * N := by simp
  have hc₁ (N : ℕ) : (Fintype.card (Unit × Fin N) : ℝ) ≤ (1 : ℝ) * N := by simp
  have hbT : UniformEntryBound k (fun N => Unit × Fin N) (fun N => κ × Fin N)
      (fun N x => Matrix.comp Unit κ (Fin N) (Fin N) ℂ (b N x).conjTranspose) := by
    simpa only [matrixComp_conjTranspose] using hbnd.conjTranspose
  have hu := ((hg.mul hbT 1 zero_le_one hc₁).mul hQ (Fintype.card κ) (by positivity) hcκ).neg
  have hv := ((hQ.mul hbnd (Fintype.card κ) (by positivity) hcκ).mul hg 1 zero_le_one hc₁).neg
  have hw := hQ.add (((((hQ.mul hbnd (Fintype.card κ) (by positivity) hcκ).mul hg
    1 zero_le_one hc₁).mul hbT 1 zero_le_one hc₁).mul hQ (Fintype.card κ) (by positivity) hcκ))
  have hblocks := UniformEntryBound.fromBlocks hg hu hv hw
  have hfull : UniformEntryBound k (fun N => (Unit ⊕ κ) × Fin N)
      (fun N => (Unit ⊕ κ) × Fin N)
      (fun N x => Matrix.comp (Unit ⊕ κ) (Unit ⊕ κ) (Fin N) (Fin N) ℂ
        (minimalMatrixSchurInverse p b₀ hb hr B (X N x) (z N))) := by
    have hh := hblocks.submatrix (fun N => Equiv.sumProdDistrib Unit κ (Fin N))
      (fun N => Equiv.sumProdDistrib Unit κ (Fin N))
    simpa only [minimalMatrixSchurInverse, operatorSchurInverse_blocks,
      matrixComp_fromBlocks, matrixComp_neg, matrixComp_add, matrixComp_mul] using hh
  have hnumbered := hfull.submatrix
    (fun N => Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl (Fin N)))
    (fun N => Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl (Fin N)))
  obtain ⟨C,hC,m,hh⟩ := hnumbered
  refine ⟨C,hC,m,fun N hpos x i j => ?_⟩
  change ‖((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate (z N) (X N x))⁻¹ i j‖ ≤ _
  rw [polynomialMinimalPencil_inverse_eq_comp p hp b₀ hN hb hr ho hs B
    (X N x) (fun r => hermitianMatricesFromEntries_hermitian x r) (z N) (hz N)]
  exact hh N hpos x i j

theorem polynomialMinimalPencil_uniformEntryBound_inverse_family
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (z : ℕ → ℂ) (hz : ∀ N, (z N).im ≠ 0) (M : ℝ) (hM : 0 ≤ M) (d : ℕ)
    (hd : ∀ N, 0 < N → |(z N).im|⁻¹ ≤ M * (N : ℝ)^d) :
    UniformEntryBound k (fun N => Fin (Fintype.card κ + 1) × Fin N)
      (fun N => Fin (Fintype.card κ + 1) × Fin N)
      (fun N x => ((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate (z N)
        (hermitianMatricesFromEntries x))⁻¹) :=
  polynomialMinimalPencil_uniformEntryBound_inverse_of_resolvent_bound p hp b₀ hN hb hr ho hs B z hz
    (uniformEntryBound_hermitian_resolvent_family p hp z hz M hM d hd)

theorem polynomialMinimalPencil_uniformEntryBound_inverse
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (z : ℂ) (hz : z.im ≠ 0) :
    UniformEntryBound k (fun N => Fin (Fintype.card κ + 1) × Fin N)
      (fun N => Fin (Fintype.card κ + 1) × Fin N)
      (fun N x => ((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate z
        (hermitianMatricesFromEntries x))⁻¹) :=
  polynomialMinimalPencil_uniformEntryBound_inverse_family p hp b₀ hN hb hr ho hs B
    (fun _ => z) (fun _ => hz) |z.im|⁻¹ (by positivity) 0 (fun _ _ => by simp)

end Minimal

/-- Every nonconstant self-adjoint free polynomial has a genuinely minimal
realizing pencil with the uniform rough inverse bound for every polynomially
controlled nonreal spectral sequence. -/
theorem exists_minimal_selfAdjoint_linearization_uniform_growth {k : ℕ}
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p) :
    ∃ d : ℕ, ∃ L : Pencil k d, L.Realizes p ∧
      d + 1 = Module.finrank ℂ (PolynomialMinimalState p) ∧
      ∀ (z : ℕ → ℂ), (∀ N, (z N).im ≠ 0) →
        ∀ (M : ℝ), 0 ≤ M → ∀ (e : ℕ), (∀ N, 0 < N → |(z N).im|⁻¹ ≤ M * (N : ℝ)^e) →
          UniformEntryBound k (fun N => Fin (d+1) × Fin N) (fun N => Fin (d+1) × Fin N)
            (fun N x => (L.evaluate (z N) (hermitianMatricesFromEntries x))⁻¹) := by
  classical
  obtain ⟨b₀,hN,hb,hr,ho,hs⟩ := polynomial_reciprocal_descriptor_symmetric p hp hnc
  let B := Module.finBasis ℂ (LinearMap.ker (polynomialReciprocalOutput p))
  refine ⟨_,polynomialMinimalPencil p hp b₀ hb hr hs B,
    polynomialMinimalPencil_realizes p hp b₀ hN hb hr ho hs B, ?_, ?_⟩
  · have he := Module.finrank_eq_card_basis (descriptorSchurBasis b₀ _ hb B)
    simpa [Fintype.card_sum, Nat.add_comm] using he.symm
  · intro z hz M hM e he
    exact polynomialMinimalPencil_uniformEntryBound_inverse_family p hp b₀ hN hb hr ho hs B z hz M hM e he

end PolynomialWigner
