import PolynomialWigner.FreePolynomialCentralizer

/-! The two polynomial examples accompanying Definition 1.2, with their
literal complex noncompositeness/compositeness proofs. -/
noncomputable section
namespace PolynomialWigner

theorem noncomposite_of_linear_specialization {k : ℕ} (p : NCPolynomial k)
    (F : NCPolynomial k →ₐ[ℂ] Polynomial ℂ) (hF : F p = Polynomial.X) : Noncomposite p := by
  rintro ⟨q,Q,hQ,hp⟩
  have he : Polynomial.X = Q.comp (F q) := by
    rw [Polynomial.comp_eq_aeval,Polynomial.aeval_algHom_apply,←hp,hF]
  have hd := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_X,Polynomial.natDegree_comp] at hd
  have h1 := Nat.le_of_dvd (by omega : 0 < 1) (show Q.natDegree ∣ 1 from ⟨(F q).natDegree,hd⟩)
  omega

/-- The noncomposite example `x₁²+x₂` from the introduction. -/
def quadraticLinearExample : NCPolynomial 2 :=
  (FreeAlgebra.ι ℂ (0 : Fin 2))^2 + FreeAlgebra.ι ℂ (1 : Fin 2)

theorem quadraticLinearExample_noncomposite : Noncomposite quadraticLinearExample := by
  apply noncomposite_of_linear_specialization quadraticLinearExample
    (FreeAlgebra.lift ℂ (fun r : Fin 2 => if r=1 then (Polynomial.X : Polynomial ℂ) else 0))
  simp [quadraticLinearExample]

theorem quadraticLinearExample_nonconstant : Nonconstant quadraticLinearExample := by
  intro c hc
  have he := congrArg (FreeAlgebra.lift ℂ
    (fun r : Fin 2 => if r=1 then (Polynomial.X : Polynomial ℂ) else 0)) hc
  simp only [quadraticLinearExample,map_add,map_pow,FreeAlgebra.lift_ι_apply] at he
  norm_num at he
  exact Polynomial.X_ne_C c he

theorem quadraticLinearExample_selfAdjoint : SelfAdjointPolynomial quadraticLinearExample := by
  intro N X hX
  simp [evalMatrix,quadraticLinearExample,Matrix.conjTranspose_add,Matrix.conjTranspose_pow,hX]

theorem quadraticLinearExample_real : RealCoefficients quadraticLinearExample := by
  refine ⟨(FreeAlgebra.ι ℝ (0 : Fin 2))^2 + FreeAlgebra.ι ℝ (1 : Fin 2),?_⟩
  simp [quadraticLinearExample]

/-- The square of the genuinely noncommutative symmetrized product. -/
def symmetrizedSquareExample : NCPolynomial 2 :=
  (FreeAlgebra.ι ℂ (0 : Fin 2)*FreeAlgebra.ι ℂ (1 : Fin 2) +
   FreeAlgebra.ι ℂ (1 : Fin 2)*FreeAlgebra.ι ℂ (0 : Fin 2))^2

theorem symmetrizedSquareExample_composite : ¬Noncomposite symmetrizedSquareExample := by
  intro h
  apply h
  refine ⟨FreeAlgebra.ι ℂ (0 : Fin 2)*FreeAlgebra.ι ℂ (1 : Fin 2) +
    FreeAlgebra.ι ℂ (1 : Fin 2)*FreeAlgebra.ι ℂ (0 : Fin 2),Polynomial.X^2,?_,?_⟩
  · simp
  · simp [symmetrizedSquareExample]

theorem symmetrizedSquareExample_selfAdjoint : SelfAdjointPolynomial symmetrizedSquareExample := by
  intro N X hX
  simp [evalMatrix,symmetrizedSquareExample,Matrix.conjTranspose_add,Matrix.conjTranspose_pow,
    Matrix.conjTranspose_mul,hX,add_comm]

theorem symmetrizedSquareExample_real : RealCoefficients symmetrizedSquareExample := by
  refine ⟨(FreeAlgebra.ι ℝ (0 : Fin 2)*FreeAlgebra.ι ℝ (1 : Fin 2) +
    FreeAlgebra.ι ℝ (1 : Fin 2)*FreeAlgebra.ι ℝ (0 : Fin 2))^2,?_⟩
  simp [symmetrizedSquareExample]

end PolynomialWigner
