import PolynomialWigner.Overlaps

/-! A real orthonormal eigenbasis, complexified for use by the common
polynomial resolvent formulas. A complex Hermitian eigenbasis need not have
real columns, even when its matrix has real entries. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def complexifiedRealEigenvectors (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    Matrix ι ι ℂ := fun i j => ((hA.eigenvectorUnitary : Matrix ι ι ℝ) i j : ℂ)

theorem complexifiedRealEigenvectors_star (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (i j : ι) : star (complexifiedRealEigenvectors A hA i j)=complexifiedRealEigenvectors A hA i j := by
  simp only [complexifiedRealEigenvectors,Complex.star_def,Complex.conj_ofReal]

theorem complexifiedRealEigenvectors_gram (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (complexifiedRealEigenvectors A hA).conjTranspose*complexifiedRealEigenvectors A hA=1 := by
  have hu := unitary.coe_star_mul_self hA.eigenvectorUnitary
  ext i j
  have hij := congrArg (fun M : Matrix ι ι ℝ => (M i j : ℂ)) hu
  simpa [complexifiedRealEigenvectors,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.star_eq_conjTranspose,Matrix.one_apply,apply_ite] using hij

theorem complexifiedRealEigenvectors_cogram (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    complexifiedRealEigenvectors A hA*(complexifiedRealEigenvectors A hA).conjTranspose=1 := by
  have hu := unitary.coe_mul_star_self hA.eigenvectorUnitary
  ext i j
  have hij := congrArg (fun M : Matrix ι ι ℝ => (M i j : ℂ)) hu
  simpa [complexifiedRealEigenvectors,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.star_eq_conjTranspose,Matrix.one_apply,apply_ite] using hij

theorem complexified_real_spectral_theorem (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    A.map Complex.ofReal=complexifiedRealEigenvectors A hA*
      Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))*(complexifiedRealEigenvectors A hA).conjTranspose := by
  ext i j
  have hij := congrArg (fun M : Matrix ι ι ℝ => (M i j : ℂ)) hA.spectral_theorem
  simpa [complexifiedRealEigenvectors,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.star_eq_conjTranspose,Matrix.diagonal_apply,Function.comp_def] using hij

/-- Real symmetric matrices possess a spectral decomposition with genuinely
real columns. Multiplicity of eigenvalues imposes no extra assumption. -/
theorem exists_real_spectral_decomposition (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hreal : ∀ i j,star (H i j)=H i j) :
    ∃ (eigenvalue : ι → ℝ) (U : Matrix ι ι ℂ), U.conjTranspose*U=1 ∧
      U*U.conjTranspose=1 ∧ (∀ i j,star (U i j)=U i j) ∧
      H=U*Matrix.diagonal (fun i => (eigenvalue i:ℂ))*U.conjTranspose := by
  let A := H.map Complex.re
  have hA : A.IsHermitian := hH.map Complex.re (fun z => by simp)
  have he : A.map Complex.ofReal=H := by
    ext i j
    exact Complex.conj_eq_iff_re.mp (hreal i j)
  refine ⟨hA.eigenvalues,complexifiedRealEigenvectors A hA,
    complexifiedRealEigenvectors_gram A hA,complexifiedRealEigenvectors_cogram A hA,
    complexifiedRealEigenvectors_star A hA,?_⟩
  rw [←he]
  exact complexified_real_spectral_theorem A hA

/-- The resolvent spectral formula for any unitary diagonalization, allowing
the real eigenbasis above to replace the generic Hermitian choice. -/
theorem resolvent_spectral_of_unitary (H : Matrix ι ι ℂ) (eigenvalue : ι → ℝ)
    (U : Matrix ι ι ℂ) (hU : U.conjTranspose*U=1) (hUU : U*U.conjTranspose=1)
    (hH : H=U*Matrix.diagonal (fun i => (eigenvalue i:ℂ))*U.conjTranspose)
    (z : ℂ) (hz : z.im≠0) :
    (H-z • 1)⁻¹=U*Matrix.diagonal (fun i => ((eigenvalue i:ℂ)-z)⁻¹)*U.conjTranspose := by
  let d := Matrix.diagonal (fun i => (eigenvalue i:ℂ)-z)
  let d' := Matrix.diagonal (fun i => ((eigenvalue i:ℂ)-z)⁻¹)
  have hn (i : ι) : (eigenvalue i:ℂ)-z≠0 := by
    intro h
    apply hz
    simpa using (congrArg Complex.im (sub_eq_zero.mp h)).symm
  have hdd : d*d'=1 := by
    change Matrix.diagonal _*Matrix.diagonal _=_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij,hn]
  have hshift : H-z • 1=U*d*U.conjTranspose := by
    have hd : d=Matrix.diagonal (fun i => (eigenvalue i:ℂ))-z • 1 := by
      ext i j
      by_cases hij : i=j <;> simp [d,hij,Matrix.diagonal_apply]
    rw [hd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hUU,←hH]
  apply Matrix.inv_eq_right_inv
  rw [hshift]
  change U*d*U.conjTranspose*(U*d'*U.conjTranspose)=1
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc U.conjTranspose U,hU,Matrix.one_mul,
    ←Matrix.mul_assoc d d',hdd,Matrix.one_mul,hUU]

end PolynomialWigner
