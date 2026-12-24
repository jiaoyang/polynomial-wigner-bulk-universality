import PolynomialWigner.RealSpectralBasis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Logic.Equiv.Basic

/-! Align real eigenvectors with a prescribed list of eigenvalues, including
multiplicities. This preserves the eigenvalue labels used by the measurable
particle realization while changing only the auxiliary eigenbasis. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_scalar_sub_of_unitary (H U : Matrix ι ι ℂ) (a : ι → ℂ)
    (hU : U*U.conjTranspose=1) (hH : H=U*Matrix.diagonal a*U.conjTranspose) (z : ℂ) :
    Matrix.det (z • 1-H)=∏ i, (z-a i) := by
  have hshift : z • 1-H=U*Matrix.diagonal (fun i => z-a i)*U.conjTranspose := by
    have hd : Matrix.diagonal (fun i => z-a i)=z • (1:Matrix ι ι ℂ)-Matrix.diagonal a := by
      ext i j
      by_cases hij : i=j <;> simp [hij,Matrix.diagonal_apply]
    rw [hd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hU,←hH]
  have hu : U.det*U.conjTranspose.det=1 := by rw [←Matrix.det_mul,hU,Matrix.det_one]
  rw [hshift,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  calc
    _ = (U.det*U.conjTranspose.det)*(∏ i, (z-a i)) := by ring
    _ = _ := by rw [hu,one_mul]

theorem spectral_multiset_unique (H U V : Matrix ι ι ℂ) (a b : ι → ℂ)
    (hU : U*U.conjTranspose=1) (hV : V*V.conjTranspose=1)
    (hHU : H=U*Matrix.diagonal a*U.conjTranspose)
    (hHV : H=V*Matrix.diagonal b*V.conjTranspose) :
    (Finset.univ : Finset ι).val.map a=(Finset.univ : Finset ι).val.map b := by
  have hp : (∏ i, (Polynomial.X-Polynomial.C (a i)))=
      (∏ i, (Polynomial.X-Polynomial.C (b i))) := by
    apply Polynomial.funext
    intro z
    simpa only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] using (det_scalar_sub_of_unitary H U a hU hHU z).symm.trans
      (det_scalar_sub_of_unitary H V b hV hHV z)
  have hroots := congrArg Polynomial.roots hp
  have ha := Polynomial.roots_multiset_prod_X_sub_C ((Finset.univ : Finset ι).val.map a)
  have hb := Polynomial.roots_multiset_prod_X_sub_C ((Finset.univ : Finset ι).val.map b)
  simp only [Multiset.map_map,Function.comp_def,Finset.prod_map_val] at ha hb
  exact ha.symm.trans (hroots.trans hb)

theorem equiv_of_multiset_map_univ_eq {α : Type*} (f g : ι → α)
    (h : (Finset.univ : Finset ι).val.map f=(Finset.univ : Finset ι).val.map g) :
    ∃ e : ι ≃ ι,∀ i,g (e i)=f i := by
  classical
  have hc (a : α) : Fintype.card {i // f i=a}=Fintype.card {i // g i=a} := by
    have hh := congrArg (Multiset.count a) h
    simpa only [Multiset.count_map,eq_comm,Fintype.card_subtype,Finset.filter_val] using hh
  let e (a : α) := Fintype.equivOfCardEq (hc a)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

theorem unitary_column_reindex_gram (U : Matrix ι ι ℂ) (hU : U.conjTranspose*U=1)
    (e : ι ≃ ι) : (U.submatrix id e).conjTranspose*(U.submatrix id e)=1 := by
  ext i j
  have h := congrArg (fun M : Matrix ι ι ℂ => M (e i) (e j)) hU
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Matrix.submatrix_apply] using h

theorem unitary_column_reindex_cogram (U : Matrix ι ι ℂ) (hU : U*U.conjTranspose=1)
    (e : ι ≃ ι) : (U.submatrix id e)*(U.submatrix id e).conjTranspose=1 := by
  ext i j
  change (∑ l,U i (e l)*star (U j (e l)))=(1:Matrix ι ι ℂ) i j
  calc
    _ = ∑ l,U i l*star (U j l) := e.sum_comp (fun l => U i l*star (U j l))
    _ = _ := congrArg (fun M : Matrix ι ι ℂ => M i j) hU

theorem unitary_column_reindex_spectral (U : Matrix ι ι ℂ) (a b : ι → ℂ)
    (e : ι ≃ ι) (he : ∀ i,b (e i)=a i) :
    (U.submatrix id e)*Matrix.diagonal a*(U.submatrix id e).conjTranspose=
      U*Matrix.diagonal b*U.conjTranspose := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq,
    Matrix.diagonal_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [←he]
  exact e.sum_comp (fun l => U i l*b l*star (U j l))

/-- Any prescribed unitary spectral list can be realized by real columns
when the original Hermitian matrix has real entries. -/
theorem exists_real_spectral_decomposition_prescribed (H : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hreal : ∀ i j,star (H i j)=H i j)
    (a : ι → ℝ) (V : Matrix ι ι ℂ) (hV : V*V.conjTranspose=1)
    (hHV : H=V*Matrix.diagonal (fun i => (a i:ℂ))*V.conjTranspose) :
    ∃ U : Matrix ι ι ℂ,U.conjTranspose*U=1 ∧ U*U.conjTranspose=1 ∧
      (∀ i j,star (U i j)=U i j) ∧
      H=U*Matrix.diagonal (fun i => (a i:ℂ))*U.conjTranspose := by
  obtain ⟨b,U,hU,hUU,hUr,hHU⟩ := exists_real_spectral_decomposition H hH hreal
  have hm := spectral_multiset_unique H V U (fun i => (a i:ℂ)) (fun i => (b i:ℂ))
    hV hUU hHV hHU
  obtain ⟨e,he⟩ := equiv_of_multiset_map_univ_eq _ _ hm
  refine ⟨fun i j => U i (e j),unitary_column_reindex_gram U hU e,
    unitary_column_reindex_cogram U hUU e,fun i j => hUr i (e j),?_⟩
  exact hHU.trans (unitary_column_reindex_spectral U _ _ e he).symm

theorem exists_real_eigenbasis_same_eigenvalues (H : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hreal : ∀ i j,star (H i j)=H i j) :
    ∃ U : Matrix ι ι ℂ,U.conjTranspose*U=1 ∧ U*U.conjTranspose=1 ∧
      (∀ i j,star (U i j)=U i j) ∧
      H=U*Matrix.diagonal (fun i => (hH.eigenvalues i:ℂ))*U.conjTranspose := by
  exact exists_real_spectral_decomposition_prescribed H hH hreal hH.eigenvalues
    hH.eigenvectorUnitary (unitary.coe_mul_star_self hH.eigenvectorUnitary) hH.spectral_theorem

end PolynomialWigner
