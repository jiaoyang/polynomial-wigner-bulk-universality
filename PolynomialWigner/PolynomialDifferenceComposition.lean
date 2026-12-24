import PolynomialWigner.PolynomialDifferenceDivisor

/-! The algebraic converse to composition preserving polynomial differences.
Divisibility of the two-variable differences forces genuine polynomial
composition; the proof uses the constructed residue-power decomposition. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
open Polynomial
variable {K : Type*} [Field K]

theorem bivariate_difference_comp_dvd (p a : Polynomial K) :
    p.map Polynomial.C-Polynomial.C p ∣
      (a.comp p).map Polynomial.C-Polynomial.C (a.comp p) := by
  have h := Polynomial.sub_dvd_eval_sub (p.map Polynomial.C) (Polynomial.C p)
    ((a.map Polynomial.C).map Polynomial.C)
  simp only [eval_map] at h
  change p.map Polynomial.C-Polynomial.C p ∣
    (a.map Polynomial.C).comp (p.map Polynomial.C)-
      eval₂ Polynomial.C (Polynomial.C p) (a.map Polynomial.C) at h
  rw [eval₂_hom,eval_map,←map_comp] at h
  exact h

theorem bivariate_difference_natDegree (p : Polynomial K) (hp : 0 < p.natDegree) :
    (p.map Polynomial.C-Polynomial.C p).natDegree = p.natDegree := by
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_map_eq_of_injective Polynomial.C_injective _
  · rw [natDegree_C,natDegree_map_eq_of_injective Polynomial.C_injective]
    exact hp

/-- Divisibility of q(Y)-q(X) by p(Y)-p(X) is exactly the obstruction-free
composition criterion, for an arbitrary field. -/
theorem polynomial_composition_of_difference_dvd (p q : Polynomial K)
    (hp : 0 < p.natDegree)
    (hdvd : p.map Polynomial.C-Polynomial.C p ∣ q.map Polynomial.C-Polynomial.C q) :
    ∃ a : Polynomial K, q=a.comp p := by
  classical
  obtain ⟨a,ha⟩ := polynomial_composition_expansion p hp q
  let F : Polynomial (Polynomial K) := p.map Polynomial.C-Polynomial.C p
  let R : Polynomial (Polynomial K) :=
    (∑ i : Fin p.natDegree, Polynomial.C ((a i).comp p)*Polynomial.X^i.val)-Polynomial.C q
  have hcorr : F ∣ q.map Polynomial.C-
      ∑ i : Fin p.natDegree, Polynomial.C ((a i).comp p)*Polynomial.X^i.val := by
    have hmap : q.map Polynomial.C =
        ∑ i : Fin p.natDegree, ((a i).comp p).map Polynomial.C*Polynomial.X^i.val := by
      rw [ha,Polynomial.map_sum]
      simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
    rw [hmap,←Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i hi
    rw [←sub_mul]
    exact dvd_mul_of_dvd_left (bivariate_difference_comp_dvd p (a i)) _
  have hR : F ∣ R := by
    have h := hdvd.sub hcorr
    convert h using 1 <;> dsimp [F,R] <;> ring
  have hRzero : R=0 := by
    by_contra hR0
    have hlow : R.natDegree < p.natDegree := by
      apply (Polynomial.natDegree_lt_iff_degree_lt hR0).mpr
      apply (Polynomial.degree_lt_iff_coeff_zero R p.natDegree).mpr
      intro n hn
      have hn0 : n ≠ 0 := by omega
      dsimp [R]
      rw [coeff_sub,finset_sum_coeff,coeff_C,if_neg hn0,sub_zero]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Polynomial.C_mul_X_pow_eq_monomial,coeff_monomial]
      exact if_neg (by have := i.isLt; omega)
    have hhigh := Polynomial.natDegree_le_of_dvd hR hR0
    dsimp [F] at hhigh
    rw [bivariate_difference_natDegree p hp] at hhigh
    omega
  let z : Fin p.natDegree := ⟨0,hp⟩
  have hzero (i : Fin p.natDegree) (hi : i ≠ z) : a i=0 := by
    have hi0 : i.val ≠ 0 := by intro h; apply hi; exact Fin.ext h
    have h := congrArg (fun f : Polynomial (Polynomial K) => f.coeff i.val) hRzero
    dsimp [R] at h
    simp only [coeff_sub,finset_sum_coeff,Polynomial.C_mul_X_pow_eq_monomial,
      coeff_monomial,coeff_C,if_neg hi0,sub_zero,coeff_zero] at h
    have hsum : (∑ j : Fin p.natDegree, if j.val=i.val then (a j).comp p else 0) =
        (a i).comp p := by
      simp only [Fin.val_inj]
      simp
    rw [hsum] at h
    rcases comp_eq_zero_iff.mp h with h|⟨_,hc⟩
    · exact h
    · have := congrArg natDegree hc
      simp only [natDegree_C] at this
      omega
  refine ⟨a z,?_⟩
  rw [ha,Finset.sum_eq_single z]
  · simp [z]
  · intro i hi hiz
    simp [hzero i hiz]
  · intro hz
    exact (hz (Finset.mem_univ z)).elim

end PolynomialWigner
