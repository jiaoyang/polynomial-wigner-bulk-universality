import PolynomialWigner.PolynomialBivariateSwap

/-! Polynomial differences have a common diagonal root. A nonzero greatest
common divisor therefore has a nonconstant coefficient of degree at most
its outer degree; both conclusions are derived from the actual differences. -/
noncomputable section
namespace PolynomialWigner
open Polynomial
variable {K : Type*} [CommRing K]

theorem bivariate_eval_X_map_C (p : Polynomial K) :
    Polynomial.eval Polynomial.X (p.map Polynomial.C) = p := by
  rw [eval_map,eval₂_C_X]

theorem bivariate_diagonal_dvd_difference (p : Polynomial K) :
    (Polynomial.X-Polynomial.C Polynomial.X : Polynomial (Polynomial K)) ∣
      p.map Polynomial.C-Polynomial.C p := by
  apply (Polynomial.dvd_iff_isRoot).mpr
  change Polynomial.eval Polynomial.X (p.map Polynomial.C-Polynomial.C p)=0
  rw [eval_sub,bivariate_eval_X_map_C,eval_C,sub_self]

theorem bivariate_nonconstant_coefficient_of_diagonal_root
    (g : Polynomial (Polynomial K)) (hg : g ≠ 0)
    (hroot : Polynomial.eval Polynomial.X g = 0) :
    ∃ i, 0 < (g.coeff i).natDegree := by
  by_contra h
  have hc (i : ℕ) : g.coeff i = Polynomial.C ((g.coeff i).coeff 0) := by
    have hn : (g.coeff i).natDegree=0 := by
      have hi : ¬ 0 < (g.coeff i).natDegree := fun hi => h ⟨i,hi⟩
      omega
    exact Polynomial.eq_C_of_natDegree_eq_zero hn
  let q : Polynomial K := g.map (Polynomial.evalRingHom (0:K))
  have hmap : q.map Polynomial.C = g := by
    apply Polynomial.ext
    intro i
    simp only [q,coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero]
    exact (hc i).symm
  have hq : q=0 := by
    rw [←bivariate_eval_X_map_C q,hmap,hroot]
  apply hg
  rw [←hmap,hq]
  exact Polynomial.map_zero _

/-- Every nonzero greatest common divisor of polynomial differences has an
actual nonconstant coefficient, with the sharp outer-degree upper bound. -/
theorem bivariate_difference_gcd_coefficient [IsDomain K]
    (S : Set (Polynomial K)) (g : Polynomial (Polynomial K)) (hg0 : g ≠ 0)
    (hg : ∀p∈S,g ∣ p.map Polynomial.C-Polynomial.C p)
    (hgreatest : ∀h : Polynomial (Polynomial K),
      (∀p∈S,h ∣ p.map Polynomial.C-Polynomial.C p) → h ∣ g) :
    ∃ i, 0 < (g.coeff i).natDegree ∧ (g.coeff i).natDegree ≤ g.natDegree := by
  have hd : (Polynomial.X-Polynomial.C Polynomial.X : Polynomial (Polynomial K)) ∣ g :=
    hgreatest _ (fun p _ => bivariate_diagonal_dvd_difference p)
  have hroot : Polynomial.eval Polynomial.X g=0 := (Polynomial.dvd_iff_isRoot.mp hd)
  obtain ⟨i,hi⟩ := bivariate_nonconstant_coefficient_of_diagonal_root g hg0 hroot
  exact ⟨i,hi,bivariate_coeff_natDegree_le_of_swap_associated g
    (bivariate_difference_gcd_swap_associated S g hg hgreatest) i⟩

end PolynomialWigner
