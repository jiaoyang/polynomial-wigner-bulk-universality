import PolynomialWigner.PolynomialCompositionBasis

/-! Exact exchange of the two variables of a bivariate polynomial. The
coefficient transpose gives the degree bound needed for symmetric polynomial
divisors in the polynomial Lüroth argument. -/
noncomputable section
namespace PolynomialWigner
open Polynomial
variable {K : Type*} [CommRing K]

def bivariateSwapHom : Polynomial (Polynomial K) →+* Polynomial (Polynomial K) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C) (Polynomial.C Polynomial.X)

@[simp] theorem bivariateSwapHom_C (p : Polynomial K) :
    bivariateSwapHom (Polynomial.C p) = p.map Polynomial.C := by
  simp [bivariateSwapHom]

@[simp] theorem bivariateSwapHom_X :
    bivariateSwapHom (Polynomial.X : Polynomial (Polynomial K)) = Polynomial.C Polynomial.X := by
  simp [bivariateSwapHom]

theorem bivariateSwapHom_monomial (i j : ℕ) (c : K) :
    bivariateSwapHom (monomial i (monomial j c)) = monomial j (monomial i c) := by
  simp [bivariateSwapHom,eval₂_monomial,map_monomial,←map_pow,monomial_mul_C,
    C_mul_X_pow_eq_monomial]

/-- Swapping variables transposes the actual coefficient array. -/
theorem bivariateSwapHom_coeff (p : Polynomial (Polynomial K)) (i j : ℕ) :
    ((bivariateSwapHom p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add,coeff_add,ha,hb]
    | monomial m c =>
      rw [bivariateSwapHom_monomial]
      by_cases hn : n=j <;> by_cases hm : m=i <;> simp [coeff_monomial,hn,hm]

theorem bivariateSwapHom_involutive : Function.Involutive (@bivariateSwapHom K _) := by
  intro p
  ext i j
  rw [bivariateSwapHom_coeff,bivariateSwapHom_coeff]

@[simp] theorem bivariateSwapHom_map (p : Polynomial K) :
    bivariateSwapHom (p.map Polynomial.C) = Polynomial.C p := by
  rw [←bivariateSwapHom_C]
  exact bivariateSwapHom_involutive _

theorem bivariateSwapHom_difference (p : Polynomial K) :
    bivariateSwapHom (p.map Polynomial.C-Polynomial.C p) =
      -(p.map Polynomial.C-Polynomial.C p) := by
  rw [map_sub,bivariateSwapHom_map,bivariateSwapHom_C]
  ring

def bivariateSwapEquiv : Polynomial (Polynomial K) ≃+* Polynomial (Polynomial K) :=
  { bivariateSwapHom with
    toFun := bivariateSwapHom
    invFun := bivariateSwapHom
    left_inv := bivariateSwapHom_involutive
    right_inv := bivariateSwapHom_involutive }

theorem bivariate_coeff_natDegree_le_swap (p : Polynomial (Polynomial K)) (i : ℕ) :
    (p.coeff i).natDegree ≤ (bivariateSwapHom p).natDegree := by
  by_cases hi : p.coeff i=0
  · simp [hi]
  · have hc : ((bivariateSwapHom p).coeff (p.coeff i).natDegree).coeff i ≠ 0 := by
      rw [bivariateSwapHom_coeff,Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hi
    exact Polynomial.le_natDegree_of_ne_zero (fun hz => hc (by rw [hz,coeff_zero]))

theorem bivariate_coeff_natDegree_le_of_swap_associated [IsDomain K]
    (p : Polynomial (Polynomial K)) (hp : Associated (bivariateSwapHom p) p) (i : ℕ) :
    (p.coeff i).natDegree ≤ p.natDegree := by
  have hd := Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated hp)
  exact (bivariate_coeff_natDegree_le_swap p i).trans_eq hd

/-- A greatest common divisor of polynomial differences is associated to its
variable swap. This uses the actual antisymmetry of every difference. -/
theorem bivariate_difference_gcd_swap_associated [IsDomain K]
    (S : Set (Polynomial K)) (g : Polynomial (Polynomial K))
    (hg : ∀p∈S,g ∣ p.map Polynomial.C-Polynomial.C p)
    (hgreatest : ∀h : Polynomial (Polynomial K),
      (∀p∈S,h ∣ p.map Polynomial.C-Polynomial.C p) → h ∣ g) :
    Associated (bivariateSwapHom g) g := by
  have hswap : bivariateSwapHom g ∣ g := by
    apply hgreatest
    intro p hp
    have h := (bivariateSwapHom : Polynomial (Polynomial K) →+* _).map_dvd (hg p hp)
    rw [bivariateSwapHom_difference] at h
    simpa only [neg_neg] using h.neg_right
  have hreverse := (bivariateSwapHom : Polynomial (Polynomial K) →+* _).map_dvd hswap
  rw [bivariateSwapHom_involutive] at hreverse
  exact associated_of_dvd_dvd hswap hreverse

end PolynomialWigner
